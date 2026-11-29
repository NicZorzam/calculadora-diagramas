/-
RASCUNHO — teste rápido das duas formas de indexar os fios (não faz parte da biblioteca).

Opção A: `Diag m n` com m, n : ℕ (fios contados por números; paralelo em `Fin (m+p)`).
Opção B: `Diag α β` com α, β tipos (paralelo em `α ⊕ γ`; dois fios = `Unit ⊕ Unit`).

Para rodar (no terminal do VS Code, na pasta do projeto):
  lake env lean DiagramasLean/Rascunho/TesteIndices.lean *> build_log.txt
-/
import Mathlib

open Matrix

/-! ## Opção A: fios indexados por ℕ -/
namespace TesteNat

/-- Sintaxe dos diagramas: `Diag m n` tem m fios de entrada e n de saída. -/
inductive Diag : ℕ → ℕ → Type where
  | soma : Diag 2 1
  | zero : Diag 0 1
  | copia : Diag 1 2
  | descarte : Diag 1 0
  | id : Diag 1 1
  | twist : Diag 2 2
  | escalar : ℚ → Diag 1 1
  | seq {m n k : ℕ} : Diag m n → Diag n k → Diag m k
  | par {m n p q : ℕ} : Diag m n → Diag p q → Diag (m + p) (n + q)

/-- Semântica matricial: um diagrama m → n vira uma matriz n × m. -/
def toMatrix : {m n : ℕ} → Diag m n → Matrix (Fin n) (Fin m) ℚ
  | _, _, .soma => !![1, 1]
  | _, _, .zero => 0
  | _, _, .copia => !![1; 1]
  | _, _, .descarte => 0
  | _, _, .id => 1
  | _, _, .twist => !![0, 1; 1, 0]
  | _, _, .escalar a => !![a]
  | _, _, .seq A B => toMatrix B * toMatrix A
  | _, _, .par A B =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (toMatrix A) 0 0 (toMatrix B))

-- Correção do 1º teste: não propagar o tipo esperado ao elaborar `seq`/`par`
-- (senão `?m + ?p =?= 2 + 1` é resolvido como m = 2, p = 1).
attribute [elab_without_expected_type] Diag.seq Diag.par

/-- Exemplo da aula: [[4,0],[2,3]] =
(cópia ⊕ id) ; (4 ⊕ 2 ⊕ 3) ; (id ⊕ soma). Note que 2+1 e 1+(1+1) encaixam sozinhos. -/
def exemploAula : Diag 2 2 :=
  .seq (.seq (.par .copia .id) (.par (.escalar 4) (.par (.escalar 2) (.escalar 3))))
    (.par .id .soma)

#eval toMatrix exemploAula      -- esperado: !![4, 0; 2, 3]
#eval toMatrix Diag.soma        -- esperado: !![1, 1]
#eval toMatrix Diag.copia       -- esperado: !![1; 1]

/-- Encaixe de formas diferentes da mesma largura: (cópia ⊕ id) tem 2+1 saídas,
(id ⊕ soma) tem 1+2 entradas. Com ℕ isso tipa direto. -/
example : Diag 2 2 := .seq (.par .copia .id) (.par .id .soma)

/-- Teste do ponto delicado: o paralelo age em blocos sobre o vetor de entrada. -/
theorem toMatrix_par_mulVec {m n p q : ℕ} (A : Diag m n) (B : Diag p q)
    (x : Fin (m + p) → ℚ) :
    toMatrix (.par A B) *ᵥ x =
      Fin.append (toMatrix A *ᵥ (x ∘ Fin.castAdd p)) (toMatrix B *ᵥ (x ∘ Fin.natAdd m)) := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    simp [toMatrix, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
      Matrix.fromBlocks_mulVec, Function.comp_def]
  | right j =>
    simp [toMatrix, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
      Matrix.fromBlocks_mulVec, Function.comp_def]

end TesteNat

/-! ## Opção B: fios indexados por tipos -/
namespace TesteTipos

/-- Sintaxe com fios tipados: um fio = `Unit`, nenhum fio = `Empty`, paralelo = `⊕`.
O fio interno da série precisa guardar uma instância `Fintype` (para o produto de matrizes). -/
inductive Diag : Type → Type → Type 1 where
  | soma : Diag (Unit ⊕ Unit) Unit
  | zero : Diag Empty Unit
  | copia : Diag Unit (Unit ⊕ Unit)
  | descarte : Diag Unit Empty
  | id : Diag Unit Unit
  | twist : Diag (Unit ⊕ Unit) (Unit ⊕ Unit)
  | escalar : ℚ → Diag Unit Unit
  | seq {α β γ : Type} [Fintype β] : Diag α β → Diag β γ → Diag α γ
  | par {α β γ δ : Type} : Diag α β → Diag γ δ → Diag (α ⊕ γ) (β ⊕ δ)

def toMatrix : {α β : Type} → Diag α β → Matrix β α ℚ
  | _, _, .soma => Matrix.of fun _ _ => 1
  | _, _, .zero => 0
  | _, _, .copia => Matrix.of fun _ _ => 1
  | _, _, .descarte => 0
  | _, _, .id => 1
  | _, _, .twist => Matrix.of fun i j => if i = j.swap then 1 else 0
  | _, _, .escalar a => Matrix.of fun _ _ => a
  | _, _, @Diag.seq _ β _ inst A B =>
      letI : Fintype β := inst
      toMatrix B * toMatrix A
  | _, _, .par A B => Matrix.fromBlocks (toMatrix A) 0 0 (toMatrix B)

/-- Aqui o paralelo é `fromBlocks` direto, sem reindexar. -/
theorem toMatrix_par_mulVec {α β γ δ : Type} [Fintype α] [Fintype γ]
    (A : Diag α β) (B : Diag γ δ) (x : α ⊕ γ → ℚ) :
    toMatrix (.par A B) *ᵥ x =
      Sum.elim (toMatrix A *ᵥ (x ∘ Sum.inl)) (toMatrix B *ᵥ (x ∘ Sum.inr)) := by
  simp [toMatrix, Matrix.fromBlocks_mulVec]

-- O mesmo encaixe da opção A NÃO tipa: (cópia ⊕ id) sai em (Unit ⊕ Unit) ⊕ Unit,
-- mas (id ⊕ soma) entra em Unit ⊕ (Unit ⊕ Unit). Seria preciso um gerador de associatividade.
#check_failure (Diag.seq (Diag.par Diag.copia Diag.id) (Diag.par Diag.id Diag.soma))

-- Leitura de entradas (não há `Repr` para matrizes indexadas por `Unit ⊕ Unit`):
#eval toMatrix (Diag.seq Diag.soma Diag.copia) (Sum.inl ()) (Sum.inr ())  -- esperado: 1

end TesteTipos
