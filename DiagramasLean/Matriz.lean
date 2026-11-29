import DiagramasLean.Sintaxe

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Semântica matricial dos diagramas

`toMatrix : Diag m n → Matrix (Fin n) (Fin m) ℚ`: um diagrama com `m` fios de entrada e
`n` de saída é uma matriz `n × m` ("a dimensão está nos fios").

* série: `A ⨾ B ↦ B · A` (primeiro `A`, depois `B`: a ordem do produto se inverte);
* paralelo: `A ⊕ₚ B ↦ [[A, 0], [0, B]]` (matriz em blocos diagonal). Os blocos ficam
  indexados por `Fin n ⊕ Fin q`; o `reindex` com `finSumFinEquiv` volta para `Fin (n + q)`.
-/

namespace Diagramas

open Matrix
open Diag (soma zero copia descarte twist escalar)

/-- Semântica matricial: o diagrama `d : Diag m n` vira uma matriz `n × m` sobre `ℚ`. -/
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

/-! ## Regras de cálculo -/

/-- A soma é a matriz linha `[1 1]`. -/
@[simp] theorem toMatrix_soma : toMatrix soma = !![1, 1] := rfl

/-- O zero (0 → 1) é a matriz `1 × 0`. -/
@[simp] theorem toMatrix_zero : toMatrix zero = 0 := rfl

/-- A cópia é a matriz coluna `[1; 1]`. -/
@[simp] theorem toMatrix_copia : toMatrix copia = !![1; 1] := rfl

/-- O descarte (1 → 0) é a matriz `0 × 1`. -/
@[simp] theorem toMatrix_descarte : toMatrix descarte = 0 := rfl

/-- O fio é a identidade `1 × 1`. -/
@[simp] theorem toMatrix_id : toMatrix Diag.id = 1 := rfl

/-- O twist é a matriz de permutação `[[0, 1], [1, 0]]`. -/
@[simp] theorem toMatrix_twist : toMatrix twist = !![0, 1; 1, 0] := rfl

/-- O escalar `a` é a matriz `[a]`. -/
@[simp] theorem toMatrix_escalar (a : ℚ) : toMatrix (escalar a) = !![a] := rfl

/-- Série (aula): `A ; B` corresponde ao produto `B · A`. -/
@[simp] theorem toMatrix_seq {m n k : ℕ} (A : Diag m n) (B : Diag n k) :
    toMatrix (A ⨾ B) = toMatrix B * toMatrix A := rfl

/-- Paralelo (aula): `A ⊕ B` corresponde à matriz em blocos `[[A, 0], [0, B]]`. -/
theorem toMatrix_par {m n p q : ℕ} (A : Diag m n) (B : Diag p q) :
    toMatrix (A ⊕ₚ B) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (toMatrix A) 0 0 (toMatrix B)) := rfl

/-- Série aplicada a um vetor: primeiro `A`, depois `B`. -/
theorem toMatrix_seq_mulVec {m n k : ℕ} (A : Diag m n) (B : Diag n k) (x : Fin m → ℚ) :
    toMatrix (A ⨾ B) *ᵥ x = toMatrix B *ᵥ (toMatrix A *ᵥ x) := by
  rw [toMatrix_seq, Matrix.mulVec_mulVec]

/-- Paralelo aplicado a um vetor: `A` age nas `m` primeiras coordenadas, `B` nas `p` últimas,
e as saídas são concatenadas (`Fin.append`). -/
theorem toMatrix_par_mulVec {m n p q : ℕ} (A : Diag m n) (B : Diag p q)
    (x : Fin (m + p) → ℚ) :
    toMatrix (A ⊕ₚ B) *ᵥ x =
      Fin.append (toMatrix A *ᵥ (x ∘ Fin.castAdd p)) (toMatrix B *ᵥ (x ∘ Fin.natAdd m)) := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    simp [toMatrix, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
      Matrix.fromBlocks_mulVec, Function.comp_def]
  | right j =>
    simp [toMatrix, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
      Matrix.fromBlocks_mulVec, Function.comp_def]

/-! ## Os exemplos da aula, calculados

As igualdades abaixo são verificadas por computação (`decide +kernel`: o núcleo do Lean
calcula as duas matrizes e compara entrada por entrada). -/

#eval toMatrix soma                -- !![1, 1]
#eval toMatrix copia               -- !![1; 1]
#eval toMatrix idSoma              -- !![1, 0, 0; 0, 1, 1]
#eval toMatrix somaId              -- !![1, 1, 0; 0, 0, 1]
#eval toMatrix somaCopia           -- !![1, 1; 1, 1]
#eval toMatrix desenrolado         -- !![1, 1; 1, 1]
#eval toMatrix exemploTriangular   -- !![4, 0; 2, 3]
#eval toMatrix exemploMatriz2x2    -- !![2, 5; 4, 3]

/-- O diagrama vazio é a matriz `0 × 0`. -/
theorem toMatrix_vazio : toMatrix vazio = 0 := by decide +kernel

/-- A ordem importa (aula): `id ⊕ soma = [[1,0,0],[0,1,1]]`. -/
theorem toMatrix_idSoma : toMatrix idSoma = !![1, 0, 0; 0, 1, 1] := by decide +kernel

/-- A ordem importa (aula): `soma ⊕ id = [[1,1,0],[0,0,1]]`. -/
theorem toMatrix_somaId : toMatrix somaId = !![1, 1, 0; 0, 0, 1] := by decide +kernel

/-- Desenrolar os fios (aula), nas matrizes: os dois lados dão `[[1,1],[1,1]]`. -/
theorem toMatrix_somaCopia : toMatrix somaCopia = !![1, 1; 1, 1] := by decide +kernel

/-- Desenrolar os fios (aula), lado direito. -/
theorem toMatrix_desenrolado : toMatrix desenrolado = !![1, 1; 1, 1] := by decide +kernel

/-- Exemplo da aula (inversas): o diagrama triangular representa `[[4,0],[2,3]]`. -/
theorem toMatrix_exemploTriangular : toMatrix exemploTriangular = !![4, 0; 2, 3] := by
  decide +kernel

/-- Exemplo da aula (lendo uma matriz no diagrama): `[[2,5],[4,3]]`. -/
theorem toMatrix_exemploMatriz2x2 : toMatrix exemploMatriz2x2 = !![2, 5; 4, 3] := by
  decide +kernel

end Diagramas
