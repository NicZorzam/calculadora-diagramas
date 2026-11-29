import DiagramasLean.Naturais

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Dualidade: virar e trocar a cor é transpor (aula de 21/10)

`virarTrocarCor` vira o diagrama (esquerda ↔ direita) **e** troca as cores
(branco ↔ preto): a soma vira cópia, o zero vira descarte e vice-versa; uma série
`A ; B` vira `B' ; A'` (a ordem se inverte); o paralelo é preservado.

* `toMatrix_virarTrocarCor`: a matriz do diagrama virado e com as cores trocadas é a
  **transposta**. Prova por indução no diagrama: basta verificar nos geradores e que a
  operação preserva as composições em série e em paralelo — exatamente o roteiro das notas.
* `MesmoComportamento.dual`: virar e trocar a cor leva igualdades em igualdades. Por isso
  **todo teorema da bolinha branca tem uma versão "de graça" com a bolinha preta**: os
  axiomas da cópia saem dos axiomas da soma.
* `transposta_produto`: `(AB)ᵀ = BᵀAᵀ`, lido no desenho.
* `virarTrocarCor_natural`: a versão dual de um natural `n` é o próprio `n`.
* O exemplo da aula: o diagrama de `[[2,5],[4,3]]` virado e com as cores trocadas é
  `[[2,4],[5,3]]`.

Só virar (sem trocar a cor) dá a relação oposta, que em geral não é uma matriz; isso pede os
geradores espelhados, que ficam para os extras (etapa 10).
-/

namespace Diagramas

open Matrix
open Diag (soma zero copia descarte twist escalar)

/-- Virar o diagrama e trocar as cores (branco ↔ preto). -/
def virarTrocarCor : {m n : ℕ} → Diag m n → Diag n m
  | _, _, .soma => copia
  | _, _, .zero => descarte
  | _, _, .copia => soma
  | _, _, .descarte => zero
  | _, _, .id => Diag.id
  | _, _, .twist => twist
  | _, _, .escalar a => escalar a
  | _, _, .seq A B => virarTrocarCor B ⨾ virarTrocarCor A
  | _, _, .par A B => virarTrocarCor A ⊕ₚ virarTrocarCor B

/-- **Dualidade (aula)**: virar e trocar a cor é a **transposta**. -/
theorem toMatrix_virarTrocarCor {m n : ℕ} (d : Diag m n) :
    toMatrix (virarTrocarCor d) = (toMatrix d)ᵀ := by
  induction d with
  | soma => decide +kernel
  | zero => decide +kernel
  | copia => decide +kernel
  | descarte => decide +kernel
  | id => decide +kernel
  | twist => decide +kernel
  | escalar a =>
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  | seq A B ihA ihB =>
    -- virar inverte a ordem da série
    change toMatrix (virarTrocarCor B ⨾ virarTrocarCor A) = (toMatrix (A ⨾ B))ᵀ
    rw [toMatrix_seq, toMatrix_seq, ihA, ihB, Matrix.transpose_mul]
  | par A B ihA ihB =>
    -- o paralelo é preservado: a transposta de uma matriz em blocos diagonal
    change toMatrix (virarTrocarCor A ⊕ₚ virarTrocarCor B) = (toMatrix (A ⊕ₚ B))ᵀ
    rw [toMatrix_par, toMatrix_par, ihA, ihB]
    simp only [Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_zero]

/-- Virar e trocar a cor leva diagramas iguais em diagramas iguais. -/
theorem MesmoComportamento.dual {m n : ℕ} {d e : Diag m n} (h : MesmoComportamento d e) :
    MesmoComportamento (virarTrocarCor d) (virarTrocarCor e) := by
  rw [mesmoComportamento_iff_toMatrix] at h ⊢
  rw [toMatrix_virarTrocarCor, toMatrix_virarTrocarCor, h]

/-! ## Teoremas "de graça" com a bolinha preta

Cada axioma da cópia é o dual de um axioma da soma (`Axiomas.lean`). -/

/-- A cocomutatividade da cópia é o dual da comutatividade da soma. -/
example : MesmoComportamento (copia ⨾ twist) copia := soma_comutativa.dual

/-- A coassociatividade da cópia é o dual da associatividade da soma. -/
example : MesmoComportamento (copia ⨾ (copia ⊕ₚ Diag.id)) (copia ⨾ (Diag.id ⊕ₚ copia)) :=
  soma_associativa.dual

/-- O descarte ser counidade da cópia é o dual de o zero ser unidade da soma. -/
example : MesmoComportamento (copia ⨾ (descarte ⊕ₚ Diag.id)) Diag.id := soma_unidade.dual

/-- "Copiar um zero dá dois zeros" é o dual de "somar e descartar é descartar as duas". -/
example : MesmoComportamento (zero ⨾ copia) (zero ⊕ₚ zero) := soma_descarte.dual

/-! ## Transposta do produto -/

/-- **`(AB)ᵀ = BᵀAᵀ`**, lido no desenho. Na matriz, `A · B` é "primeiro `B`, depois `A`";
virando o diagrama, a ordem se inverte e cada caixa é transposta. (O fato geral de que virar
e trocar a cor é transpor, `toMatrix_virarTrocarCor`, usou no caso da série a propriedade
correspondente das matrizes, como dizem as notas: é preciso verificar que a operação
preserva as composições.) -/
theorem transposta_produto {m n k : ℕ} (A : Diag n k) (B : Diag m n) :
    (toMatrix A * toMatrix B)ᵀ = (toMatrix B)ᵀ * (toMatrix A)ᵀ := by
  have h := toMatrix_virarTrocarCor (B ⨾ A)
  rw [toMatrix_seq] at h
  rw [← h]
  change toMatrix (virarTrocarCor A ⨾ virarTrocarCor B) = (toMatrix B)ᵀ * (toMatrix A)ᵀ
  rw [toMatrix_seq, toMatrix_virarTrocarCor, toMatrix_virarTrocarCor]

/-! ## Naturais e o exemplo da aula -/

/-- A versão dual (virar e trocar a cor) de um natural `n` é o próprio `n` (aula). -/
theorem virarTrocarCor_natural (n : ℕ) :
    MesmoComportamento (virarTrocarCor (natural n)) (natural n) := by
  rw [mesmoComportamento_um, toMatrix_virarTrocarCor, Matrix.transpose_apply]

#eval toMatrix (virarTrocarCor exemploMatriz2x2)   -- !![2, 4; 5, 3]

/-- Exemplo da aula: virando o diagrama de `[[2,5],[4,3]]` e trocando as cores, o `5` e o `4`
trocam de lugar e obtemos a transposta `[[2,4],[5,3]]`. -/
theorem toMatrix_dual_exemploMatriz2x2 :
    toMatrix (virarTrocarCor exemploMatriz2x2) = !![2, 4; 5, 3] := by
  decide +kernel

end Diagramas
