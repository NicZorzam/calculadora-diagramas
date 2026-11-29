import DiagramasLean.Matriz

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Semântica relacional dos diagramas

Como o professor mostrou no quadro, cada diagrama é uma **relação** entre os valores dos fios
de entrada (`x : Fin m → ℚ`) e os de saída (`y : Fin n → ℚ`):

* série: `A ; B = {(x, z) | ∃ y. x A y ∧ y B z}` — o fio interno vira uma variável existencial;
* paralelo: `A ⊕ B` relaciona as variáveis de cima por `A` **e** as de baixo por `B`,
  de forma independente.

Igualdade de diagramas é "mesmo comportamento": as duas relações são logicamente
equivalentes (`MesmoComportamento`).

Teorema principal (concordância): para todo diagrama `d`,
`toRel d x y ↔ y = toMatrix d *ᵥ x` — a leitura relacional e a matricial coincidem.
-/

namespace Diagramas

open Matrix
open Diag (soma zero copia descarte twist escalar)

/-- Semântica relacional: `toRel d x y` diz que o diagrama `d` relaciona a entrada `x`
com a saída `y`. -/
def toRel : {m n : ℕ} → Diag m n → (Fin m → ℚ) → (Fin n → ℚ) → Prop
  | _, _, .soma => fun x y => y 0 = x 0 + x 1
  | _, _, .zero => fun _ y => y 0 = 0
  | _, _, .copia => fun x y => y 0 = x 0 ∧ y 1 = x 0
  | _, _, .descarte => fun _ _ => True
  | _, _, .id => fun x y => y 0 = x 0
  | _, _, .twist => fun x y => y 0 = x 1 ∧ y 1 = x 0
  | _, _, .escalar a => fun x y => y 0 = a * x 0
  | _, _, @Diag.seq _ n _ A B => fun x z => ∃ y : Fin n → ℚ, toRel A x y ∧ toRel B y z
  | _, _, @Diag.par m n p q A B => fun x y =>
      toRel A (x ∘ Fin.castAdd p) (y ∘ Fin.castAdd q) ∧
      toRel B (x ∘ Fin.natAdd m) (y ∘ Fin.natAdd n)

/-- Série (quadro): o fio interno vira uma variável existencial. -/
@[simp] theorem toRel_seq {m n k : ℕ} (A : Diag m n) (B : Diag n k)
    (x : Fin m → ℚ) (z : Fin k → ℚ) :
    toRel (A ⨾ B) x z ↔ ∃ y : Fin n → ℚ, toRel A x y ∧ toRel B y z := Iff.rfl

/-- Paralelo (quadro): `A` nos fios de cima **e** `B` nos de baixo, independentes. -/
@[simp] theorem toRel_par {m n p q : ℕ} (A : Diag m n) (B : Diag p q)
    (x : Fin (m + p) → ℚ) (y : Fin (n + q) → ℚ) :
    toRel (A ⊕ₚ B) x y ↔
      toRel A (x ∘ Fin.castAdd p) (y ∘ Fin.castAdd q) ∧
      toRel B (x ∘ Fin.natAdd m) (y ∘ Fin.natAdd n) := Iff.rfl

/-- **Teorema de concordância.** A leitura relacional de um diagrama coincide com a leitura
matricial: `d` relaciona `x` com `y` exatamente quando `y = M·x`, sendo `M = toMatrix d`. -/
theorem toRel_iff_mulVec {m n : ℕ} (d : Diag m n) (x : Fin m → ℚ) (y : Fin n → ℚ) :
    toRel d x y ↔ y = toMatrix d *ᵥ x := by
  induction d with
  | soma =>
    simp [toRel, toMatrix, funext_iff, Fin.forall_fin_one, dotProduct, Fin.sum_univ_succ]
  | zero =>
    simp [toRel, toMatrix, funext_iff, Fin.forall_fin_one]
  | copia =>
    simp [toRel, toMatrix, funext_iff, Fin.forall_fin_two, dotProduct]
  | descarte =>
    simp [toRel, toMatrix, funext_iff]
  | id =>
    simp [toRel, toMatrix, funext_iff, Fin.forall_fin_one]
  | twist =>
    simp [toRel, toMatrix, funext_iff, Fin.forall_fin_two, dotProduct, Fin.sum_univ_succ]
  | escalar a =>
    simp [toRel, toMatrix, funext_iff, Fin.forall_fin_one, dotProduct]
  | seq A B ihA ihB =>
    simp [toRel_seq, Matrix.mulVec_mulVec, ihA, ihB]
  | par A B ihA ihB =>
    rw [toRel_par, ihA, ihB, toMatrix_par_mulVec]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← h1, ← h2]
      exact Fin.append_castAdd_natAdd.symm
    · rintro rfl
      constructor <;> funext i <;> simp

/-- Todo diagrama desta linguagem é **funcional**: cada entrada tem exatamente uma saída
(isso deixa de valer com os geradores espelhados, que dão relações gerais). -/
theorem toRel_funcional {m n : ℕ} (d : Diag m n) (x : Fin m → ℚ) :
    ∃! y : Fin n → ℚ, toRel d x y :=
  ⟨toMatrix d *ᵥ x, (toRel_iff_mulVec d x _).2 rfl,
    fun y h => (toRel_iff_mulVec d x y).1 h⟩

/-- Igualdade de diagramas da aula: **mesmo comportamento**, isto é, cobrindo os dois com
uma folha de papel, eles relacionam exatamente as mesmas entradas e saídas. -/
def MesmoComportamento {m n : ℕ} (d e : Diag m n) : Prop :=
  ∀ (x : Fin m → ℚ) (y : Fin n → ℚ), toRel d x y ↔ toRel e x y

/-- Dois diagramas têm o mesmo comportamento se, e somente se, representam a mesma matriz. -/
theorem mesmoComportamento_iff_toMatrix {m n : ℕ} (d e : Diag m n) :
    MesmoComportamento d e ↔ toMatrix d = toMatrix e := by
  unfold MesmoComportamento
  simp only [toRel_iff_mulVec]
  rw [Matrix.ext_iff_mulVec]
  constructor
  · intro h x
    exact (h x _).1 rfl
  · intro h x y
    rw [h x]

/-- Exemplo: o diagrama triangular da aula leva `(x₁, x₂) = (1, 1)`
em `(4·1, 2·1 + 3·1) = (4, 5)`. -/
example : toRel exemploTriangular ![1, 1] ![4, 5] := by
  rw [toRel_iff_mulVec, toMatrix_exemploTriangular]
  decide +kernel

end Diagramas
