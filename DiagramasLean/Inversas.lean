import DiagramasLean.Naturais

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Inversas (aula de 21/10)

**Definição (point free):** `B` é inversa de `A` quando, para todos `x, y`,
`Ax = y ⟺ x = By`. Em diagramas: a relação de `A` é a relação de `B` lida de trás para a
frente (`EhInversa`). Cada direção do "se e somente se" é um dos lados da inversa
(`ehInversa_iff_toMatrix`: `BA = I` e `AB = I`).

Conteúdo:
* inversas se compõem **na ordem contrária** (`EhInversa.seq`) e em paralelo (`EhInversa.par`),
  com provas relacionais curtas (só `∃` e `∧`);
* inversa de um escalar `a ≠ 0` (`[a]⁻¹ = [1/a]`, o caso base da recursão);
* **Lema** da aula: `[[1,0],[a,1]]⁻¹ = [[1,0],[−a,1]]` (`ehInversa_elementar`);
* o **exemplo** da aula: `[[4,0],[2,3]]⁻¹ = [[1/4,0],[−1/6,1/3]]`, construído **como no
  quadro**: fatorar `A = diag(1,3)·[[1,0],[1/6,1]]·diag(4,1)` e inverter cada pedaço na
  ordem contrária (`exemploTriangular_inversa`);
* o **teorema** da inversa de uma triangular inferior por blocos
  (`inversa_triangular_blocos`), com o caso base `[ℓ]⁻¹ = [1/ℓ]` (`inversa_1x1`).
-/

namespace Diagramas

open Matrix
open Diag (soma zero copia descarte twist escalar)

/-! ## A definição point free -/

/-- `B` é **inversa** de `A`: `Ax = y ⟺ x = By`, para todos `x, y`. -/
def EhInversa {m n : ℕ} (B : Diag n m) (A : Diag m n) : Prop :=
  ∀ (x : Fin m → ℚ) (y : Fin n → ℚ), toRel A x y ↔ toRel B y x

/-- A definição point free equivale à usual: `BA = I` e `AB = I`. -/
theorem ehInversa_iff_toMatrix {m n : ℕ} (B : Diag n m) (A : Diag m n) :
    EhInversa B A ↔ toMatrix B * toMatrix A = 1 ∧ toMatrix A * toMatrix B = 1 := by
  unfold EhInversa
  simp only [toRel_iff_mulVec]
  constructor
  · intro h
    constructor
    · rw [Matrix.ext_iff_mulVec]
      intro x
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      exact ((h x _).1 rfl).symm
    · rw [Matrix.ext_iff_mulVec]
      intro y
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      exact ((h (toMatrix B *ᵥ y) y).2 rfl).symm
  · rintro ⟨h1, h2⟩ x y
    constructor
    · rintro rfl
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    · rintro rfl
      rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]

/-- Se `B` é inversa de `A`, então `A` é inversa de `B`. -/
theorem EhInversa.symm {m n : ℕ} {B : Diag n m} {A : Diag m n} (h : EhInversa B A) :
    EhInversa A B :=
  fun y x => (h x y).symm

/-- Trocar `A` e `B` por diagramas iguais preserva a relação de inversa. -/
theorem EhInversa.congr {m n : ℕ} {B B' : Diag n m} {A A' : Diag m n} (h : EhInversa B A)
    (hB : MesmoComportamento B B') (hA : MesmoComportamento A A') : EhInversa B' A' := by
  intro x y
  rw [← hA x y, ← hB y x]
  exact h x y

/-! ## Inversas se compõem -/

/-- **Inversa de uma série**: inverte-se cada pedaço **na ordem contrária**,
`(A ; C)⁻¹ = C⁻¹ ; A⁻¹`. É só reorganizar `∃` e `∧`. -/
theorem EhInversa.seq {m n k : ℕ} {A : Diag m n} {B : Diag n m} {C : Diag n k}
    {D : Diag k n} (hA : EhInversa B A) (hC : EhInversa D C) :
    EhInversa (D ⨾ B) (A ⨾ C) := by
  intro x z
  simp only [toRel_seq]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨y, (hC y z).1 h2, (hA x y).1 h1⟩
  · rintro ⟨y, h1, h2⟩
    exact ⟨y, (hA x y).2 h2, (hC y z).2 h1⟩

/-- **Inversa de um paralelo**: inverte-se cada pedaço no seu lugar. -/
theorem EhInversa.par {m n p q : ℕ} {A : Diag m n} {B : Diag n m} {C : Diag p q}
    {D : Diag q p} (hA : EhInversa B A) (hC : EhInversa D C) :
    EhInversa (B ⊕ₚ D) (A ⊕ₚ C) := by
  intro x y
  simp only [toRel_par]
  rw [hA, hC]

/-- O fio é a sua própria inversa. -/
theorem ehInversa_id : EhInversa Diag.id Diag.id := by
  intro x y
  simp only [toRel]
  exact eq_comm

/-- **Caso base** da aula: o escalar `a ≠ 0` tem inversa `1/a`. -/
theorem ehInversa_escalar {a : ℚ} (ha : a ≠ 0) : EhInversa (escalar a⁻¹) (escalar a) := by
  intro x y
  simp only [toRel]
  constructor
  · intro h
    rw [h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  · intro h
    rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

/-! ## O lema da aula: a matriz elementar `[[1,0],[a,1]]` -/

/-- A matriz elementar `[[1,0],[a,1]]` como diagrama: copia-se `x`; o ramo de baixo é
multiplicado por `a` e somado a `y`. Saídas: `x` e `ax + y`. -/
def elementar (a : ℚ) : Diag 2 2 :=
  (copia ⊕ₚ Diag.id) ⨾ (Diag.id ⊕ₚ escalar a ⊕ₚ Diag.id) ⨾ (Diag.id ⊕ₚ soma)

/-! Índices dos fios nos diagramas de três fios do `elementar`. -/
@[simp] theorem idx3_c0 : (Fin.castAdd 1 (0 : Fin 2) : Fin (2 + 1)) = (0 : Fin 3) := rfl
@[simp] theorem idx3_c1 : (Fin.castAdd 1 (1 : Fin 2) : Fin (2 + 1)) = (1 : Fin 3) := rfl
@[simp] theorem idx3_c2 : (Fin.natAdd 2 (0 : Fin 1) : Fin (2 + 1)) = (2 : Fin 3) := rfl
@[simp] theorem idx3_e0 :
    (Fin.castAdd 1 (Fin.castAdd 1 (0 : Fin 1)) : Fin (1 + 1 + 1)) = (0 : Fin 3) := rfl
@[simp] theorem idx3_e1 :
    (Fin.castAdd 1 (Fin.natAdd 1 (0 : Fin 1)) : Fin (1 + 1 + 1)) = (1 : Fin 3) := rfl
@[simp] theorem idx3_e2 : (Fin.natAdd (1 + 1) (0 : Fin 1) : Fin (1 + 1 + 1)) = (2 : Fin 3) :=
  rfl
@[simp] theorem idx3_s0 : (Fin.castAdd 2 (0 : Fin 1) : Fin (1 + 2)) = (0 : Fin 3) := rfl
@[simp] theorem idx3_s1 : (Fin.natAdd 1 (0 : Fin 2) : Fin (1 + 2)) = (1 : Fin 3) := rfl
@[simp] theorem idx3_s2 : (Fin.natAdd 1 (1 : Fin 2) : Fin (1 + 2)) = (2 : Fin 3) := rfl

/-- O diagrama `elementar a` leva `(x₀, x₁)` em `(x₀, a·x₀ + x₁)`. -/
theorem toRel_elementar (a : ℚ) (x y : Fin 2 → ℚ) :
    toRel (elementar a) x y ↔ y 0 = x 0 ∧ y 1 = a * x 0 + x 1 := by
  simp only [elementar, toRel_seq, toRel_par]
  simp only [toRel, Function.comp_apply]
  -- primeiro os índices aninhados dos fios de dentro, depois os das entradas e saídas
  simp only [idx3_c0, idx3_c1, idx3_e0, idx3_e1, idx3_e2, idx3_s0, idx3_s1, idx3_s2]
  simp only [castAdd_um_zero, natAdd_um_zero]
  constructor
  · rintro ⟨w, ⟨v, ⟨⟨hv0, hv1⟩, hv2⟩, ⟨hw0, hw1⟩, hw2⟩, hy0, hy1⟩
    exact ⟨by rw [hy0, hw0, hv0], by rw [hy1, hw1, hw2, hv1, hv2]⟩
  · rintro ⟨h0, h1⟩
    refine ⟨![x 0, a * x 0, x 1], ⟨![x 0, x 0, x 1], ⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩ <;>
      simp [h0, h1]

/-- **Lema da aula**: `[[1,0],[a,1]]⁻¹ = [[1,0],[−a,1]]`. -/
theorem ehInversa_elementar (a : ℚ) : EhInversa (elementar (-a)) (elementar a) := by
  intro x y
  rw [toRel_elementar, toRel_elementar]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0.symm, ?_⟩
    rw [h1, h0]
    ring
  · rintro ⟨h0, h1⟩
    refine ⟨h0.symm, ?_⟩
    rw [h1, h0]
    ring

/-! ## O exemplo da aula: `[[4,0],[2,3]]⁻¹` -/

/-- A inversa obtida no quadro, como diagrama: copia-se `y₁`; em cima `×1/4`; o ramo
`×(−1/6)` é somado a `y₂ · 1/3`. -/
def exemploTriangularInversa : Diag 2 2 :=
  (copia ⊕ₚ Diag.id) ⨾ (escalar (1 / 4) ⊕ₚ escalar (-1 / 6) ⊕ₚ escalar (1 / 3)) ⨾
    (Diag.id ⊕ₚ soma)

/-- O diagrama da inversa é a matriz `[[1/4, 0], [−1/6, 1/3]]`. -/
theorem toMatrix_exemploTriangularInversa :
    toMatrix exemploTriangularInversa = !![1 / 4, 0; -1 / 6, 1 / 3] := by
  decide +kernel

/-- A **fatoração do quadro**: `A = diag(1,3) · [[1,0],[1/6,1]] · diag(4,1)`
(no diagrama: primeiro `×4` em cima, depois a elementar, depois `×3` embaixo). -/
theorem exemploTriangular_fatorado :
    MesmoComportamento ((escalar 4 ⊕ₚ Diag.id) ⨾ elementar (1 / 6) ⨾ (Diag.id ⊕ₚ escalar 3))
      exemploTriangular :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- **Exemplo da aula**: `[[4,0],[2,3]]⁻¹ = [[1/4,0],[−1/6,1/3]]`, construído como no quadro:
virando a fatoração, cada pedaço é invertido **na ordem contrária** — os escalares viram
`1/4` e `1/3` e a elementar vira a do lema com `−1/6`. -/
theorem exemploTriangular_inversa : EhInversa exemploTriangularInversa exemploTriangular := by
  have h4 : (4 : ℚ) ≠ 0 := by norm_num
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  -- a inversa de cada pedaço, composta na ordem contrária
  have hpecas :
      EhInversa ((Diag.id ⊕ₚ escalar 3⁻¹) ⨾ (elementar (-(1 / 6)) ⨾ (escalar 4⁻¹ ⊕ₚ Diag.id)))
        ((escalar 4 ⊕ₚ Diag.id) ⨾ elementar (1 / 6) ⨾ (Diag.id ⊕ₚ escalar 3)) :=
    (((ehInversa_escalar h4).par ehInversa_id).seq (ehInversa_elementar (1 / 6))).seq
      (ehInversa_id.par (ehInversa_escalar h3))
  -- o diagrama composto é o da inversa do quadro
  have hinv : MesmoComportamento
      ((Diag.id ⊕ₚ escalar 3⁻¹) ⨾ (elementar (-(1 / 6)) ⨾ (escalar 4⁻¹ ⊕ₚ Diag.id)))
      exemploTriangularInversa :=
    (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)
  exact hpecas.congr hinv exemploTriangular_fatorado

/-- Conferência: `A · A⁻¹ = A⁻¹ · A = I` nas matrizes. -/
example : toMatrix exemploTriangularInversa * toMatrix exemploTriangular = 1 ∧
    toMatrix exemploTriangular * toMatrix exemploTriangularInversa = 1 :=
  (ehInversa_iff_toMatrix _ _).1 exemploTriangular_inversa

/-! ## O teorema da aula: inversa de triangular inferior por blocos -/

/-- **Caso base**: `[ℓ]⁻¹ = [1/ℓ]` para `ℓ ≠ 0`. -/
theorem inversa_1x1 {ℓ : ℚ} (h : ℓ ≠ 0) : (!![ℓ] : Matrix (Fin 1) (Fin 1) ℚ)⁻¹ = !![ℓ⁻¹] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.mul_apply, h]

/-- **Teorema da aula** (recursão em blocos): se `L = [[L₁₁, 0], [M, L₂₂]]` com `L₁₁` e `L₂₂`
invertíveis, então `L⁻¹ = [[L₁₁⁻¹, 0], [−L₂₂⁻¹ M L₁₁⁻¹, L₂₂⁻¹]]` (inversa dos dois lados). -/
theorem inversa_triangular_blocos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (L₁₁ : Matrix m m ℚ) (M : Matrix n m ℚ) (L₂₂ : Matrix n n ℚ)
    (h₁ : IsUnit L₁₁.det) (h₂ : IsUnit L₂₂.det) :
    fromBlocks L₁₁⁻¹ 0 (-(L₂₂⁻¹ * M * L₁₁⁻¹)) L₂₂⁻¹ * fromBlocks L₁₁ 0 M L₂₂ = 1 ∧
      fromBlocks L₁₁ 0 M L₂₂ * fromBlocks L₁₁⁻¹ 0 (-(L₂₂⁻¹ * M * L₁₁⁻¹)) L₂₂⁻¹ = 1 := by
  rw [← Matrix.fromBlocks_one]
  constructor
  · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Matrix.nonsing_inv_mul L₁₁ h₁]
    · simp
    · simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul L₁₁ h₁]
    · simp [Matrix.nonsing_inv_mul L₂₂ h₂]
  · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Matrix.mul_nonsing_inv L₁₁ h₁]
    · simp
    · simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left L₂₂ _ h₂]
    · simp [Matrix.mul_nonsing_inv L₂₂ h₂]

end Diagramas
