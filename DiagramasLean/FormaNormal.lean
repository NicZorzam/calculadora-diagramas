import DiagramasLean.NaturaisAxiomas

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Direção (b): matriz → diagrama na forma normal (aulas de 21/10 e slides 112–119)

"Matriz ⇔ cópia à esquerda e soma à direita": cada entrada é copiada, cada cópia passa por
um escalar (uma entrada da matriz) e os resultados que chegam ao mesmo fio de saída são
somados. Para uma matriz `2 × 2` `M = [[a, b], [c, d]]`:

    (cópia ⊕ cópia) ; ((a ⊕ c) ⊕ (b ⊕ d)) ; (id ⊕ twist ⊕ id) ; (soma ⊕ soma)

* `formaNormal M`: o diagrama da matriz `M` (a "calculadora ao contrário");
* `toMatrix_formaNormal`: **ida e volta** matriz → diagrama → matriz devolve `M`;
* `formaNormal_toMatrix`: **ida e volta** diagrama → matriz → diagrama: todo diagrama `2 → 2`
  é igual à forma normal da sua matriz;
* o exemplo da aula `[[2,5],[4,3]]`.

Fica para trabalho futuro a forma normal de matrizes `m × n` quaisquer, que pede cópia e soma
de `n` fios com permutações.
-/

namespace Diagramas

open Matrix
open Diag (soma zero copia descarte twist escalar)

/-- A forma normal da matriz `2 × 2` `M`: copiar cada entrada, um escalar por entrada da
matriz, trocar os fios do meio e somar nas saídas. -/
def formaNormal (M : Matrix (Fin 2) (Fin 2) ℚ) : Diag 2 2 :=
  (copia ⊕ₚ copia) ⨾
    ((escalar (M 0 0) ⊕ₚ escalar (M 1 0)) ⊕ₚ (escalar (M 0 1) ⊕ₚ escalar (M 1 1))) ⨾
    ((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id) ⨾ (soma ⊕ₚ soma)

/-! Índices dos fios no paralelo `2 + 2`. -/
@[simp] theorem idx22_0 : (Fin.castAdd 2 (0 : Fin 2) : Fin (2 + 2)) = (0 : Fin 4) := rfl
@[simp] theorem idx22_1 : (Fin.castAdd 2 (1 : Fin 2) : Fin (2 + 2)) = (1 : Fin 4) := rfl
@[simp] theorem idx22_2 : (Fin.natAdd 2 (0 : Fin 2) : Fin (2 + 2)) = (2 : Fin 4) := rfl
@[simp] theorem idx22_3 : (Fin.natAdd 2 (1 : Fin 2) : Fin (2 + 2)) = (3 : Fin 4) := rfl

/-- A forma normal de `M = [[a, b], [c, d]]` leva `(x₀, x₁)` em `(a x₀ + b x₁, c x₀ + d x₁)`. -/
theorem toRel_formaNormal (M : Matrix (Fin 2) (Fin 2) ℚ) (x y : Fin 2 → ℚ) :
    toRel (formaNormal M) x y ↔
      y 0 = M 0 0 * x 0 + M 0 1 * x 1 ∧ y 1 = M 1 0 * x 0 + M 1 1 * x 1 := by
  simp only [formaNormal, toRel_seq, toRel_par]
  simp only [toRel, Function.comp_apply]
  -- primeiro os índices aninhados dos fios de dentro, depois os das entradas e saídas
  simp only [idx22_0, idx22_1, idx22_2, idx22_3, idx_a0, idx_a1, idx_a2, idx_a3, idx_b0, idx_b1,
    idx_b2, idx_b3]
  simp only [castAdd_um_zero, natAdd_um_zero]
  constructor
  · rintro ⟨u, ⟨w, ⟨v, ⟨⟨hv0, hv1⟩, hv2, hv3⟩, ⟨hw0, hw1⟩, hw2, hw3⟩, ⟨hu0, hu1, hu2⟩, hu3⟩,
      hy0, hy1⟩
    constructor
    · simp only [hy0, hu0, hu1, hw0, hw2, hv0, hv2]
    · simp only [hy1, hu2, hu3, hw1, hw3, hv1, hv3]
  · rintro ⟨h0, h1⟩
    refine ⟨![M 0 0 * x 0, M 0 1 * x 1, M 1 0 * x 0, M 1 1 * x 1],
      ⟨![M 0 0 * x 0, M 1 0 * x 0, M 0 1 * x 1, M 1 1 * x 1],
        ⟨![x 0, x 0, x 1, x 1], ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩,
      ?_, ?_⟩ <;> simp [h0, h1]

/-- **Ida e volta (matriz → diagrama → matriz)**: a forma normal de `M` representa `M`. -/
theorem toMatrix_formaNormal (M : Matrix (Fin 2) (Fin 2) ℚ) : toMatrix (formaNormal M) = M := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  have h := (toRel_formaNormal M x (M *ᵥ x)).2
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  rw [toRel_iff_mulVec] at h
  exact h.symm

/-- **Ida e volta (diagrama → matriz → diagrama)**: todo diagrama `2 → 2` é igual à forma
normal da sua matriz. -/
theorem formaNormal_toMatrix (d : Diag 2 2) : MesmoComportamento (formaNormal (toMatrix d)) d :=
  (mesmoComportamento_iff_toMatrix _ _).2 (toMatrix_formaNormal _)

/-! ## O exemplo da aula -/

#eval toMatrix (formaNormal !![2, 5; 4, 3])   -- !![2, 5; 4, 3]

/-- O diagrama desenhado na aula para `[[2,5],[4,3]]` é a forma normal dessa matriz. -/
theorem exemploMatriz2x2_formaNormal :
    MesmoComportamento exemploMatriz2x2 (formaNormal !![2, 5; 4, 3]) :=
  (mesmoComportamento_iff_toMatrix _ _).2
    (by rw [toMatrix_formaNormal]; exact toMatrix_exemploMatriz2x2)

/-- Um diagrama qualquer, levado à forma normal: o "desenrolar os fios" (`soma ; cópia`) tem
forma normal com todas as entradas iguais a `1`. -/
theorem somaCopia_formaNormal : MesmoComportamento somaCopia (formaNormal !![1, 1; 1, 1]) :=
  (formaNormal_toMatrix somaCopia).symm.trans
    (by rw [toMatrix_somaCopia]; exact MesmoComportamento.refl _)

end Diagramas
