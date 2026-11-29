import DiagramasLean.Relacao

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Os axiomas da aula de 21/10 como teoremas

Igualdade de diagramas é **mesmo comportamento** (`MesmoComportamento`, em `Relacao.lean`).
Aqui provamos que:

* `MesmoComportamento` é uma relação de equivalência compatível com a série e o paralelo
  (podemos trocar um pedaço do diagrama por outro igual, como se faz no quadro);
* a **lei 1D×2D** vale para quaisquer diagramas, com a prova sugerida pelo professor no quadro:
  só reorganizar `∃` e `∧`;
* os axiomas da aula valem na semântica (a linguagem é **correta**): soma comutativa,
  associativa e com o zero como unidade; cópia cocomutativa, coassociativa e com o descarte
  como counidade; desenrolar os fios; twist duas vezes é a identidade; soma com descarte;
  zero com cópia; zero seguido de descarte é o diagrama vazio.

Os axiomas concretos são provados pelas matrizes: pelo teorema
`mesmoComportamento_iff_toMatrix`, basta o Lean calcular as duas matrizes e compará-las.
-/

namespace Diagramas

open Matrix
open Diag (soma zero copia descarte twist escalar)

/-! ## Igualdade de diagramas é uma congruência -/

namespace MesmoComportamento

variable {m n k p q : ℕ}

theorem refl (d : Diag m n) : MesmoComportamento d d := fun _ _ => Iff.rfl

theorem symm {d e : Diag m n} (h : MesmoComportamento d e) : MesmoComportamento e d :=
  fun x y => (h x y).symm

theorem trans {d e f : Diag m n} (h₁ : MesmoComportamento d e) (h₂ : MesmoComportamento e f) :
    MesmoComportamento d f :=
  fun x y => (h₁ x y).trans (h₂ x y)

/-- Trocar pedaços iguais numa composição em série dá diagramas iguais. -/
theorem seq {d d' : Diag m n} {e e' : Diag n k} (h₁ : MesmoComportamento d d')
    (h₂ : MesmoComportamento e e') : MesmoComportamento (d ⨾ e) (d' ⨾ e') := by
  rw [mesmoComportamento_iff_toMatrix] at h₁ h₂ ⊢
  rw [toMatrix_seq, toMatrix_seq, h₁, h₂]

/-- Trocar pedaços iguais numa composição em paralelo dá diagramas iguais. -/
theorem par {d d' : Diag m n} {e e' : Diag p q} (h₁ : MesmoComportamento d d')
    (h₂ : MesmoComportamento e e') : MesmoComportamento (d ⊕ₚ e) (d' ⊕ₚ e') := by
  rw [mesmoComportamento_iff_toMatrix] at h₁ h₂ ⊢
  rw [toMatrix_par, toMatrix_par, h₁, h₂]

end MesmoComportamento

/-! ## Lei 1D×2D, para quaisquer diagramas -/

/-- **Notação 1D × 2D (aula de 21/10)**: `(A ⊕ C) ; (B ⊕ D) = (A ; B) ⊕ (C ; D)`.
Prova relacional, como no quadro: de um lado, `∃ y. (A ∧ C) ∧ (B ∧ D)`; do outro,
`(∃ y₁. A ∧ B) ∧ (∃ y₂. C ∧ D)`. Basta separar `y` em `(y₁, y₂)` e juntar de volta. -/
theorem lei_1D_2D {m n k p q r : ℕ} (A : Diag m n) (B : Diag n k) (C : Diag p q)
    (D : Diag q r) : MesmoComportamento ((A ⊕ₚ C) ⨾ (B ⊕ₚ D)) ((A ⨾ B) ⊕ₚ (C ⨾ D)) := by
  intro x z
  simp only [toRel_seq, toRel_par]
  constructor
  · rintro ⟨y, ⟨hA, hC⟩, hB, hD⟩
    exact ⟨⟨_, hA, hB⟩, ⟨_, hC, hD⟩⟩
  · rintro ⟨⟨y₁, hA, hB⟩, ⟨y₂, hC, hD⟩⟩
    have e₁ : Fin.append y₁ y₂ ∘ Fin.castAdd q = y₁ := funext fun i => Fin.append_left y₁ y₂ i
    have e₂ : Fin.append y₁ y₂ ∘ Fin.natAdd n = y₂ := funext fun i => Fin.append_right y₁ y₂ i
    refine ⟨Fin.append y₁ y₂, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [e₁]; exact hA
    · rw [e₂]; exact hC
    · rw [e₁]; exact hB
    · rw [e₂]; exact hD

/-! ## Os axiomas da soma (bolinha branca) -/

/-- A soma é **comutativa**: trocar os fios antes de somar não muda nada. -/
theorem soma_comutativa : MesmoComportamento (twist ⨾ soma) soma :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- A soma é **associativa**: `(x + y) + z = x + (y + z)`. -/
theorem soma_associativa :
    MesmoComportamento ((soma ⊕ₚ Diag.id) ⨾ soma) ((Diag.id ⊕ₚ soma) ⨾ soma) :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- O zero é a **unidade** da soma: `0 + x = x`. -/
theorem soma_unidade : MesmoComportamento ((zero ⊕ₚ Diag.id) ⨾ soma) Diag.id :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-! ## Os axiomas da cópia (bolinha preta): as versões "co" -/

/-- A cópia é **cocomutativa**: trocar os fios depois de copiar não muda nada. -/
theorem copia_cocomutativa : MesmoComportamento (copia ⨾ twist) copia :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- A cópia é **coassociativa**: tanto faz copiar de novo o fio de cima ou o de baixo. -/
theorem copia_coassociativa :
    MesmoComportamento (copia ⨾ (copia ⊕ₚ Diag.id)) (copia ⨾ (Diag.id ⊕ₚ copia)) :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- O descarte é a **counidade** da cópia: copiar e jogar uma cópia fora é não fazer nada. -/
theorem copia_counidade : MesmoComportamento (copia ⨾ (descarte ⊕ₚ Diag.id)) Diag.id :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-! ## Interações entre os geradores -/

/-- **Desenrolar os fios**: `soma ; cópia = (cópia ⊕ cópia) ; (id ⊕ twist ⊕ id) ; (soma ⊕ soma)`. -/
theorem desenrolar_fios : MesmoComportamento somaCopia desenrolado :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- Trocar duas vezes não muda nada: `twist ; twist = id ⊕ id`. -/
theorem twist_twist : MesmoComportamento (twist ⨾ twist) (Diag.id ⊕ₚ Diag.id) :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- Somar e descartar é descartar as duas entradas. -/
theorem soma_descarte : MesmoComportamento (soma ⨾ descarte) (descarte ⊕ₚ descarte) :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- Copiar um zero é criar dois zeros. -/
theorem zero_copia : MesmoComportamento (zero ⨾ copia) (zero ⊕ₚ zero) :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- Zero seguido de descarte é o **diagrama vazio**: é igual a qualquer diagrama `0 → 0`
(todos são a matriz `0 × 0`). -/
theorem zero_descarte (d : Diag 0 0) : MesmoComportamento (zero ⨾ descarte) d :=
  (mesmoComportamento_iff_toMatrix _ _).2 (Matrix.ext fun i _ => i.elim0)

end Diagramas
