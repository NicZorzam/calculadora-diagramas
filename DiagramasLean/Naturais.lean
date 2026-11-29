import DiagramasLean.Axiomas

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Números naturais como diagramas (aula de 21/10)

Os naturais são **açúcar sintático**: não há gerador novo, só cópia, soma, zero e descarte.

    0     := descarte ; zero
    n + 1 := cópia ; (n ⊕ id) ; soma            -- (n+1)·x = n·x + x

Este arquivo prova as propriedades **pela semântica** (matrizes e relações):

* `toMatrix_natural`: o diagrama `n` é a matriz `[n]` (multiplica o fio por `n`);
* `natural_copia`: `n` passa pela cópia;
* `natural_distributiva`: `n(x + y) = nx + ny` (é teorema, não axioma);
* `natural_soma`: copiar, multiplicar por `m` e por `k` e somar é multiplicar por `m + k`,
  e o exemplo da aula `2 + 3 = 5`;
* `natural_seq`: `m` seguido de `n` é `m · n`.

As três primeiras valem para **qualquer** diagrama `1 → 1` (todo diagrama `1 → 1` é um
escalar); os naturais são um caso particular.
-/

namespace Diagramas

open Matrix
open Diag (soma zero copia descarte twist escalar)

/-- O natural `n` como diagrama `1 → 1`, definido por recursão (açúcar sintático). -/
def natural : ℕ → Diag 1 1
  | 0 => descarte ⨾ zero
  | n + 1 => copia ⨾ (natural n ⊕ₚ Diag.id) ⨾ soma

/-! ## Diagramas `1 → 1` são escalares -/

/-- No paralelo `1 + 1`, o fio de cima é o fio `0`. -/
@[simp] theorem castAdd_um_zero : (Fin.castAdd 1 (0 : Fin 1) : Fin (1 + 1)) = (0 : Fin 2) := rfl

/-- No paralelo `1 + 1`, o fio de baixo é o fio `1`. -/
@[simp] theorem natAdd_um_zero : (Fin.natAdd 1 (0 : Fin 1) : Fin (1 + 1)) = (1 : Fin 2) := rfl

/-- Um diagrama `1 → 1` relaciona `x` com `y` exatamente quando `y = c · x`, sendo `c` a
única entrada da sua matriz. -/
theorem toRel_um (d : Diag 1 1) (x y : Fin 1 → ℚ) :
    toRel d x y ↔ y 0 = toMatrix d 0 0 * x 0 := by
  rw [toRel_iff_mulVec]
  simp [funext_iff, Fin.forall_fin_one, Matrix.mulVec, dotProduct]

/-- Dois diagramas `1 → 1` são iguais quando têm o mesmo escalar. -/
theorem mesmoComportamento_um {d e : Diag 1 1} :
    MesmoComportamento d e ↔ toMatrix d 0 0 = toMatrix e 0 0 := by
  rw [mesmoComportamento_iff_toMatrix]
  constructor
  · intro h
    rw [h]
  · intro h
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact h

/-- Escalares em série se multiplicam. -/
theorem toMatrix_seq_um (d e : Diag 1 1) :
    toMatrix (d ⨾ e) 0 0 = toMatrix e 0 0 * toMatrix d 0 0 := by
  simp [Matrix.mul_apply]

/-- **Soma de escalares** (relação): copiar, aplicar `A` e `B` e somar. -/
theorem toRel_somaEscalares (A B : Diag 1 1) (x y : Fin 1 → ℚ) :
    toRel (copia ⨾ (A ⊕ₚ B) ⨾ soma) x y ↔
      y 0 = (toMatrix A 0 0 + toMatrix B 0 0) * x 0 := by
  -- primeiro desmontar a série e o paralelo (o diagrama inteiro também é `1 → 1`!)
  simp only [toRel_seq, toRel_par]
  simp only [toRel_um, Function.comp_apply, castAdd_um_zero, natAdd_um_zero]
  simp only [toRel]
  constructor
  · rintro ⟨w, ⟨v, ⟨hv0, hv1⟩, h1, h2⟩, hy⟩
    simp only [hy, h1, h2, hv0, hv1]
    ring
  · intro hy
    refine ⟨![toMatrix A 0 0 * x 0, toMatrix B 0 0 * x 0],
      ⟨![x 0, x 0], ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · simp only [hy, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- **Soma de escalares** (matriz): o escalar de `cópia ; (A ⊕ B) ; soma` é a soma dos dois. -/
theorem toMatrix_somaEscalares (A B : Diag 1 1) :
    toMatrix (copia ⨾ (A ⊕ₚ B) ⨾ soma) 0 0 = toMatrix A 0 0 + toMatrix B 0 0 := by
  have h := (toRel_um (copia ⨾ (A ⊕ₚ B) ⨾ soma) ![1]
    ![toMatrix (copia ⨾ (A ⊕ₚ B) ⨾ soma) 0 0]).2 (by simp only [Matrix.cons_val_zero, mul_one])
  rw [toRel_somaEscalares] at h
  simpa only [Matrix.cons_val_zero, mul_one] using h

/-- Todo escalar passa pela cópia: `d ; cópia = cópia ; (d ⊕ d)`. -/
theorem um_copia (d : Diag 1 1) : MesmoComportamento (d ⨾ copia) (copia ⨾ (d ⊕ₚ d)) := by
  intro x y
  simp only [toRel_seq, toRel_par, toRel_um, Function.comp_apply, castAdd_um_zero,
    natAdd_um_zero]
  simp only [toRel]
  constructor
  · rintro ⟨w, hw, h0, h1⟩
    exact ⟨![x 0, x 0], ⟨by simp, by simp⟩, by simp [h0, hw], by simp [h1, hw]⟩
  · rintro ⟨v, ⟨hv0, hv1⟩, h0, h1⟩
    exact ⟨![toMatrix d 0 0 * x 0], by simp, by simp [h0, hv0], by simp [h1, hv1]⟩

/-- Todo escalar distribui sobre a soma: `(d ⊕ d) ; soma = soma ; d`. -/
theorem um_distributiva (d : Diag 1 1) :
    MesmoComportamento ((d ⊕ₚ d) ⨾ soma) (soma ⨾ d) := by
  intro x y
  simp only [toRel_seq, toRel_par, toRel_um, Function.comp_apply, castAdd_um_zero,
    natAdd_um_zero]
  simp only [toRel]
  constructor
  · rintro ⟨w, ⟨h0, h1⟩, hy⟩
    refine ⟨![x 0 + x 1], by simp, ?_⟩
    simp only [hy, h0, h1, Matrix.cons_val_zero]
    ring
  · rintro ⟨w, hw, hy⟩
    refine ⟨![toMatrix d 0 0 * x 0, toMatrix d 0 0 * x 1], ⟨by simp, by simp⟩, ?_⟩
    simp only [hy, hw, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-! ## Os naturais -/

/-- O escalar do diagrama `n` é `n`. -/
theorem toMatrix_natural_val (n : ℕ) : toMatrix (natural n) 0 0 = n := by
  induction n with
  | zero => simp [natural]
  | succ n ih =>
    rw [show natural (n + 1) = copia ⨾ (natural n ⊕ₚ Diag.id) ⨾ soma from rfl,
      toMatrix_somaEscalares, ih, toMatrix_id]
    simp

/-- O diagrama `n` é a matriz `[n]`: ele multiplica o fio por `n`. -/
theorem toMatrix_natural (n : ℕ) : toMatrix (natural n) = !![(n : ℚ)] := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, toMatrix_natural_val]
  simp

/-- O diagrama `n` relaciona `x` com `n · x`. -/
theorem toRel_natural (n : ℕ) (x y : Fin 1 → ℚ) : toRel (natural n) x y ↔ y 0 = n * x 0 := by
  rw [toRel_um, toMatrix_natural_val]

/-- **`n` passa pela cópia** (exercício da aula). -/
theorem natural_copia (n : ℕ) :
    MesmoComportamento (natural n ⨾ copia) (copia ⨾ (natural n ⊕ₚ natural n)) :=
  um_copia (natural n)

/-- **Distributividade** `n(x + y) = nx + ny` (exercício da aula). Note que é um **teorema**,
não um axioma. -/
theorem natural_distributiva (n : ℕ) :
    MesmoComportamento ((natural n ⊕ₚ natural n) ⨾ soma) (soma ⨾ natural n) :=
  um_distributiva (natural n)

/-- **Soma de escalares** (aula): copiar, multiplicar por `m` e por `k` e somar é multiplicar
por `m + k`. -/
theorem natural_soma (m k : ℕ) :
    MesmoComportamento (copia ⨾ (natural m ⊕ₚ natural k) ⨾ soma) (natural (m + k)) := by
  rw [mesmoComportamento_um, toMatrix_somaEscalares, toMatrix_natural_val, toMatrix_natural_val,
    toMatrix_natural_val, Nat.cast_add]

/-- O exemplo da aula: **2 + 3 = 5**. -/
theorem dois_mais_tres :
    MesmoComportamento (copia ⨾ (natural 2 ⊕ₚ natural 3) ⨾ soma) (natural 5) :=
  natural_soma 2 3

/-- **`m` seguido de `n` é `m · n`** (aula). -/
theorem natural_seq (m n : ℕ) :
    MesmoComportamento (natural m ⨾ natural n) (natural (m * n)) := by
  rw [mesmoComportamento_um, toMatrix_seq_um, toMatrix_natural_val, toMatrix_natural_val,
    toMatrix_natural_val, Nat.cast_mul]
  ring

end Diagramas
