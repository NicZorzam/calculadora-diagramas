import DiagramasLean.Naturais

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Distributividade dos naturais **pelos axiomas** (prova "do quadro")

Em `Naturais.lean` a distributividade `n(x + y) = nx + ny` foi provada pela semântica.
Aqui ela é provada como na aula: **por indução em `n`**, reescrevendo diagramas com
os axiomas (`Axiomas.lean`), a lei 1D×2D e a hipótese de indução, num `calc` em que cada
passo é um movimento do desenho.

Como na Parte II, os movimentos que são "de graça" no desenho (mudar parênteses, desenhar um
pedaço depois do outro, deslizar caixas pelos fios) são **regras estruturais**, provadas uma
vez pela semântica:

* `por_associatividade`: mudar os parênteses de uma série;
* `zero_par_zero_seq`, `zero_seq_id`, `id_par_id_soma`: desenhar em dois tempos / fio identidade;
* `deslizar`: caixas `1 → 1` deslizam pelo twist do meio.

Além disso, `misturar_somas` (somar quatro fios em outra ordem dá o mesmo) é consequência da
associatividade e da comutatividade da soma; aqui ela é verificada pelas matrizes.

Notação: `d ≋ e` é `MesmoComportamento d e` (igualdade de diagramas).
-/

namespace Diagramas

open Matrix
open Diag (soma zero copia descarte twist escalar)

@[inherit_doc] scoped infix:50 " ≋ " => MesmoComportamento

instance {m n : ℕ} :
    Trans (@MesmoComportamento m n) (@MesmoComportamento m n) (@MesmoComportamento m n) :=
  ⟨MesmoComportamento.trans⟩

/-- Regra estrutural: mudar os parênteses de uma composição em série (verificado pelas
matrizes: o produto de matrizes é associativo). -/
macro "por_associatividade" : tactic =>
  `(tactic| exact (mesmoComportamento_iff_toMatrix _ _).2
    (by simp only [toMatrix_seq, Matrix.mul_assoc]))

/-! ## Regras estruturais -/

/-- Dois zeros lado a lado = um zero e depois outro (desenhar em dois tempos). -/
theorem zero_par_zero_seq : zero ⊕ₚ zero ≋ zero ⨾ (zero ⊕ₚ Diag.id) :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- O fio identidade depois do zero não muda nada. -/
theorem zero_seq_id : zero ⨾ Diag.id ≋ zero :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- Dois fios identidade seguidos da soma = a soma seguida do fio identidade. -/
theorem id_par_id_soma : (Diag.id ⊕ₚ Diag.id) ⨾ soma ≋ soma ⨾ Diag.id :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-- Somar quatro fios trocando os dois do meio dá o mesmo resultado
(consequência da associatividade e da comutatividade da soma). -/
theorem misturar_somas :
    ((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id) ⨾ ((soma ⊕ₚ soma) ⨾ soma) ≋ (soma ⊕ₚ soma) ⨾ soma :=
  (mesmoComportamento_iff_toMatrix _ _).2 (by decide +kernel)

/-! ### Índices dos fios em diagramas de quatro fios -/

@[simp] theorem idx_a0 : (Fin.castAdd 1 (Fin.castAdd 2 (0 : Fin 1)) : Fin (1 + 2 + 1)) =
    (0 : Fin 4) := rfl
@[simp] theorem idx_a1 : (Fin.castAdd 1 (Fin.natAdd 1 (0 : Fin 2)) : Fin (1 + 2 + 1)) =
    (1 : Fin 4) := rfl
@[simp] theorem idx_a2 : (Fin.castAdd 1 (Fin.natAdd 1 (1 : Fin 2)) : Fin (1 + 2 + 1)) =
    (2 : Fin 4) := rfl
@[simp] theorem idx_a3 : (Fin.natAdd (1 + 2) (0 : Fin 1) : Fin (1 + 2 + 1)) = (3 : Fin 4) := rfl
@[simp] theorem idx_b0 :
    (Fin.castAdd (1 + 1) (Fin.castAdd 1 (0 : Fin 1)) : Fin (1 + 1 + (1 + 1))) = (0 : Fin 4) :=
  rfl
@[simp] theorem idx_b1 :
    (Fin.castAdd (1 + 1) (Fin.natAdd 1 (0 : Fin 1)) : Fin (1 + 1 + (1 + 1))) = (1 : Fin 4) :=
  rfl
@[simp] theorem idx_b2 :
    (Fin.natAdd (1 + 1) (Fin.castAdd 1 (0 : Fin 1)) : Fin (1 + 1 + (1 + 1))) = (2 : Fin 4) :=
  rfl
@[simp] theorem idx_b3 :
    (Fin.natAdd (1 + 1) (Fin.natAdd 1 (0 : Fin 1)) : Fin (1 + 1 + (1 + 1))) = (3 : Fin 4) :=
  rfl

/-- **Deslizar caixas pelo twist** (regra estrutural, "Regra 3" dos slides: geradores podem
escorregar pelos fios): trocar os fios do meio e aplicar `A, B, C, D` é o mesmo que aplicar
`A, C, B, D` e depois trocar os fios do meio. -/
theorem deslizar (A B C D : Diag 1 1) :
    ((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id) ⨾ ((A ⊕ₚ B) ⊕ₚ (C ⊕ₚ D)) ≋
      ((A ⊕ₚ C) ⊕ₚ (B ⊕ₚ D)) ⨾ ((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id) := by
  intro x z
  simp only [toRel_seq, toRel_par]
  simp only [toRel_um, toMatrix_id, Matrix.one_apply_eq, one_mul]
  simp only [toRel, Function.comp_apply, idx_a0, idx_a1, idx_a2, idx_a3, idx_b0, idx_b1,
    idx_b2, idx_b3]
  constructor
  · rintro ⟨w, ⟨⟨h0, h1, h2⟩, h3⟩, ⟨e0, e1⟩, e2, e3⟩
    refine ⟨![toMatrix A 0 0 * x 0, toMatrix C 0 0 * x 1, toMatrix B 0 0 * x 2,
      toMatrix D 0 0 * x 3], ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;> simp [*]
  · rintro ⟨w, ⟨⟨h0, h1⟩, h2, h3⟩, ⟨e0, e1, e2⟩, e3⟩
    refine ⟨![x 0, x 2, x 1, x 3], ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [*]

/-! ## Um lema: dois zeros somados dão zero (pelo axioma da unidade) -/

/-- `0 + 0 = 0` em diagramas, a partir do axioma "o zero é a unidade da soma". -/
theorem zero_par_zero_soma : (zero ⊕ₚ zero) ⨾ soma ≋ zero :=
  calc (zero ⊕ₚ zero) ⨾ soma
      -- desenhar os dois zeros em dois tempos
      _ ≋ (zero ⨾ (zero ⊕ₚ Diag.id)) ⨾ soma := zero_par_zero_seq.seq (.refl _)
      _ ≋ zero ⨾ ((zero ⊕ₚ Diag.id) ⨾ soma) := by por_associatividade
      -- axioma: o zero é a unidade da soma
      _ ≋ zero ⨾ Diag.id := (MesmoComportamento.refl _).seq soma_unidade
      _ ≋ zero := zero_seq_id

/-! ## A distributividade, por indução -/

/-- **Distributividade `n(x + y) = nx + ny`, provada pelos axiomas, por indução em `n`.**
É um teorema, não um axioma (aula de 21/10). -/
theorem distributiva_axiomas (n : ℕ) :
    (natural n ⊕ₚ natural n) ⨾ soma ≋ soma ⨾ natural n := by
  induction n with
  | zero =>
    -- caso base: `0 := descarte ; zero`
    change ((descarte ⨾ zero) ⊕ₚ (descarte ⨾ zero)) ⨾ soma ≋ soma ⨾ (descarte ⨾ zero)
    calc ((descarte ⨾ zero) ⊕ₚ (descarte ⨾ zero)) ⨾ soma
        -- 1D×2D: primeiro os dois descartes, depois os dois zeros
        _ ≋ ((descarte ⊕ₚ descarte) ⨾ (zero ⊕ₚ zero)) ⨾ soma :=
          (lei_1D_2D descarte zero descarte zero).symm.seq (.refl _)
        _ ≋ (descarte ⊕ₚ descarte) ⨾ ((zero ⊕ₚ zero) ⨾ soma) := by por_associatividade
        -- dois zeros somados dão zero
        _ ≋ (descarte ⊕ₚ descarte) ⨾ zero := (MesmoComportamento.refl _).seq zero_par_zero_soma
        -- axioma: somar e descartar é descartar as duas entradas
        _ ≋ (soma ⨾ descarte) ⨾ zero := soma_descarte.symm.seq (.refl _)
        _ ≋ soma ⨾ (descarte ⨾ zero) := by por_associatividade
  | succ n ih =>
    -- passo: `n + 1 := cópia ; (n ⊕ id) ; soma`; hipótese `ih`: `(n ⊕ n) ; soma ≋ soma ; n`
    change ((copia ⨾ (natural n ⊕ₚ Diag.id) ⨾ soma) ⊕ₚ (copia ⨾ (natural n ⊕ₚ Diag.id) ⨾ soma)) ⨾
        soma ≋ soma ⨾ (copia ⨾ (natural n ⊕ₚ Diag.id) ⨾ soma)
    calc ((copia ⨾ (natural n ⊕ₚ Diag.id) ⨾ soma) ⊕ₚ (copia ⨾ (natural n ⊕ₚ Diag.id) ⨾ soma)) ⨾
          soma
        -- 1D×2D: separar as somas de dentro
        _ ≋ ((copia ⨾ (natural n ⊕ₚ Diag.id)) ⊕ₚ (copia ⨾ (natural n ⊕ₚ Diag.id))) ⨾
              (soma ⊕ₚ soma) ⨾ soma :=
          (lei_1D_2D _ _ _ _).symm.seq (.refl _)
        -- 1D×2D: separar as cópias das caixas
        _ ≋ ((copia ⊕ₚ copia) ⨾ ((natural n ⊕ₚ Diag.id) ⊕ₚ (natural n ⊕ₚ Diag.id))) ⨾
              (soma ⊕ₚ soma) ⨾ soma :=
          ((lei_1D_2D _ _ _ _).symm.seq (.refl _)).seq (.refl _)
        _ ≋ (copia ⊕ₚ copia) ⨾ (((natural n ⊕ₚ Diag.id) ⊕ₚ (natural n ⊕ₚ Diag.id)) ⨾
              ((soma ⊕ₚ soma) ⨾ soma)) := by
          por_associatividade
        -- somar os quatro fios em outra ordem (associatividade e comutatividade da soma)
        _ ≋ (copia ⊕ₚ copia) ⨾ (((natural n ⊕ₚ Diag.id) ⊕ₚ (natural n ⊕ₚ Diag.id)) ⨾
              (((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id) ⨾ ((soma ⊕ₚ soma) ⨾ soma))) :=
          (MesmoComportamento.refl _).seq ((MesmoComportamento.refl _).seq misturar_somas.symm)
        _ ≋ (copia ⊕ₚ copia) ⨾ ((((natural n ⊕ₚ Diag.id) ⊕ₚ (natural n ⊕ₚ Diag.id)) ⨾
              ((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id)) ⨾ ((soma ⊕ₚ soma) ⨾ soma)) := by
          por_associatividade
        -- deslizar as caixas pelo twist: as duas caixas `n` ficam juntas
        _ ≋ (copia ⊕ₚ copia) ⨾ ((((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id) ⨾
              ((natural n ⊕ₚ natural n) ⊕ₚ (Diag.id ⊕ₚ Diag.id))) ⨾ ((soma ⊕ₚ soma) ⨾ soma)) :=
          (MesmoComportamento.refl _).seq
            ((deslizar (natural n) (natural n) Diag.id Diag.id).symm.seq (.refl _))
        _ ≋ ((copia ⊕ₚ copia) ⨾ ((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id)) ⨾
              ((((natural n ⊕ₚ natural n) ⊕ₚ (Diag.id ⊕ₚ Diag.id)) ⨾ (soma ⊕ₚ soma)) ⨾ soma) := by
          por_associatividade
        -- 1D×2D: cada par de caixas com a sua soma
        _ ≋ ((copia ⊕ₚ copia) ⨾ ((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id)) ⨾
              ((((natural n ⊕ₚ natural n) ⨾ soma) ⊕ₚ ((Diag.id ⊕ₚ Diag.id) ⨾ soma)) ⨾ soma) :=
          (MesmoComportamento.refl _).seq ((lei_1D_2D _ _ _ _).seq (.refl _))
        -- HIPÓTESE DE INDUÇÃO (em cima) e o fio identidade (embaixo)
        _ ≋ ((copia ⊕ₚ copia) ⨾ ((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id)) ⨾
              (((soma ⨾ natural n) ⊕ₚ (soma ⨾ Diag.id)) ⨾ soma) :=
          (MesmoComportamento.refl _).seq ((ih.par id_par_id_soma).seq (.refl _))
        -- 1D×2D de volta: primeiro as duas somas, depois `n ⊕ id`
        _ ≋ ((copia ⊕ₚ copia) ⨾ ((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id)) ⨾
              (((soma ⊕ₚ soma) ⨾ (natural n ⊕ₚ Diag.id)) ⨾ soma) :=
          (MesmoComportamento.refl _).seq ((lei_1D_2D _ _ _ _).symm.seq (.refl _))
        _ ≋ (((copia ⊕ₚ copia) ⨾ ((Diag.id ⊕ₚ twist) ⊕ₚ Diag.id)) ⨾ (soma ⊕ₚ soma)) ⨾
              ((natural n ⊕ₚ Diag.id) ⨾ soma) := by
          por_associatividade
        -- axioma "desenrolar os fios", de trás para a frente: é soma seguida de cópia
        _ ≋ (soma ⨾ copia) ⨾ ((natural n ⊕ₚ Diag.id) ⨾ soma) :=
          desenrolar_fios.symm.seq (.refl _)
        _ ≋ soma ⨾ (copia ⨾ (natural n ⊕ₚ Diag.id) ⨾ soma) := by
          por_associatividade

end Diagramas
