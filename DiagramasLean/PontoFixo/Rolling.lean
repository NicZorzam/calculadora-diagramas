import DiagramasLean.PontoFixo.Regras

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Parte II — Menor pré-ponto fixo e a rolling rule

* **F3**: a especificação usual do menor pré-ponto fixo (regras de computação e de indução,
  Especificação 1.1 do artigo e quadro de 18/11), a versão equacional (Teorema 2.15) e a
  versão em diagrama (Teorema 4.3): `m` é o menor pré-ponto fixo de `f` exatamente quando o
  laço em volta de `f` é o diagrama `ponto m`.
* **F4**: a **rolling rule** `μ(f ∘ g) = f(μ(g ∘ f))`.
  - `rolling_grafica` (Teorema 4.5): a igualdade de diagramas, provada com os mesmos passos do
    Cálculo 4.4 do artigo (C1, D7 e a saída do laço);
  - `rolling_rule` (Teorema 2.20) e `rolling_rule_igualdade` (Teorema 2.19);
  - `rolling_mathlib`: conferência com o enunciado `OrderHom.map_lfp_comp` da Mathlib.
-/

namespace PontoFixo

variable {α β : Type*}

/-! ## F3: o menor pré-ponto fixo -/

/-- `m` é o **menor pré-ponto fixo** de `f` (Especificação 1.1 do artigo; quadro de 18/11):
regra de computação `f m ≤ m` e regra de indução `f x ≤ x → m ≤ x`. -/
structure EhMenorPrePonto [Preorder α] (f : α →o α) (m : α) : Prop where
  /-- Regra de computação: `m` é pré-ponto fixo. -/
  computacao : f m ≤ m
  /-- Regra de indução: `m` está abaixo de todo pré-ponto fixo. -/
  inducao : ∀ x, f x ≤ x → m ≤ x

/-- Numa ordem parcial, o menor pré-ponto fixo é único. -/
theorem EhMenorPrePonto.unico [PartialOrder α] {f : α →o α} {m m' : α}
    (hm : EhMenorPrePonto f m) (hm' : EhMenorPrePonto f m') : m = m' :=
  le_antisymm (hm.inducao _ hm'.computacao) (hm'.inducao _ hm.computacao)

section Especificacao

variable [Preorder α]

/-- **Teorema 2.15 do artigo** (especificação equacional): `m` é o menor pré-ponto fixo de `f`
se, e somente se, para todo `y`, `m ≤ y ↔ ∃ x, f x ≤ x ≤ y`. -/
theorem ehMenorPrePonto_iff (f : α →o α) (m : α) :
    EhMenorPrePonto f m ↔ ∀ y, m ≤ y ↔ ∃ x, f x ≤ x ∧ x ≤ y := by
  constructor
  · intro hm y
    constructor
    · intro hy
      exact ⟨m, hm.computacao, hy⟩
    · rintro ⟨x, hx, hxy⟩
      exact (hm.inducao x hx).trans hxy
  · intro h
    obtain ⟨x, hx, hxm⟩ := (h m).1 le_rfl
    have hmx : m ≤ x := (h x).2 ⟨x, hx, le_rfl⟩
    exact ⟨(f.monotone hmx).trans (hx.trans hxm), fun y hy => (h y).2 ⟨y, hy, le_rfl⟩⟩

/-- **Teorema 4.3 do artigo** (especificação gráfica): `m` é o menor pré-ponto fixo de `f`
se, e somente se, o laço em volta de `f` (seguido da cópia) é o diagrama `ponto m`. -/
theorem ehMenorPrePonto_iff_laco (f : α →o α) (m : α) :
    EhMenorPrePonto f m ↔ laco (caixa f ⨾ copia) = ponto m := by
  rw [ehMenorPrePonto_iff]
  constructor
  · intro h
    apply Relacao.ext
    intro u y
    cases u
    rw [laco_caixa_copia]
    exact (h y).symm
  · intro h y
    have h2 : laco (caixa f ⨾ copia) () y ↔ ponto m () y := by rw [h]
    rw [laco_caixa_copia] at h2
    exact h2.symm

end Especificacao

/-! ## F4: a rolling rule -/

section Rolling

variable [Preorder α] [Preorder β]

/-- Um elemento seguido de uma função é o elemento imagem: `a ⨾ f = f a`. -/
theorem ponto_seq_caixa (a : α) (f : α →o β) : ponto a ⨾ caixa f = ponto (f a) := by
  apply Relacao.ext
  intro u y
  simp only [PontoFixo.seq, ponto, caixa]
  constructor
  · rintro ⟨c, hac, hfc⟩
    exact (f.monotone hac).trans hfc
  · intro h
    exact ⟨a, le_rfl, h⟩

/-- **Rolling rule gráfica (Teorema 4.5 do artigo)**, sem supor que os pontos fixos existam:
o laço em volta de `g` e `f` é igual ao laço em volta de `f` e `g`, seguido de `f`.

A prova segue o Cálculo 4.4 do artigo: `f` passa pela cópia (C1), a cópia de `f` que está
no laço dá a volta (D7) e a outra sai do laço. -/
theorem rolling_grafica (f : β →o α) (g : α →o β) :
    laco (caixa g ⨾ caixa f ⨾ copia) = laco (caixa f ⨾ caixa g ⨾ copia) ⨾ caixa f := by
  have hQ : Viavel (caixa g ⨾ copia ⨾ ((fio : Relacao β β) ⊗ caixa f)) :=
    ((viavel_caixa g).seq viavel_copia).seq (viavel_fio.par (viavel_caixa f))
  calc laco (caixa g ⨾ caixa f ⨾ copia)
      -- C1: `f` passa pela cópia
      _ = laco (caixa g ⨾ (copia ⨾ (caixa f ⊗ caixa f))) := by
        simp only [seq_assoc, caixa_copia]
      -- separar as duas cópias de `f`: primeiro a de baixo (saída), depois a de cima (laço)
      _ = laco ((caixa g ⨾ copia ⨾ ((fio : Relacao β β) ⊗ caixa f)) ⨾
            (caixa f ⊗ (fio : Relacao α α))) := by
        rw [par_eq_seq' (viavel_caixa f) (viavel_caixa f)]
        simp only [seq_assoc]
      -- D7: a cópia de `f` que está no laço dá a volta
      _ = laco (caixa f ⨾ (caixa g ⨾ copia ⨾ ((fio : Relacao β β) ⊗ caixa f))) :=
        (laco_rolar (viavel_caixa f) hQ).symm
      -- a cópia de `f` do fio de saída sai do laço
      _ = laco (caixa f ⨾ caixa g ⨾ copia) ⨾ caixa f := by
        rw [laco_seq]
        simp only [seq_assoc]

/-- **Rolling rule (Teorema 2.20 do artigo)**: se `g ∘ f` tem menor pré-ponto fixo `m`,
então `f ∘ g` também tem, e ele é `f m`. Ou seja, `μ(f ∘ g) = f(μ(g ∘ f))`. -/
theorem rolling_rule {f : β →o α} {g : α →o β} {m : β}
    (hm : EhMenorPrePonto (g.comp f) m) : EhMenorPrePonto (f.comp g) (f m) := by
  rw [ehMenorPrePonto_iff_laco] at hm ⊢
  rw [← caixa_seq_caixa, rolling_grafica, caixa_seq_caixa, hm, ponto_seq_caixa]

end Rolling

/-- **Rolling rule (Teorema 2.19 do artigo)**: se `f ∘ g` e `g ∘ f` têm menores pré-pontos
fixos `m₁` e `m₂`, então `m₁ = f m₂`. -/
theorem rolling_rule_igualdade [PartialOrder α] [Preorder β] {f : β →o α} {g : α →o β}
    {m₁ : α} {m₂ : β} (h₁ : EhMenorPrePonto (f.comp g) m₁)
    (h₂ : EhMenorPrePonto (g.comp f) m₂) : m₁ = f m₂ :=
  h₁.unico (rolling_rule h₂)

/-! ## Conferência com a Mathlib -/

/-- Em reticulados completos, o `lfp` da Mathlib é o menor pré-ponto fixo. -/
theorem ehMenorPrePonto_lfp [CompleteLattice α] (f : α →o α) :
    EhMenorPrePonto f (OrderHom.lfp f) :=
  ⟨(OrderHom.map_lfp f).le, fun _ hx => OrderHom.lfp_le f hx⟩

/-- **Conferência cruzada**: a rolling rule da Mathlib (`OrderHom.map_lfp_comp`), deduzida da
nossa versão em diagramas. -/
theorem rolling_mathlib [CompleteLattice α] [CompleteLattice β] (f : β →o α) (g : α →o β) :
    f (OrderHom.lfp (g.comp f)) = OrderHom.lfp (f.comp g) :=
  (rolling_rule_igualdade (ehMenorPrePonto_lfp (f.comp g))
    (ehMenorPrePonto_lfp (g.comp f))).symm

/-- O enunciado acima é exatamente o da Mathlib. -/
example [CompleteLattice α] [CompleteLattice β] (f : β →o α) (g : α →o β) :
    f (OrderHom.lfp (g.comp f)) = OrderHom.lfp (f.comp g) :=
  OrderHom.map_lfp_comp f g

end PontoFixo
