import DiagramasLean.PontoFixo.Rolling

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Parte II — Fusão de pontos fixos

Teorema da fusão (quadro de 18/11): se `f` é adjunta à esquerda e `f ∘ g = h ∘ f`, então
`f(μg) = μh`.

No artigo (Seção 4.4), com os nomes `ℓ` (a adjunta), `f` e `g`:
* `fusao_le` (Lema 4.14, Cálculo 4.12): se `f ⨾ ℓ ⊆ ℓ ⨾ g`, o laço de `f` seguido de `ℓ`
  está contido no laço de `g`. Passos: saída do laço, C6, C1, D7, hipótese, C5.
* `fusao_ge` (Lema 4.15, Cálculo 4.13): se `f ⨾ ℓ ⊇ ℓ ⨾ g` e `ℓ ⊣ r`, vale a inclusão contrária.
  Passos: G6, C1, D7, hipótese, G5.
* `fusao_grafica` (Teorema 4.16): com igualdade, os dois diagramas são iguais.
* `fusao` (Teorema 4.17): se `f` tem menor pré-ponto fixo `m`, então `g` tem, e ele é `ℓ m`.

Como no artigo, a prova **não é só por igualdades**: os passos C5, C6, G5 e G6 e as hipóteses
são inclusões (`≤`), e a igualdade final sai por antissimetria.

Por fim, `fusao_quadro` repete o enunciado com a notação do quadro, e `fusao_lfp` dá a versão
com o `lfp` da Mathlib (que não tem a fusão).
-/

namespace PontoFixo

variable {α β γ δ ε ζ η : Type*}

/-! ## Duas regras auxiliares, na forma "com algo antes" -/

/-- A lei 1D×2D com um diagrama `X` antes. -/
theorem seq_par_seq_par (X : Relacao ε (α × γ)) (R : Relacao α β) (S : Relacao γ δ)
    (R' : Relacao β ζ) (S' : Relacao δ η) :
    X ⨾ (R ⊗ S) ⨾ (R' ⊗ S') = X ⨾ ((R ⨾ R') ⊗ (S ⨾ S')) := by
  rw [seq_assoc, par_seq_par]

/-- C1 com um diagrama `X` antes: `X ⨾ h ⨾ cópia = X ⨾ cópia ⨾ (h ⊗ h)`. -/
theorem seq_caixa_copia [Preorder α] [Preorder β] (X : Relacao γ α) (h : α →o β) :
    X ⨾ caixa h ⨾ copia = X ⨾ copia ⨾ (caixa h ⊗ caixa h) := by
  simp only [seq_assoc, caixa_copia]

variable [Preorder α] [Preorder β]

/-! ## As duas inclusões -/

/-- **Lema 4.14 do artigo** (Cálculo 4.12): se `f ⨾ ℓ ⊆ ℓ ⨾ g`, então o laço de `f`
seguido de `ℓ` está contido no laço de `g`. -/
theorem fusao_le {f : α →o α} {ℓ : α →o β} {g : β →o β}
    (hH1 : caixa f ⨾ caixa ℓ ≤ caixa ℓ ⨾ caixa g) :
    laco (caixa f ⨾ copia) ⨾ caixa ℓ ≤ laco (caixa g ⨾ copia) := by
  have hQ : Viavel (caixa f ⨾ caixa ℓ ⨾ copia) :=
    ((viavel_caixa f).seq (viavel_caixa ℓ)).seq viavel_copia
  calc laco (caixa f ⨾ copia) ⨾ caixa ℓ
      -- `ℓ` entra no laço, pelo fio de saída
      _ = laco (caixa f ⨾ copia ⨾ ((fio : Relacao α α) ⊗ caixa ℓ)) := laco_seq _ _
      -- C6: no fio do laço, `fio ⊆ ℓ ⨾ ℓ̄`
      _ ≤ laco (caixa f ⨾ copia ⨾ ((caixa ℓ ⨾ caixaVirada ℓ) ⊗ caixa ℓ)) :=
        laco_mono (seq_mono le_rfl (par_mono (fio_le_caixa_seq_caixaVirada ℓ) le_rfl))
      -- separar: primeiro `ℓ ⊗ ℓ`, depois `ℓ̄` no fio do laço
      _ = laco (caixa f ⨾ copia ⨾ (caixa ℓ ⊗ caixa ℓ) ⨾ (caixaVirada ℓ ⊗ (fio : Relacao β β))) := by
        rw [seq_par_seq_par, seq_fio (viavel_caixa ℓ)]
      -- C1 (de trás para a frente): as duas cópias de `ℓ` voltam para antes da cópia
      _ = laco (caixa f ⨾ caixa ℓ ⨾ copia ⨾ (caixaVirada ℓ ⊗ (fio : Relacao β β))) := by
        rw [seq_caixa_copia]
      -- D7: `ℓ̄` dá a volta no laço
      _ = laco (caixaVirada ℓ ⨾ (caixa f ⨾ caixa ℓ ⨾ copia)) :=
        (laco_rolar (viavel_caixaVirada ℓ) hQ).symm
      -- hipótese H1: `f ⨾ ℓ ⊆ ℓ ⨾ g`
      _ ≤ laco (caixaVirada ℓ ⨾ (caixa ℓ ⨾ caixa g ⨾ copia)) :=
        laco_mono (seq_mono le_rfl (seq_mono hH1 le_rfl))
      _ = laco (caixaVirada ℓ ⨾ caixa ℓ ⨾ caixa g ⨾ copia) := by
        simp only [seq_assoc]
      -- C5: `ℓ̄ ⨾ ℓ ⊆ fio`
      _ ≤ laco ((fio : Relacao β β) ⨾ caixa g ⨾ copia) :=
        laco_mono (seq_mono (seq_mono (caixaVirada_seq_caixa_le ℓ) le_rfl) le_rfl)
      _ = laco (caixa g ⨾ copia) := by
        rw [fio_seq (viavel_caixa g)]

/-- **Lema 4.15 do artigo** (Cálculo 4.13): se `ℓ ⊣ r` e `ℓ ⨾ g ⊆ f ⨾ ℓ`, então o laço de `g`
está contido no laço de `f` seguido de `ℓ`. -/
theorem fusao_ge {f : α →o α} {ℓ : α →o β} {r : β →o α} {g : β →o β}
    (gc : GaloisConnection ℓ r) (hH2 : caixa ℓ ⨾ caixa g ≤ caixa f ⨾ caixa ℓ) :
    laco (caixa g ⨾ copia) ≤ laco (caixa f ⨾ copia) ⨾ caixa ℓ := by
  have hQ : Viavel (caixa f ⨾ caixa ℓ ⨾ copia) :=
    ((viavel_caixa f).seq (viavel_caixa ℓ)).seq viavel_copia
  calc laco (caixa g ⨾ copia)
      _ = laco ((fio : Relacao β β) ⨾ caixa g ⨾ copia) := by
        rw [fio_seq (viavel_caixa g)]
      -- G5: `fio ⊆ r ⨾ ℓ`
      _ ≤ laco (caixa r ⨾ caixa ℓ ⨾ caixa g ⨾ copia) :=
        laco_mono (seq_mono (seq_mono (fio_le_caixa_seq_caixa gc) le_rfl) le_rfl)
      _ = laco (caixa r ⨾ (caixa ℓ ⨾ caixa g ⨾ copia)) := by
        simp only [seq_assoc]
      -- hipótese H2: `ℓ ⨾ g ⊆ f ⨾ ℓ`
      _ ≤ laco (caixa r ⨾ (caixa f ⨾ caixa ℓ ⨾ copia)) :=
        laco_mono (seq_mono le_rfl (seq_mono hH2 le_rfl))
      -- D7: `r` dá a volta no laço
      _ = laco (caixa f ⨾ caixa ℓ ⨾ copia ⨾ (caixa r ⊗ (fio : Relacao β β))) :=
        laco_rolar (viavel_caixa r) hQ
      -- C1: `ℓ` passa pela cópia
      _ = laco (caixa f ⨾ copia ⨾ (caixa ℓ ⊗ caixa ℓ) ⨾ (caixa r ⊗ (fio : Relacao β β))) := by
        rw [seq_caixa_copia]
      _ = laco (caixa f ⨾ copia ⨾ ((caixa ℓ ⨾ caixa r) ⊗ caixa ℓ)) := by
        rw [seq_par_seq_par, seq_fio (viavel_caixa ℓ)]
      -- G6: `ℓ ⨾ r ⊆ fio`
      _ ≤ laco (caixa f ⨾ copia ⨾ ((fio : Relacao α α) ⊗ caixa ℓ)) :=
        laco_mono (seq_mono le_rfl (par_mono (caixa_seq_caixa_le_fio gc) le_rfl))
      -- `ℓ` sai do laço, pelo fio de saída
      _ = laco (caixa f ⨾ copia) ⨾ caixa ℓ := (laco_seq _ _).symm

/-! ## A fusão -/

/-- **Fusão gráfica (Teorema 4.16 do artigo)**, sem supor que os pontos fixos existam:
se `f ⨾ ℓ = ℓ ⨾ g` e `ℓ` é adjunta à esquerda, o laço de `f` seguido de `ℓ` é o laço de `g`. -/
theorem fusao_grafica {f : α →o α} {ℓ : α →o β} {r : β →o α} {g : β →o β}
    (gc : GaloisConnection ℓ r) (hcomm : caixa f ⨾ caixa ℓ = caixa ℓ ⨾ caixa g) :
    laco (caixa f ⨾ copia) ⨾ caixa ℓ = laco (caixa g ⨾ copia) :=
  le_antisymm (fusao_le hcomm.le) (fusao_ge gc hcomm.ge)

/-- **Fusão (Teorema 4.17 do artigo)**: se `ℓ` é adjunta à esquerda, `ℓ ∘ f = g ∘ ℓ` e `f` tem
menor pré-ponto fixo `m`, então `g` também tem, e ele é `ℓ m`. Ou seja, `ℓ(μf) = μg`. -/
theorem fusao {f : α →o α} {ℓ : α →o β} {r : β →o α} {g : β →o β}
    (gc : GaloisConnection ℓ r) (hcomm : ℓ.comp f = g.comp ℓ) {m : α}
    (hm : EhMenorPrePonto f m) : EhMenorPrePonto g (ℓ m) := by
  have hcaixa : caixa f ⨾ caixa ℓ = caixa ℓ ⨾ caixa g := by
    rw [caixa_seq_caixa, caixa_seq_caixa, hcomm]
  rw [ehMenorPrePonto_iff_laco] at hm ⊢
  rw [← fusao_grafica gc hcaixa, hm, ponto_seq_caixa]

end PontoFixo

/-! ## Versão do quadro e versão com o `lfp` da Mathlib (que não tem a fusão) -/

namespace PontoFixo

/-- **Teorema da fusão com a notação do quadro de 18/11.** (A) `f` é adjunta à esquerda
(com adjunta à direita `f̄`); (B) `f ∘ g = h ∘ f`. Então `f(μg) = μh`. -/
theorem fusao_quadro {α β : Type*} [Preorder α] [PartialOrder β] {f : α →o β} {fbar : β →o α}
    {g : α →o α} {h : β →o β} (hA : GaloisConnection f fbar) (hB : f.comp g = h.comp f)
    {μg : α} {μh : β} (hg : EhMenorPrePonto g μg) (hh : EhMenorPrePonto h μh) :
    f μg = μh :=
  (fusao hA hB hg).unico hh

/-- Fusão para o menor ponto fixo `lfp` da Mathlib, em reticulados completos:
se `ℓ ⊣ r` e `ℓ ∘ f = g ∘ ℓ`, então `ℓ (lfp f) = lfp g`. -/
theorem fusao_lfp {α β : Type*} [CompleteLattice α] [CompleteLattice β] {f : α →o α}
    {ℓ : α →o β} {r : β →o α} {g : β →o β} (gc : GaloisConnection ℓ r)
    (hcomm : ℓ.comp f = g.comp ℓ) : ℓ (OrderHom.lfp f) = OrderHom.lfp g :=
  (fusao gc hcomm (ehMenorPrePonto_lfp f)).unico (ehMenorPrePonto_lfp g)

end PontoFixo
