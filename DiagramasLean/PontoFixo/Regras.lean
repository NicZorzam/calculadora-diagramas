import DiagramasLean.PontoFixo.Relacoes

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Parte II — Regras para manipular os diagramas (Figura 3 do artigo)

Cada regra do desenho vira um lema sobre relações, provado uma vez. As que usam
monotonicidade ou transitividade "escondidas" pedem a hipótese `Viavel`.

* Inclusão de diagramas: `R ≤ S` (todo par relacionado por `R` também é por `S`); é a ordem
  da Mathlib nas funções `α → β → Prop`. As regras B11–B12 (compor preserva `≤`) estão em
  `seq_mono`, `par_mono` e `laco_mono`.
* **C1** (`caixa_copia`): uma função monótona passa pela cópia.
* **C5–C6** (`caixaVirada_seq_caixa_le`, `fio_le_caixa_seq_caixaVirada`): `f` seguida da sua
  versão virada, comparada com o fio.
* **D7** (`laco_rolar`): empurrar uma relação em volta do laço.
* Saída do laço (`laco_seq`): o que vem depois do laço pode ser posto dentro dele.
* **Adjunções** (Definição 4.10 e Teorema 4.11 do artigo; quadro de 18/11):
  `caixa_eq_caixaVirada` (G2: `ℓ x ≤ y ↔ x ≤ r y` vira igualdade de diagramas),
  `fio_le_caixa_seq_caixa` (G5) e `caixa_seq_caixa_le_fio` (G6).
-/

namespace PontoFixo

variable {α β γ δ ε : Type*}

/-! ## Compor preserva a inclusão (B11–B12) -/

/-- B11: a série preserva `≤` nos dois lados. -/
theorem seq_mono {R R' : Relacao α β} {S S' : Relacao β γ} (hR : R ≤ R') (hS : S ≤ S') :
    R ⨾ S ≤ R' ⨾ S' := by
  intro x z h
  simp only [PontoFixo.seq] at h ⊢
  obtain ⟨y, h1, h2⟩ := h
  exact ⟨y, hR x y h1, hS y z h2⟩

/-- B12: o paralelo preserva `≤` nos dois lados. -/
theorem par_mono {R R' : Relacao α β} {S S' : Relacao γ δ} (hR : R ≤ R') (hS : S ≤ S') :
    R ⊗ S ≤ R' ⊗ S' := by
  intro x y h
  simp only [PontoFixo.par] at h ⊢
  exact ⟨hR _ _ h.1, hS _ _ h.2⟩

/-- O laço preserva `≤`. -/
theorem laco_mono [Preorder α] {R R' : Relacao α (α × δ)} (hR : R ≤ R') :
    laco R ≤ laco R' := by
  intro u y h
  simp only [PontoFixo.laco] at h ⊢
  obtain ⟨a, b, h1, h2⟩ := h
  exact ⟨a, b, hR _ _ h1, h2⟩

variable [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]

/-- Um paralelo pode ser desenhado em dois tempos: primeiro `R` em cima, depois `S` embaixo. -/
theorem par_eq_seq {R : Relacao α β} {S : Relacao γ δ} (hR : Viavel R) (hS : Viavel S) :
    R ⊗ S = (R ⊗ (fio : Relacao γ γ)) ⨾ ((fio : Relacao β β) ⊗ S) := by
  rw [par_seq_par, seq_fio hR, fio_seq hS]

/-- Um paralelo também pode ser desenhado começando por baixo: primeiro `S`, depois `R`. -/
theorem par_eq_seq' {R : Relacao α β} {S : Relacao γ δ} (hR : Viavel R) (hS : Viavel S) :
    R ⊗ S = ((fio : Relacao α α) ⊗ S) ⨾ (R ⊗ (fio : Relacao δ δ)) := by
  rw [par_seq_par, fio_seq hR, seq_fio hS]

/-! ## Regras C: funções monótonas -/

/-- **C1** (Lema 3.4 do artigo): uma função monótona passa pela cópia,
`f ⨾ cópia = cópia ⨾ (f ⊗ f)`. -/
theorem caixa_copia (f : α →o β) : caixa f ⨾ copia = copia ⨾ (caixa f ⊗ caixa f) := by
  apply Relacao.ext
  rintro x ⟨y₁, y₂⟩
  simp only [PontoFixo.seq, PontoFixo.par, caixa, copia, Prod.exists]
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    exact ⟨x, x, ⟨le_rfl, le_rfl⟩, hc.trans h1, hc.trans h2⟩
  · rintro ⟨a₁, a₂, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨f x, le_rfl, (f.monotone h1).trans h3, (f.monotone h2).trans h4⟩

/-- **C5**: a versão virada de `f` seguida de `f` está contida no fio. -/
theorem caixaVirada_seq_caixa_le (f : α →o β) : caixaVirada f ⨾ caixa f ≤ fio := by
  intro x y h
  simp only [PontoFixo.seq, caixaVirada, caixa, fio] at h ⊢
  obtain ⟨c, h1, h2⟩ := h
  exact h1.trans h2

/-- **C6**: o fio está contido em `f` seguida da sua versão virada. -/
theorem fio_le_caixa_seq_caixaVirada (f : α →o β) : fio ≤ caixa f ⨾ caixaVirada f := by
  intro x y h
  simp only [PontoFixo.seq, caixaVirada, caixa, fio] at h ⊢
  exact ⟨f x, le_rfl, f.monotone h⟩

/-! ## Regras D: o laço -/

/-- **D7**: uma relação no começo do laço pode ser empurrada para o fim dele, dando a volta.
O valor que circula passa de `α` para `β`. Aqui aparecem a monotonicidade (viabilidade)
que o desenho esconde. -/
theorem laco_rolar {P : Relacao α β} {Q : Relacao β (α × δ)} (hP : Viavel P)
    (hQ : Viavel Q) : laco (P ⨾ Q) = laco (Q ⨾ (P ⊗ (fio : Relacao δ δ))) := by
  apply Relacao.ext
  intro u y
  simp only [PontoFixo.laco, PontoFixo.seq, PontoFixo.par, fio, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨c, hP1, hQ1⟩, hba⟩
    exact ⟨c, c, ⟨b, y, hQ1, hP.entrada hba hP1, le_rfl⟩, le_rfl⟩
  · rintro ⟨c, c', ⟨b, y', hQ1, hP1, hy⟩, hc⟩
    exact ⟨b, b, ⟨c', hP1, hQ.entrada hc (hQ.saida hQ1 (Prod.mk_le_mk.2 ⟨le_rfl, hy⟩))⟩,
      le_rfl⟩

omit [Preorder δ] in
/-- Saída do laço: o que vem depois do laço pode ser colocado dentro dele, no fio de saída. -/
theorem laco_seq (R : Relacao α (α × δ)) (S : Relacao δ ε) :
    laco R ⨾ S = laco (R ⨾ ((fio : Relacao α α) ⊗ S)) := by
  apply Relacao.ext
  intro u z
  simp only [PontoFixo.laco, PontoFixo.seq, PontoFixo.par, fio, Prod.exists]
  constructor
  · rintro ⟨y, ⟨a, b, hR, hba⟩, hS⟩
    exact ⟨a, b, ⟨b, y, hR, le_rfl, hS⟩, hba⟩
  · rintro ⟨a, b, ⟨b', y, hR, hb, hS⟩, hba⟩
    exact ⟨y, ⟨a, b', hR, hb.trans hba⟩, hS⟩

/-! ## Adjunções (conexões de Galois) -/

/-- **G2** (Definição 4.10 do artigo; quadro de 18/11): se `ℓ ⊣ r`, isto é,
`ℓ x ≤ y ↔ x ≤ r y`, então a caixa de `ℓ` é a caixa virada de `r`. -/
theorem caixa_eq_caixaVirada {l : α →o β} {r : β →o α} (gc : GaloisConnection l r) :
    caixa l = caixaVirada r := by
  apply Relacao.ext
  intro x y
  simp only [caixa, caixaVirada]
  exact gc x y

/-- **G5** (quadro: `ℓ(r(y)) ≤ y`): o fio está contido em `r` seguida de `ℓ`. -/
theorem fio_le_caixa_seq_caixa {l : α →o β} {r : β →o α} (gc : GaloisConnection l r) :
    fio ≤ caixa r ⨾ caixa l := by
  rw [caixa_seq_caixa]
  intro x y h
  simp only [caixa, fio, OrderHom.comp_coe, Function.comp_apply] at h ⊢
  exact (gc.l_u_le x).trans h

/-- **G6** (quadro: `x ≤ r(ℓ(x))`): `ℓ` seguida de `r` está contida no fio. -/
theorem caixa_seq_caixa_le_fio {l : α →o β} {r : β →o α} (gc : GaloisConnection l r) :
    caixa l ⨾ caixa r ≤ fio := by
  rw [caixa_seq_caixa]
  intro x y h
  simp only [caixa, fio, OrderHom.comp_coe, Function.comp_apply] at h ⊢
  exact (gc.le_u_l x).trans h

end PontoFixo
