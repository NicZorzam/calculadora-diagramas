-- Importa só a parte da Mathlib sobre ordens (carrega bem mais rápido que `import Mathlib`).
import Mathlib.Order.FixedPoints
import Mathlib.Order.GaloisConnection.Basic

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Parte II — Diagramas de pontos fixos: relações de viabilidade

Referência: G. de M. Freire, H. M. Gualandi, H. Nobrega, J. Paixão,
*An Equational and Graphical Fixed-Point Calculus (Functional Pearl)*, ICFP 2026
(daqui em diante, "o artigo"); e a aula de 18/11.

Nos diagramas de pontos fixos, os fios carregam elementos de **ordens** (pré-ordens), e
não números. A semântica continua relacional, como na Parte I — o fio interno vira `∃` e o
paralelo vira `∧` —, mas agora um fio sozinho significa `≤` (e não `=`), as caixas são
funções monótonas e um **laço** (fio que volta) representa pontos pré-fixos.

Escolha de formalização: em vez de uma sintaxe de termos, cada peça do desenho é definida
**diretamente como relação** (`Relacao α β := α → β → Prop`). Cada regra do desenho vira um
lema provado uma vez, e as provas do artigo viram cadeias de igualdades de relações.

Os "movimentos de graça" do desenho usam monotonicidade e transitividade escondidas.
Aqui elas aparecem explicitamente na noção de relação **viável** (Definição 3.1 do artigo):
fechada para baixo na entrada e para cima na saída.

Conteúdo deste arquivo (etapa F1):
* `seq` (`⨾`), `par` (`⊗`) e os geradores da Figura 1 do artigo:
  `fio`, `copia`, `descarte`, `cocopia`, `codescarte`, `caixa f`, `caixaVirada f`,
  `ponto a` e o `laco`;
* `Viavel` e a prova de que todos os geradores são viáveis e que série e paralelo
  preservam viabilidade;
* regras estruturais (bloco A da Figura 3): associatividade da série, o fio como
  identidade, a lei 1D×2D e o Lema 3.3 (`caixa f ⨾ caixa g = caixa (g ∘ f)`);
* a leitura do diagrama do laço (equação (5) do artigo).
-/

namespace PontoFixo

/-- Uma relação de `α` (fios de entrada, à esquerda) para `β` (fios de saída, à direita). -/
abbrev Relacao (α β : Type*) := α → β → Prop

variable {α β γ δ ε ζ : Type*}

/-- Duas relações são iguais quando relacionam exatamente os mesmos pares. -/
theorem Relacao.ext {R S : Relacao α β} (h : ∀ x y, R x y ↔ S x y) : R = S :=
  funext fun x => funext fun y => propext (h x y)

/-! ## Composições -/

/-- Composição em série: o fio interno vira uma variável existencial. -/
def seq (R : Relacao α β) (S : Relacao β γ) : Relacao α γ :=
  fun x z => ∃ y, R x y ∧ S y z

/-- Composição em paralelo: `R` nos fios de cima **e** `S` nos de baixo. -/
def par (R : Relacao α β) (S : Relacao γ δ) : Relacao (α × γ) (β × δ) :=
  fun x y => R x.1 y.1 ∧ S x.2 y.2

@[inherit_doc] scoped infixl:60 " ⨾ " => seq
@[inherit_doc] scoped infixl:70 " ⊗ " => par

/-! ## Geradores (Figura 1 do artigo) -/

section Geradores

variable [Preorder α] [Preorder β]

/-- O fio: nas ordens, um fio sozinho significa `x ≤ y` (é a identidade da série). -/
def fio : Relacao α α := fun x y => x ≤ y

/-- Cópia (bolinha preta, 1 → 2): `{x, (y₁, y₂) | x ≤ y₁ ∧ x ≤ y₂}`. -/
def copia : Relacao α (α × α) := fun x y => x ≤ y.1 ∧ x ≤ y.2

/-- Descarte (1 → 0): aceita qualquer entrada. -/
def descarte : Relacao α Unit := fun _ _ => True

/-- Cópia virada (2 → 1): `{(x₁, x₂), y | x₁ ≤ y ∧ x₂ ≤ y}`. -/
def cocopia : Relacao (α × α) α := fun x y => x.1 ≤ y ∧ x.2 ≤ y

/-- Descarte virado (0 → 1): aceita qualquer saída. -/
def codescarte : Relacao Unit α := fun _ _ => True

/-- Caixa de uma função monótona `f`: `{x, y | f x ≤ y}`. -/
def caixa (f : α →o β) : Relacao α β := fun x y => f x ≤ y

/-- Caixa virada de `f`: `{x, y | x ≤ f y}` (vai de `β` para `α`). -/
def caixaVirada (f : α →o β) : Relacao β α := fun x y => x ≤ f y

/-- O elemento `a` como diagrama sem entrada: `{•, y | a ≤ y}`. -/
def ponto (a : α) : Relacao Unit α := fun _ y => a ≤ y

end Geradores

/-- O **laço**: a primeira saída do corpo `R` volta para a entrada. O fio que volta também
significa `≤`, e o valor que circula no laço vira uma variável existencial. -/
def laco [Preorder α] (R : Relacao α (α × δ)) : Relacao Unit δ :=
  fun _ y => ∃ a b, R a (b, y) ∧ b ≤ a

/-! ## Relações viáveis (Definição 3.1 do artigo) -/

/-- Uma relação é **viável** quando é fechada para baixo na entrada e para cima na saída.
É aqui que ficam a monotonicidade e a transitividade que o desenho esconde. -/
structure Viavel [Preorder α] [Preorder β] (R : Relacao α β) : Prop where
  /-- Diminuir a entrada mantém a relação. -/
  entrada : ∀ {x x' : α} {y : β}, x' ≤ x → R x y → R x' y
  /-- Aumentar a saída mantém a relação. -/
  saida : ∀ {x : α} {y y' : β}, R x y → y ≤ y' → R x y'

section Viabilidade

variable [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]

theorem viavel_fio : Viavel (fio : Relacao α α) where
  entrada hx h := by simp only [fio] at h ⊢; exact hx.trans h
  saida h hy := by simp only [fio] at h ⊢; exact h.trans hy

theorem viavel_copia : Viavel (copia : Relacao α (α × α)) where
  entrada hx h := by simp only [copia] at h ⊢; exact ⟨hx.trans h.1, hx.trans h.2⟩
  saida h hy := by
    simp only [copia] at h ⊢
    exact ⟨h.1.trans (Prod.le_def.1 hy).1, h.2.trans (Prod.le_def.1 hy).2⟩

theorem viavel_descarte : Viavel (descarte : Relacao α Unit) where
  entrada _ _ := trivial
  saida _ _ := trivial

theorem viavel_cocopia : Viavel (cocopia : Relacao (α × α) α) where
  entrada hx h := by
    simp only [cocopia] at h ⊢
    exact ⟨(Prod.le_def.1 hx).1.trans h.1, (Prod.le_def.1 hx).2.trans h.2⟩
  saida h hy := by simp only [cocopia] at h ⊢; exact ⟨h.1.trans hy, h.2.trans hy⟩

theorem viavel_codescarte : Viavel (codescarte : Relacao Unit α) where
  entrada _ _ := trivial
  saida _ _ := trivial

theorem viavel_caixa (f : α →o β) : Viavel (caixa f) where
  entrada hx h := by simp only [caixa] at h ⊢; exact (f.monotone hx).trans h
  saida h hy := by simp only [caixa] at h ⊢; exact h.trans hy

theorem viavel_caixaVirada (f : α →o β) : Viavel (caixaVirada f) where
  entrada hx h := by simp only [caixaVirada] at h ⊢; exact hx.trans h
  saida h hy := by simp only [caixaVirada] at h ⊢; exact h.trans (f.monotone hy)

theorem viavel_ponto (a : α) : Viavel (ponto a) where
  entrada _ h := h
  saida h hy := by simp only [ponto] at h ⊢; exact h.trans hy

/-- A série de relações viáveis é viável. -/
theorem Viavel.seq {R : Relacao α β} {S : Relacao β γ} (hR : Viavel R) (hS : Viavel S) :
    Viavel (R ⨾ S) where
  entrada hx h := by
    simp only [PontoFixo.seq] at h ⊢
    obtain ⟨y, h1, h2⟩ := h
    exact ⟨y, hR.entrada hx h1, h2⟩
  saida h hz := by
    simp only [PontoFixo.seq] at h ⊢
    obtain ⟨y, h1, h2⟩ := h
    exact ⟨y, h1, hS.saida h2 hz⟩

/-- O paralelo de relações viáveis é viável. -/
theorem Viavel.par {R : Relacao α β} {S : Relacao γ δ} (hR : Viavel R) (hS : Viavel S) :
    Viavel (R ⊗ S) where
  entrada hx h := by
    simp only [PontoFixo.par] at h ⊢
    exact ⟨hR.entrada (Prod.le_def.1 hx).1 h.1, hS.entrada (Prod.le_def.1 hx).2 h.2⟩
  saida h hy := by
    simp only [PontoFixo.par] at h ⊢
    exact ⟨hR.saida h.1 (Prod.le_def.1 hy).1, hS.saida h.2 (Prod.le_def.1 hy).2⟩

/-- O laço de uma relação viável é viável. -/
theorem Viavel.laco {R : Relacao α (α × δ)} (hR : Viavel R) : Viavel (laco R) where
  entrada _ h := h
  saida h hy := by
    simp only [PontoFixo.laco] at h ⊢
    obtain ⟨a, b, h1, h2⟩ := h
    exact ⟨a, b, hR.saida h1 (Prod.mk_le_mk.2 ⟨le_rfl, hy⟩), h2⟩

end Viabilidade

/-! ## Regras estruturais (bloco A da Figura 3 do artigo) -/

section Estrutura

/-- A série é associativa (o desenho não distingue os parênteses). -/
theorem seq_assoc (R : Relacao α β) (S : Relacao β γ) (T : Relacao γ δ) :
    (R ⨾ S) ⨾ T = R ⨾ (S ⨾ T) := by
  apply Relacao.ext
  intro x w
  simp only [PontoFixo.seq]
  constructor
  · rintro ⟨z, ⟨y, hR, hS⟩, hT⟩
    exact ⟨y, hR, z, hS, hT⟩
  · rintro ⟨y, hR, z, hS, hT⟩
    exact ⟨z, ⟨y, hR, hS⟩, hT⟩

/-- **Lei 1D×2D** (aula de 21/10, agora nas ordens): `(R ⊗ S) ⨾ (R' ⊗ S') = (R ⨾ R') ⊗ (S ⨾ S')`.
Como o professor observou no quadro, é só reorganizar `∃` e `∧`. -/
theorem par_seq_par (R : Relacao α β) (S : Relacao γ δ) (R' : Relacao β ε)
    (S' : Relacao δ ζ) : (R ⊗ S) ⨾ (R' ⊗ S') = (R ⨾ R') ⊗ (S ⨾ S') := by
  apply Relacao.ext
  rintro ⟨x₁, x₂⟩ ⟨z₁, z₂⟩
  simp only [PontoFixo.seq, PontoFixo.par, Prod.exists]
  constructor
  · rintro ⟨y₁, y₂, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨y₁, h1, h3⟩, ⟨y₂, h2, h4⟩⟩
  · rintro ⟨⟨y₁, h1, h3⟩, ⟨y₂, h2, h4⟩⟩
    exact ⟨y₁, y₂, ⟨h1, h2⟩, h3, h4⟩

variable [Preorder α] [Preorder β] [Preorder γ]

/-- O fio é a identidade à esquerda da série (para relações viáveis). -/
theorem fio_seq {R : Relacao α β} (hR : Viavel R) : fio ⨾ R = R := by
  apply Relacao.ext
  intro x y
  simp only [PontoFixo.seq, fio]
  constructor
  · rintro ⟨x', hx, h⟩
    exact hR.entrada hx h
  · intro h
    exact ⟨x, le_rfl, h⟩

/-- O fio é a identidade à direita da série (para relações viáveis). -/
theorem seq_fio {R : Relacao α β} (hR : Viavel R) : R ⨾ fio = R := by
  apply Relacao.ext
  intro x y
  simp only [PontoFixo.seq, fio]
  constructor
  · rintro ⟨y', h, hy⟩
    exact hR.saida h hy
  · intro h
    exact ⟨y, h, le_rfl⟩

/-- Dois fios em paralelo são o fio do produto. -/
theorem fio_par_fio : (fio : Relacao α α) ⊗ (fio : Relacao β β) = fio := by
  apply Relacao.ext
  intro x y
  simp only [PontoFixo.par, fio, Prod.le_def]

/-- **Lema 3.3 do artigo**: caixas seguidas se juntam numa caixa da composta, sem
variável existencial no meio. -/
theorem caixa_seq_caixa (f : α →o β) (g : β →o γ) :
    caixa f ⨾ caixa g = caixa (g.comp f) := by
  apply Relacao.ext
  intro x z
  simp only [PontoFixo.seq, caixa, OrderHom.comp_coe, Function.comp_apply]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact (g.monotone h1).trans h2
  · intro h
    exact ⟨f x, le_rfl, h⟩

end Estrutura

/-! ## O diagrama do laço (Seção 3.2 do artigo) -/

/-- **Equação (5) do artigo**: o laço em volta de `f` seguido da cópia aceita exatamente
os `y` que estão acima de algum ponto pré-fixo de `f`: `{•, y | ∃ a, f a ≤ a ≤ y}`.
A prova usa a monotonicidade de `f`, que o desenho deixa implícita. -/
theorem laco_caixa_copia [Preorder α] (f : α →o α) (y : α) :
    laco (caixa f ⨾ copia) () y ↔ ∃ a, f a ≤ a ∧ a ≤ y := by
  simp only [laco, PontoFixo.seq, caixa, copia]
  constructor
  · rintro ⟨a, b, ⟨c, hfc, hcb, hcy⟩, hba⟩
    -- `c` é ponto pré-fixo: `f c ≤ f a ≤ c`, pois `c ≤ b ≤ a`.
    exact ⟨c, (f.monotone (hcb.trans hba)).trans hfc, hcy⟩
  · rintro ⟨a, hfa, hay⟩
    exact ⟨a, a, ⟨f a, le_rfl, hfa, hfa.trans hay⟩, le_rfl⟩

end PontoFixo
