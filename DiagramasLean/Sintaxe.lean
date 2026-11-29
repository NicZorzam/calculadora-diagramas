import Mathlib

-- O cabeçalho de copyright no formato da Mathlib não se aplica a este projeto.
set_option linter.style.header false

/-!
# Sintaxe dos diagramas (álgebra linear gráfica)

Um diagrama entra como **termo** de uma sintaxe, não como imagem.
`Diag m n` é o tipo dos diagramas com `m` fios de entrada (à esquerda) e `n` de saída
(à direita): "a dimensão está nos fios". O próprio tipo garante que os fios encaixam.

Geradores (aula de 21/10):
* `soma`     (2 → 1, bolinha branca)      `{((x, y), x + y)}`
* `zero`     (0 → 1, bolinha branca)      `{(*, 0)}`
* `copia`    (1 → 2, bolinha preta)       `{(x, (x, x))}`
* `descarte` (1 → 0, bolinha preta)       `{(x, *)}`
* `id`       (1 → 1)                      `{(x, x)}`
* `twist`    (2 → 2, troca de fios)       `{((x, y), (y, x))}`
* `escalar a` (1 → 1)                     `{(x, a·x)}`

Composições:
* `A ⨾ B` — em série: primeiro `A`, depois `B` (na aula, `A;B`; como matriz, `B·A`).
* `A ⊕ₚ B` — em paralelo: `A` nos fios de cima, `B` nos de baixo (na aula, `A ⊕ B`).

Sobre a notação: `;` é um símbolo reservado do Lean, `⊕` já é a soma de tipos (`α ⊕ β`)
e `⊞` é o biproduto da Mathlib; por isso usamos `⨾` (série) e `⊕ₚ` (paralelo), que não
são usados pela Mathlib.

Escolha de indexação: os fios são contados por números naturais (e não indexados por tipos
finitos `α ⊕ γ`). Assim, por exemplo, `(copia ⊕ₚ id) ⨾ (id ⊕ₚ soma)` tipa diretamente,
pois `2 + 1` e `1 + 2` são ambos `3` por computação; com tipos, `(Unit ⊕ Unit) ⊕ Unit` e
`Unit ⊕ (Unit ⊕ Unit)` são tipos diferentes e seria preciso um gerador extra de
associatividade (ver `Rascunho/TesteIndices.lean`).
-/

namespace Diagramas

/-- Sintaxe dos diagramas: `Diag m n` tem `m` fios de entrada e `n` fios de saída. -/
inductive Diag : ℕ → ℕ → Type where
  /-- Soma (bolinha branca, 2 → 1). -/
  | soma : Diag 2 1
  /-- Zero (bolinha branca sem entrada, 0 → 1). -/
  | zero : Diag 0 1
  /-- Cópia (bolinha preta, 1 → 2). -/
  | copia : Diag 1 2
  /-- Descarte (bolinha preta sem saída, 1 → 0). -/
  | descarte : Diag 1 0
  /-- Identidade (um fio, 1 → 1). -/
  | id : Diag 1 1
  /-- Twist: troca os dois fios (2 → 2). -/
  | twist : Diag 2 2
  /-- Escalar racional `a` (triângulo, 1 → 1): multiplica o fio por `a`. -/
  | escalar : ℚ → Diag 1 1
  /-- Composição em série `A ⨾ B`: a saída de `A` entra em `B`. -/
  | seq {m n k : ℕ} : Diag m n → Diag n k → Diag m k
  /-- Composição em paralelo `A ⊕ₚ B`: `A` em cima, `B` embaixo. -/
  | par {m n p q : ℕ} : Diag m n → Diag p q → Diag (m + p) (n + q)

/- O Lean não deve usar o tipo esperado para adivinhar os índices de `seq`/`par`:
sem isso, ao esperar `Diag (2 + 1) _` ele resolveria `?m + ?p = 2 + 1` como `m = 2, p = 1`,
mesmo quando os componentes têm 1 e 1 + 1 fios. Com o atributo, o tipo é calculado
a partir dos componentes e só depois comparado (por computação) com o esperado. -/
attribute [elab_without_expected_type] Diag.seq Diag.par

@[inherit_doc] scoped infixl:60 " ⨾ " => Diag.seq
@[inherit_doc] scoped infixl:70 " ⊕ₚ " => Diag.par

open Diag (soma zero copia descarte twist escalar)

/-! ## Exemplos -/

/-- O diagrama vazio (0 → 0) como na aula: zero seguido de descarte. -/
def vazio : Diag 0 0 := zero ⨾ descarte

/-- A ordem importa (aula): `id ⊕ₚ soma` representa `[[1,0,0],[0,1,1]]` (x, y + z). -/
def idSoma : Diag 3 2 := Diag.id ⊕ₚ soma

/-- A ordem importa (aula): `soma ⊕ₚ id` representa `[[1,1,0],[0,0,1]]` (x + y, z). -/
def somaId : Diag 3 2 := soma ⊕ₚ Diag.id

/-- Lado esquerdo de "desenrolar os fios": somar e depois copiar. -/
def somaCopia : Diag 2 2 := soma ⨾ copia

/-- Lado direito de "desenrolar os fios": copiar cada entrada, trocar os fios do meio
e somar duas vezes. -/
def desenrolado : Diag 2 2 :=
  (copia ⊕ₚ copia) ⨾ (Diag.id ⊕ₚ twist ⊕ₚ Diag.id) ⨾ (soma ⊕ₚ soma)

/-- Exemplo da aula (inversas): a matriz triangular `[[4,0],[2,3]]`.
Copia-se `x₁`; o ramo de cima é multiplicado por 4; o ramo de baixo por 2 e é somado
a `3·x₂`. Saídas: `y₁ = 4x₁` e `y₂ = 2x₁ + 3x₂`. -/
def exemploTriangular : Diag 2 2 :=
  (copia ⊕ₚ Diag.id) ⨾ (escalar 4 ⊕ₚ escalar 2 ⊕ₚ escalar 3) ⨾ (Diag.id ⊕ₚ soma)

/-- Exemplo da aula (lendo uma matriz no diagrama): `[[2,5],[4,3]]`, na forma
"copiar cada entrada, um escalar por entrada da matriz, somar nas saídas".
Saídas: `2x + 5y` e `4x + 3y`. -/
def exemploMatriz2x2 : Diag 2 2 :=
  (copia ⊕ₚ copia) ⨾ (escalar 2 ⊕ₚ escalar 4 ⊕ₚ escalar 5 ⊕ₚ escalar 3) ⨾
    (Diag.id ⊕ₚ twist ⊕ₚ Diag.id) ⨾ (soma ⊕ₚ soma)

end Diagramas
