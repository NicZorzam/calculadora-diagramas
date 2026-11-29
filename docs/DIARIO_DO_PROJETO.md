# Calculadora de diagramas — diário do projeto

**Dupla:** Nicolly Zorzam Moura (DRE 121037550) e Miguel Angelo Santos Bicudo (DRE 126069243)
**Disciplina:** Álgebra para Programação, UFRJ, Prof. João Antônio Récio da Paixão
**Entrega:** 07/12/2026
**Código:** `D:\UFRJ\Álgebra para Computação\DiagramasLean`
**Repositório git:** `D:\GitHub\calculadora-diagramas` (GitHub). Até a entrega, a pasta de trabalho continua sendo a antiga; os arquivos alterados são copiados para o repositório antes de cada commit.
**Plano (PDF):** `Plano_Projeto_DiagramasLean_v3.pdf` (pasta Projeto; no repositório, `docs/Plano_Projeto_DiagramasLean.pdf`). O `.tex` está em `DiagramasLean\docs`.

Última atualização: 29/11/2026 (Parte II completa; Parte I até a etapa 9; projeto no git).

---

## 1. Situação atual

| Parte | Etapa | Arquivo | Situação |
|---|---|---|---|
| I | 1. Inspeção do projeto | — | concluída |
| I | 2. Sintaxe (`Diag m n`) + exemplos | `DiagramasLean/Sintaxe.lean` | concluída, compila |
| I | 3. Semântica matricial (`toMatrix`) | `DiagramasLean/Matriz.lean` | concluída, compila |
| I | 4. Semântica relacional (`toRel`) + concordância | `DiagramasLean/Relacao.lean` | concluída, compila |
| I | 5. Axiomas da aula + lei 1D×2D geral + congruência | `DiagramasLean/Axiomas.lean` | concluída, compila |
| II | F1. Relações entre posets, geradores, viabilidade, regras estruturais | `DiagramasLean/PontoFixo/Relacoes.lean` | concluída, compila |
| II | F2. Regras B11–B12, C1, C5–C6, D7, saída do laço, G2, G5–G6 | `DiagramasLean/PontoFixo/Regras.lean` | concluída, compila |
| II | F3–F4. Menor pré-ponto fixo (Teoremas 2.15 e 4.3) e **rolling rule** (Teoremas 4.5, 2.20, 2.19) | `DiagramasLean/PontoFixo/Rolling.lean` | concluída, compila |
| II | F5. **Fusão** (Lemas 4.14–4.15, Teoremas 4.16–4.17, versão do quadro, versão `lfp`) | `DiagramasLean/PontoFixo/Fusao.lean` | concluída, compila |
| I | 6. Naturais: tudo pela semântica + **distributividade pelos axiomas** (indução, passo a passo) | `DiagramasLean/Naturais.lean`, `DiagramasLean/NaturaisAxiomas.lean` | concluída, compila |
| I | 7. Dualidade: virar e trocar a cor = transposta; axiomas da cópia de graça; (AB)ᵀ = BᵀAᵀ | `DiagramasLean/Dualidade.lean` | concluída, compila |
| I | 8. Inversas: definição point free, composição, lema da elementar, exemplo do quadro, teorema por blocos | `DiagramasLean/Inversas.lean` | concluída, compila |
| I | 9. Forma normal 2×2 (matriz → diagrama) com ida e volta nos dois sentidos | `DiagramasLean/FormaNormal.lean` | concluída, compila |
| I | 10. Extras (forma normal m×n, geradores espelhados, TikZ, LU) | — | opcional |

Todas as etapas concluídas compilam **sem erros e sem `sorry`**.

**Para a apresentação:** a distributividade dos naturais (Parte I), a rolling rule e, se der tempo, a fusão (Parte II).

---

## 2. O que já está provado

**`Sintaxe.lean`**
- `Diag : ℕ → ℕ → Type`, com os geradores `soma`, `zero`, `copia`, `descarte`, `id`, `twist`, `escalar a` e as composições `seq` e `par`.
- Notação: `A ⨾ B` para a série (o `;` da aula) e `A ⊕ₚ B` para o paralelo (o `⊕` da aula).
- Exemplos: `vazio`, `idSoma`, `somaId`, `somaCopia`, `desenrolado`, `exemploTriangular` ([[4,0],[2,3]]) e `exemploMatriz2x2` ([[2,5],[4,3]]).

**`Matriz.lean`**
- `toMatrix : Diag m n → Matrix (Fin n) (Fin m) ℚ`. A série vira o produto em ordem invertida (`A ⨾ B ↦ B·A`); o paralelo vira `fromBlocks` com `reindex finSumFinEquiv`.
- Regras de cálculo por gerador, `toMatrix_seq_mulVec` e `toMatrix_par_mulVec` (o paralelo age em blocos sobre o vetor).
- Teoremas: soma = [1 1], cópia = [1;1], `vazio` = matriz 0×0, os dois lados de "a ordem importa", os dois lados de "desenrolar os fios" (ambos [[1,1],[1,1]]), o exemplo triangular e o 2×2.

**`Relacao.lean`**
- `toRel`: a série é ∃ e o paralelo é ∧, como no quadro.
- `toRel_iff_mulVec`, o **teorema de concordância**: `toRel d x y ↔ y = toMatrix d *ᵥ x`.
- `toRel_funcional`: cada entrada tem exatamente uma saída.
- `MesmoComportamento` (igualdade de diagramas da aula) e `mesmoComportamento_iff_toMatrix`: mesmo comportamento ⟺ mesma matriz.

**`Axiomas.lean`**
- `MesmoComportamento` é congruência: `refl`, `symm`, `trans`, `seq`, `par` (trocar pedaços iguais).
- `lei_1D_2D` para quaisquer A, B, C, D, com a prova relacional do quadro (reorganizar ∃ e ∧).
- Axiomas: `soma_comutativa`, `soma_associativa`, `soma_unidade`, `copia_cocomutativa`, `copia_coassociativa`, `copia_counidade`, `desenrolar_fios`, `twist_twist`, `soma_descarte`, `zero_copia`, `zero_descarte`.
- Obs.: as notas falam em "10 axiomas"; a lista tem 11 itens. Conferir com o professor como ele conta, se for citar o número.

**`Naturais.lean`**
- `natural n` (0 := descarte;zero, n+1 := cópia;(n ⊕ id);soma).
- Todo diagrama 1→1 é escalar: `toRel_um`, `mesmoComportamento_um`, `toMatrix_seq_um`, `toMatrix_somaEscalares`, `um_copia`, `um_distributiva`.
- `toMatrix_natural` (n é a matriz [n]), `natural_copia`, `natural_distributiva`, `natural_soma`, `dois_mais_tres`, `natural_seq` (m;n = m·n).

**`NaturaisAxiomas.lean`** — **prova para a apresentação (Parte I)**
- Notação `d ≋ e` (mesmo comportamento) e instância `Trans` para usar `calc`.
- Regras estruturais (de graça no desenho), provadas uma vez pela semântica: `por_associatividade` (tática), `zero_par_zero_seq`, `zero_seq_id`, `id_par_id_soma`, `deslizar` (caixas escorregam pelo twist, Regra 3 dos slides).
- `misturar_somas`: somar 4 fios em outra ordem (consequência de associatividade e comutatividade; verificada pelas matrizes).
- `zero_par_zero_soma`: 0 + 0 = 0 a partir do axioma da unidade.
- `distributiva_axiomas`: n(x+y) = nx+ny por indução em n, `calc` com cada passo do desenho comentado (1D×2D, reordenar, deslizar, hipótese de indução, desenrolar os fios).

**`Dualidade.lean`**
- `virarTrocarCor` (soma ↔ cópia, zero ↔ descarte, série invertida, paralelo preservado).
- `toMatrix_virarTrocarCor`: é a transposta (indução: geradores + preserva série e paralelo).
- `MesmoComportamento.dual` e os 4 exemplos "de graça" (axiomas da cópia como duais dos da soma).
- `transposta_produto` ((AB)ᵀ = BᵀAᵀ lido no desenho; obs.: o caso da série do teorema acima usa a propriedade das matrizes, como dizem as notas).
- `virarTrocarCor_natural` (o dual de n é n) e o exemplo [[2,5],[4,3]] → [[2,4],[5,3]].

**`Inversas.lean`**
- `EhInversa B A` (point free: Ax = y ⟺ x = By) e `ehInversa_iff_toMatrix` (⟺ BA = I e AB = I).
- `EhInversa.seq` (ordem contrária), `EhInversa.par`, `EhInversa.symm`, `EhInversa.congr`; `ehInversa_id`, `ehInversa_escalar` (caso base).
- `elementar a` = [[1,0],[a,1]] como diagrama; `toRel_elementar`; `ehInversa_elementar` (lema da aula).
- `exemploTriangularInversa`, `exemploTriangular_fatorado` (fatoração do quadro) e `exemploTriangular_inversa`: a inversa de [[4,0],[2,3]] construída invertendo os pedaços na ordem contrária.
- `inversa_1x1` e `inversa_triangular_blocos` (teorema por blocos, nas matrizes).
- Em aberto: a recursão para triangulares n×n como diagramas (exigiria cópia/soma de n fios).

**`FormaNormal.lean`**
- `formaNormal M` para M 2×2: (cópia ⊕ cópia) ; ((a ⊕ c) ⊕ (b ⊕ d)) ; (id ⊕ twist ⊕ id) ; (soma ⊕ soma).
- `toRel_formaNormal`; `toMatrix_formaNormal` (matriz → diagrama → matriz = M); `formaNormal_toMatrix` (todo diagrama 2→2 é igual à forma normal da sua matriz).
- Exemplos: `exemploMatriz2x2_formaNormal` ([[2,5],[4,3]] da aula), `somaCopia_formaNormal`.
- Em aberto: forma normal m×n geral (cópia/soma de n fios com permutações; mesma dificuldade dos tamanhos variáveis da decisão 2).

**`PontoFixo/Relacoes.lean`** (Parte II)
- `Relacao α β := α → β → Prop`; série `⨾` (∃) e paralelo `⊗` (∧).
- Geradores da Figura 1 do artigo: `fio` (≤), `copia`, `descarte`, `cocopia`, `codescarte`, `caixa f`, `caixaVirada f`, `ponto a`, e o `laco`.
- `Viavel` (Definição 3.1 do artigo): todos os geradores são viáveis; série, paralelo e laço preservam viabilidade.
- Regras estruturais: `seq_assoc`, `fio_seq`, `seq_fio`, `fio_par_fio`, `par_seq_par` (lei 1D×2D) e `caixa_seq_caixa` (Lema 3.3).
- `laco_caixa_copia` (equação (5) do artigo): o laço em volta de `f` com cópia aceita os `y` acima de algum ponto pré-fixo.

**`PontoFixo/Regras.lean`** (Parte II)
- Inclusão de diagramas = `≤` da Mathlib em `α → β → Prop`; `seq_mono`, `par_mono`, `laco_mono` (B11–B12).
- `par_eq_seq`: um paralelo em dois tempos.
- `caixa_copia` (C1), `caixaVirada_seq_caixa_le` (C5), `fio_le_caixa_seq_caixaVirada` (C6).
- `laco_rolar` (D7, empurrar em volta do laço) e `laco_seq` (saída do laço).
- Adjunções: `caixa_eq_caixaVirada` (G2), `fio_le_caixa_seq_caixa` (G5), `caixa_seq_caixa_le_fio` (G6).

**`PontoFixo/Rolling.lean`** (Parte II)
- `EhMenorPrePonto f m` (regras de computação e de indução, quadro de 18/11) e `EhMenorPrePonto.unico`.
- `ehMenorPrePonto_iff` (Teorema 2.15, versão equacional) e `ehMenorPrePonto_iff_laco` (Teorema 4.3, versão em diagrama).
- `rolling_grafica` (Teorema 4.5): `calc` com os passos do Cálculo 4.4 do artigo (C1, separar as cópias de f, D7, saída do laço). **É a prova para a apresentação.**
- `rolling_rule` (Teorema 2.20) e `rolling_rule_igualdade` (Teorema 2.19): μ(f∘g) = f(μ(g∘f)).
- `rolling_mathlib`: o enunciado `OrderHom.map_lfp_comp` da Mathlib deduzido da nossa versão (conferência cruzada).

**`PontoFixo/Fusao.lean`** (Parte II)
- `fusao_le` (Lema 4.14 / Cálculo 4.12) e `fusao_ge` (Lema 4.15 / Cálculo 4.13): `calc` com os passos do artigo (saída do laço, C6/G6, C1, D7, hipótese, C5/G5).
- `fusao_grafica` (Teorema 4.16), por antissimetria; `fusao` (Teorema 4.17): ℓ(μf) = μg.
- `fusao_quadro`: enunciado com a notação do quadro de 18/11 ((A) f adjunta à esquerda, (B) f∘g = h∘f ⟹ f(μg) = μh).
- `fusao_lfp`: a fusão para o `lfp` da Mathlib, que não tem esse teorema.
- Como no artigo (Seção 1.4), a fusão **não** é puramente equacional: passa por inclusões e antissimetria.

**A Parte II está completa.**

---

## 3. Decisões e por quê

1. **O diagrama entra como termo de uma sintaxe** (resposta à pergunta do professor "entra o desenho ou entra outra coisa?"). O programa calcula a matriz e a relação e prova os teoremas.
2. **Fios contados por números naturais (`Diag m n`), não por tipos (`Diag α β`).**
   - Testamos as duas opções (`Rascunho/TesteIndices.lean`).
   - Com tipos, `(cópia ⊕ id) ; (id ⊕ soma)` nem tipa, porque `(Unit ⊕ Unit) ⊕ Unit ≠ Unit ⊕ (Unit ⊕ Unit)`; seria preciso um gerador extra de associatividade, que não existe na aula.
   - Com ℕ, `2+1` e `1+2` são ambos `3` por computação.
   - Custo: o paralelo precisa de `reindex finSumFinEquiv`, concentrado num lema só.
3. **Atributo `elab_without_expected_type` em `seq` e `par`.**
   - Sem ele, o Lean resolvia `?m + ?p = 2 + 1` como `m = 2, p = 1` antes de olhar os argumentos, e o exemplo da aula não tipava.
   - Com ele, o tipo é calculado a partir dos componentes e só depois comparado com o esperado.
4. **Notação `⨾` (série) e `⊕ₚ` (paralelo).** `;` é reservado no Lean, `⊕` é a soma de tipos e `⊞` é o biproduto da Mathlib (tentamos e deu conflito). `⨾` e `⊕ₚ` foram conferidos no código-fonte da Mathlib: ninguém usa.
5. **Escalares em ℚ** (não ℝ), para que as contas sejam computáveis (`#eval`, `decide`).
6. **Provas dos exemplos por `decide +kernel`**, e não `native_decide`, para não acrescentar axiomas.
7. **Imports mínimos na Parte II** (`Mathlib.Order.FixedPoints` e `Mathlib.Order.GaloisConnection.Basic`) em vez de `import Mathlib`, para compilar rápido.
8. **Parte II (pontos fixos) é uma segunda linguagem.**
   - Nos diagramas do artigo, os fios carregam posets, um fio sozinho significa `≤` (não `=`), as caixas são funções monótonas e o laço é o menor pré-ponto fixo μf.
   - Não cabe no `Diag` da Parte I.
   - Decisão: definir as peças **diretamente como relações** (sem nova sintaxe de termos, que exigiria associadores explícitos, o mesmo problema da decisão 2). Cada regra do desenho vira um lema, e cada prova do artigo vira uma cadeia de igualdades com os mesmos passos do desenho.
9. **Ordem de trabalho (aprovada):** Parte I até a etapa 4, depois a Parte II inteira, depois o resto da Parte I.

---

## 4. Problemas que encontramos e como resolvemos

| Problema | Causa | Solução |
|---|---|---|
| `lake` ou `git` "não reconhecido" no terminal do VS Code | terminal aberto antes da instalação, com PATH antigo | fechar e reabrir o VS Code inteiro |
| O build compilava uma versão antiga do arquivo | o arquivo estava aberto no VS Code e foi salvo por cima | fechar a aba **sem salvar** antes de compilar quando o arquivo foi editado por fora |
| Arquivo chegou incompleto no disco | envio a partir de uma cópia antiga | depois de cada envio, reler o arquivo no disco e comparar antes de compilar |
| `⊞` brigando com a Mathlib | `⊞` é o biproduto (CategoryTheory) | trocar para `⊕ₚ` |
| "Copyright too short!" | linter de cabeçalho da Mathlib | `set_option linter.style.header false` no topo de cada arquivo |
| "consider adding `module`" | aviso do novo sistema de módulos | ignorado de propósito (é só aviso) |
| "Unnecessary `generalizing` argument" | o `induction` do Lean já generaliza `x` e `y` sozinho | tirar o `generalizing` |
| `Matriz.lean` (410 s), `PontoFixo/Relacoes.lean` (426 s) e `NaturaisAxiomas.lean` (375 s) lentos na primeira compilação | não é o código: o profiler mostrou ~10 s no total. É o `import Mathlib` lendo vários GB do disco D: com o cache frio | na Parte II, importar só `Mathlib.Order.FixedPoints` e `Mathlib.Order.GaloisConnection.Basic`: caiu para 3,5 s. `NaturaisAxiomas` recompilado logo depois: 9,9 s (confirmado pelo profiler) |
| Docstring antes de `#check_failure` dá erro | docstring só pode vir antes de declaração | usar comentário comum `--` |

---

## 5. Como compilar

No terminal do VS Code, dentro de `DiagramasLean`:

```powershell
lake build *> build_log.txt
```

- Para um arquivo fora da biblioteca (ex.: o rascunho): `lake env lean DiagramasLean/Rascunho/TesteIndices.lean *> log_teste.txt`
- O log sai em UTF-16 (PowerShell). Os `#eval` aparecem como linhas `info:`.
- Ambiente: **Lean `v4.37.0-rc1`** e **Mathlib `v4.37.0-rc1`** (commit `31ce06e`). Não trocar sem combinar.

---

## 6. Nomes úteis da Mathlib (conferidos nesta versão)

- **Matrizes:** `Matrix.fromBlocks`, `Matrix.reindex`, `finSumFinEquiv`, `Matrix.fromBlocks_mulVec`, `Matrix.submatrix_mulVec_equiv`, `Matrix.mulVec_mulVec`, `Matrix.ext_iff_mulVec`, notação `!![a, b; c, d]` (com `#eval`).
- **Vetores em `Fin`:** `Fin.append`, `Fin.castAdd`, `Fin.natAdd`, `Fin.addCases` (indução: `induction i using Fin.addCases`), `Fin.append_castAdd_natAdd`, `Fin.forall_fin_one`, `Fin.forall_fin_two`, `Fin.sum_univ_succ`.
- **Pontos fixos (Parte II):** `OrderHom.lfp`, `OrderHom.lfp_le` (regra de indução), `OrderHom.map_lfp` (é ponto fixo), `OrderHom.map_lfp_comp` (**rolling rule**, forma tradicional), `OrderHom.lfp_lfp` (regra diagonal), `GaloisConnection`. **A fusão não existe na Mathlib.**
- **Atenção:** a Mathlib exige reticulado completo para `lfp`; o artigo trabalha com posets e hipóteses de existência.

---

## 7. Material de referência

- Notas da aula de 21/10: `Aula_21_10\Notas_Aula_21_10_NicollyZorzam.pdf`. Slides: `Aula_21_10\GLA - Escola de Verao do IC - 2023 Parte 1.pptx`.
  - Os slides 119–129 ("preto antes e branco depois": as equações viram um algoritmo de forma normal) são úteis para a etapa 9.
- Quadro da aula de 18/11 (fusão, por desigualdades): `Aula_18_11\`.
  - Enunciado do quadro: *f adjunta à esquerda e f∘g = h∘f ⟹ f(μg) = μh*.
  - Lemas usados: f(f̄(x)) ≤ x; x ≤ f̄(f(x)); adjunta ⟹ monótona.
  - Menor pré-ponto fixo: regra de computação f(μf) ≤ μf e regra de indução f(x) ≤ x ⟹ μf ≤ x.
- Artigo: G. de M. Freire, H. M. Gualandi, H. Nobrega, J. Paixão. *An Equational and Graphical Fixed-Point Calculus (Functional Pearl)*. Proc. ACM Program. Lang. 10, ICFP, Art. 275, ago. 2026. https://doi.org/10.1145/3828673. Arquivo: `2026-equational-fixed-point-calculus.pdf`.
  - Rolling rule gráfica: Cálculo 4.4 (passos μ-def, C1, D7, μ-def) e Teorema 4.5.
  - Fusão: Cálculos 4.12–4.13, Lemas 4.14–4.15, Teoremas 4.16–4.17.
  - Regras de manipulação: Figura 3. Semântica dos geradores: Figura 1.

---

## 8. Próximos passos

1. ~~F1~~ (concluída).
2. ~~F2~~ (concluída).
3. ~~F3 e F4~~ (concluídas).
4. ~~F5~~ (concluída). **Parte II completa.**
5. Parte I: ~~etapas 5 a 9~~ (concluídas); 10 como extra se sobrar tempo.
6. Preparar a apresentação: distributividade (Parte I), rolling rule e fusão (Parte II).

**Pendência pequena:** `DiagramasLean/Basic.lean` (do template) está sem uso e pode ser apagado.
