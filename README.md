# Calculadora de diagramas

Diagramas de cordas formalizados em **Lean 4 + Mathlib**: álgebra linear gráfica e cálculo de pontos fixos.

**Autores:** Nicolly Zorzam Moura (DRE 121037550) e Miguel Angelo Santos Bicudo (DRE 126069243)
**Disciplina:** Álgebra para Programação, Instituto de Computação, UFRJ. Prof. João Antônio Récio da Paixão.

O diagrama **entra como termo** de uma sintaxe (não como imagem). O Lean calcula o que ele significa
(a matriz e a relação entre fios de entrada e saída) e **prova** os resultados vistos em aula.

- **Parte I, álgebra linear gráfica** (aula de 21/10): geradores soma, zero, cópia, descarte, identidade,
  twist e escalares; composição em série (`⨾`) e em paralelo (`⊕ₚ`).
- **Parte II, pontos fixos** (aula de 18/11 e o artigo de Freire, Gualandi, Nobrega e Paixão, ICFP 2026):
  diagramas sobre ordens, em que o laço representa o menor pré-ponto fixo.

O plano está em [`docs/Plano_Projeto_DiagramasLean.pdf`](docs/Plano_Projeto_DiagramasLean.pdf). As decisões,
os problemas encontrados e as soluções estão em [`docs/DIARIO_DO_PROJETO.md`](docs/DIARIO_DO_PROJETO.md).

## O que está provado

Todos os arquivos compilam **sem erros e sem `sorry`** (o único aviso é o do Lake sugerindo o novo sistema de módulos).

### Parte I: álgebra linear gráfica

| Arquivo | Conteúdo | Teoremas principais |
|---|---|---|
| `Sintaxe.lean` | o tipo `Diag m n` (m fios de entrada, n de saída) e exemplos da aula | — |
| `Matriz.lean` | semântica matricial: série = produto, paralelo = blocos | `toMatrix_exemploTriangular` ([[4,0],[2,3]]) |
| `Relacao.lean` | semântica relacional: série = ∃, paralelo = ∧ | `toRel_iff_mulVec` (concordância), `mesmoComportamento_iff_toMatrix` |
| `Axiomas.lean` | os axiomas da aula e a lei 1D×2D | `lei_1D_2D`, `soma_comutativa`, …, `desenrolar_fios` |
| `Naturais.lean` | naturais como açúcar sintático | `natural_distributiva`, `dois_mais_tres`, `natural_seq` |
| `NaturaisAxiomas.lean` | **distributividade pelos axiomas**, por indução, passo a passo | `distributiva_axiomas` |
| `Dualidade.lean` | virar e trocar a cor = transposta | `toMatrix_virarTrocarCor`, `MesmoComportamento.dual` |
| `Inversas.lean` | inversa point free; inversa de triangular | `exemploTriangular_inversa`, `inversa_triangular_blocos` |
| `FormaNormal.lean` | matriz → diagrama (2×2), com ida e volta | `toMatrix_formaNormal`, `formaNormal_toMatrix` |

### Parte II: pontos fixos (`PontoFixo/`)

| Arquivo | Conteúdo | Teoremas principais |
|---|---|---|
| `Relacoes.lean` | relações entre ordens, geradores, viabilidade | `laco_caixa_copia` |
| `Regras.lean` | regras do desenho (Figura 3 do artigo) | `caixa_copia` (C1), `laco_rolar` (D7) |
| `Rolling.lean` | menor pré-ponto fixo e **rolling rule** | `rolling_grafica`, `rolling_rule`, `rolling_mathlib` |
| `Fusao.lean` | **fusão** de pontos fixos | `fusao`, `fusao_quadro`, `fusao_lfp` |

## Como compilar

Versões: Lean `v4.37.0-rc1` e Mathlib `v4.37.0-rc1` (fixadas em `lean-toolchain` e `lake-manifest.json`).

```bash
lake exe cache get   # baixa a Mathlib já compilada (só na primeira vez)
lake build
```

A primeira compilação depois de uma pausa pode levar alguns minutos, porque a Mathlib é lida do disco.

## Referência

G. de M. Freire, H. M. Gualandi, H. Nobrega e J. Paixão. *An Equational and Graphical Fixed-Point Calculus
(Functional Pearl)*. Proc. ACM Program. Lang. 10, ICFP, Article 275, 2026. https://doi.org/10.1145/3828673
