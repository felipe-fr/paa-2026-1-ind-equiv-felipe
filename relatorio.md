# Projeto e Análise de Algoritmos (2026/1) — Projeto de Formalização

**Tema 5: Equivalência entre diferentes noções de indução**

**Nome:** Felipe de Oliveira Fonseca Ribeiro
**Matrícula:** 19/0106298

## Descrição

Este projeto formaliza, em Coq/Rocq, a equivalência entre três princípios
sobre os números naturais:

- **PIM** — Princípio da Indução Matemática (indução fraca/padrão);
- **PIF** — Princípio da Indução Forte;
- **PBO** — Princípio da Boa Ordenação.

O arquivo `ind_equiv.v` contém as definições dos três princípios e prova os
três teoremas de equivalência pedidos no enunciado:

- `PIM_equiv_PIF : PIM <-> PIF`
- `PBO_equiv_PIM : PBO <-> PIM`
- `PBO_equiv_PIF : PBO <-> PIF`

## Estratégia de prova

Em vez de provar as três equivalências de forma totalmente independente
(o que exigiria seis implicações), provamos apenas quatro implicações
"atômicas":

- (A) `PIM -> PIF`
- (B) `PIF -> PIM`
- (C) `PIF -> PBO`
- (D) `PBO -> PIM`

e derivamos `PBO_equiv_PIM` e `PBO_equiv_PIF` por composição/transitividade
de `<->`, evitando reprovar tudo do zero.

- (A) é provada por um lema auxiliar de generalização (`Haux`): mostra-se
  primeiro a propriedade mais forte "para todo `k`, para todo `m <= k`,
  `Q m`" por indução comum em `k`, e então instancia-se com `m = k = n`.
- (B) é imediata: a hipótese de indução forte em `PIF`, quando aplicada a
  `k = S k'`, já fornece `Q k'` (bastando `k' < S k'`), reduzindo ao caso
  indutivo de `PIM`.
- (C) usa o terceiro excluído (`classic`, de `Classical_Prop`) para decidir,
  em cada passo da indução forte sobre `k`, se existe algum `j < k` também
  satisfazendo `P`; se existir, o menor testemunho já foi encontrado pela
  hipótese de indução; senão, o próprio `k` é o mínimo.
- (D) usa o PBO aplicado ao predicado `fun x => ~ P x`: se existisse algum
  natural que não satisfaz `P`, o PBO daria o *menor* deles, `m`; mostra-se
  por absurdo que nem `m = 0` (contradiz `P 0`) nem `m = S k'` (contradiz o
  passo indutivo, já que todos os `x < m` satisfazem `P`, em particular
  `k'`) são possíveis.

## Erro encontrado no enunciado/rascunho e correção

O enunciado fornecido como ponto de partida continha dois usos de `apply`
que **não compilam** na versão do Rocq utilizada (9.1.1). Ambos os casos têm
a mesma causa raiz e foram corrigidos.

### 1. `PIF_to_PBO`: unificação de ordem superior ambígua

O trecho original:

```coq
assert (HQ: forall k, P k -> exists m, P m /\ forall x, x < m -> ~ P x).
{ apply HPIF.
  intros k IH HPk.
  ...
```

falha porque, ao tentar unificar a conclusão `forall n, Q n` de `PIF` com o
objetivo `forall k, P k -> exists m, ...`, o Coq não consegue inferir de
forma determinística que `Q` deveria ser a função `fun k => P k -> exists
m, ...` (dependente de `k`). Em vez disso, a tática `apply` escolhe a
unificação trivial (não dependente), fazendo com que a hipótese de indução
`IH` fique com um tipo sem sentido, com um `k` "fantasma" internamente
duplicado:

```
IH : forall m : nat, m < k ->
     forall k : nat, P k -> exists m0 : nat, P m0 /\ ...
```

o que quebra a prova logo em seguida (`IH j Hjk HPj` falha, pois o `j`
fornecido é interpretado como argumento de tipo `nat` no lugar errado).

**Correção:** fornecer `Q` explicitamente à `HPIF`, eliminando a ambiguidade
de unificação:

```coq
apply (HPIF (fun k => P k -> exists m, P m /\ forall x, x < m -> ~ P x)).
```

### 2. `PBO_equiv_PIM` e `PBO_equiv_PIF`: heurística de `apply` sobre `<->` confundida por tipos com o mesmo "esqueleto"

O trecho original:

```coq
assert (HPIF: PIF) by (apply PIM_equiv_PIF; exact HPIM).
```

e, similarmente, `apply PIM_equiv_PIF.` em `PBO_equiv_PIF`. Aqui `apply`
sobre um lema `H : A <-> B` tenta decidir automaticamente qual das duas
implicações (`A -> B` ou `B -> A`) usar, comparando a conclusão de cada uma
com o objetivo atual. O problema é que `PIM` e `PIF` têm exatamente o mesmo
"esqueleto" sintático externo,
`forall X : nat -> Prop, (...) -> forall n, X n`,
diferindo apenas na hipótese interna (`P 0` e o passo de indução comum, no
caso de `PIM`, versus a hipótese de indução forte, no caso de `PIF`). Isso
faz com que a heurística de casamento do `apply` se confunda: ela consegue
casar o objetivo com o esqueleto externo de qualquer um dos dois lados por
unificação de ordem superior (deixando a variável predicado como
metavariável flexível), mas erra ao decidir qual hipótese interna deveria
ficar como novo objetivo, produzindo o erro:

```
The term "HPIM" has type "PIM" while it is expected to have type "PIF"
(cannot unify "forall k : nat, (forall m : nat, m < k -> P m) -> P k"
and "P 0").
```

Reproduzimos esse comportamento isoladamente em um arquivo mínimo
(`Axiom PIM_equiv_PIF : PIM <-> PIF.` seguido de `apply PIM_equiv_PIF;
exact HPIM.`) para confirmar que o problema é genuinamente esse conflito de
unificação, e não um erro em outra parte da prova.

**Correção:** evitar a heurística automática de `apply` sobre `<->` nesses
dois pontos, usando as projeções `proj1`/`proj2` explicitamente, o que força
uma aplicação de função comum (sem a etapa de "adivinhar a direção"):

```coq
apply (proj1 PIM_equiv_PIF); exact HPIM.
...
apply (proj1 PIM_equiv_PIF).
apply (PBO_to_PIM HPBO).
```

Com essas duas correções, o arquivo compila sem erros em Rocq 9.1.1
(`coqc ind_equiv.v`), restando apenas avisos de depreciação sobre a forma
`Require Import` sem o prefixo `From Stdlib`, que não afetam a
corretude da prova.

## Ambiente utilizado

- Rocq (Coq) 9.1.1, instalado via `brew install rocq`.
- Compilação: `coqc ind_equiv.v`.

## Repositório

`ind_equiv.v` contém toda a formalização descrita acima.
