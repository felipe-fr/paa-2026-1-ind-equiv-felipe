(* Equivalência entre o Princípio da Indução Matemática e o Princípio da Indução Forte *)

(* begin hide *)
Require Import Arith.
Require Import Lia.
Require Import Coq.Logic.Classical_Prop.
(* end hide *)

(** Seja [P] uma propriedade sobre os números naturais. O Princípio da Indução Matemática (PIM) pode ser enunciado da seguinte forma:  *)

Definition PIM :=
  forall P: nat -> Prop,
    (P 0) ->
    (forall k, P k -> P (S k)) ->
    forall n, P n.

(** Seja [Q] uma propriedade sobre os números naturais. O Princípio da Indução Forte (PIF) pode ser enunciado da seguinte forma:  *)

Definition PIF :=
  forall Q: nat -> Prop,
    (forall k, (forall m, m<k -> Q m) -> Q k) ->
    forall n, Q n.


(** Dado um predicado [P] sobre naturais, se existe um natural [n] que satisfaz a propriedade [P], então existe um [m] que é o menor natural que satisfaz a propriedade [P]. Esta propriedade é conhecida como o Princípio da Boa Ordenação (PBO): *)
Definition PBO := forall P : nat -> Prop,
  (exists n : nat, P n) ->
  exists m : nat, P m /\ forall x : nat, x < m -> ~ P x.

(** Prove que estes princípios são equivalentes: *)

(** Estratégia de prova: em vez de provar as três equivalências de forma
    totalmente independente, provamos apenas quatro implicações "atômicas"
    - (A) PIM -> PIF
    - (B) PIF -> PIM
    - (C) PIF -> PBO
    - (D) PBO -> PIM
    e derivamos [PBO_equiv_PIM] e [PBO_equiv_PIF] por composição/transitividade
    de [<->], evitando reprovar tudo do zero. *)

Theorem PIM_equiv_PIF: PIM <-> PIF.
Proof.
  split.
  - (* PIM -> PIF *)
    intros HPIM Q HQ n.
    assert (Haux: forall k, forall m, m <= k -> Q m).
    { induction k as [|k IHk]; intros m Hm.
      - assert (m = 0) by lia; subst.
        apply HQ. intros m' Hm'. exfalso. lia.
      - assert (Hcase: m <= k \/ m = S k) by lia.
        destruct Hcase as [Hle | Heq].
        + apply IHk. exact Hle.
        + subst. apply HQ. intros m' Hm'. apply IHk. lia.
    }
    apply (Haux n n). lia.
  - (* PIF -> PIM *)
    intros HPIF P HP0 HStep n.
    apply HPIF.
    intros k IH.
    destruct k as [|k'].
    + exact HP0.
    + apply HStep. apply IH. lia.
Qed.

(** Lema auxiliar (C): PIF -> PBO. *)
Lemma PIF_to_PBO : PIF -> PBO.
Proof.
  intros HPIF P [n Hn].
  assert (HQ: forall k, P k -> exists m, P m /\ forall x, x < m -> ~ P x).
  { apply (HPIF (fun k => P k -> exists m, P m /\ forall x, x < m -> ~ P x)).
    intros k IH HPk.
    destruct (classic (exists j, j < k /\ P j)) as [[j [Hjk HPj]] | Hnone].
    - exact (IH j Hjk HPj).
    - exists k. split.
      + exact HPk.
      + intros x Hx HPx. apply Hnone. exists x. split; [exact Hx | exact HPx].
  }
  exact (HQ n Hn).
Qed.

(** Lema auxiliar (D): PBO -> PIM. *)
Lemma PBO_to_PIM : PBO -> PIM.
Proof.
  intros HPBO P HP0 HStep n.
  assert (Hcontra: ~ exists k, ~ P k).
  { intros [k Hk].
    destruct (HPBO (fun x => ~ P x) (ex_intro _ k Hk)) as [m [HnPm Hforall]].
    destruct m as [|k'].
    - exact (HnPm HP0).
    - assert (HPk': P k').
      { apply NNPP. apply Hforall. lia. }
      exact (HnPm (HStep k' HPk')).
  }
  destruct (classic (P n)) as [Hp | Hnp].
  - exact Hp.
  - exfalso. apply Hcontra. exists n. exact Hnp.
Qed.

Theorem PBO_equiv_PIM: PBO <-> PIM.
Proof.
  split.
  - exact PBO_to_PIM.
  - intros HPIM.
    assert (HPIF: PIF) by (apply (proj1 PIM_equiv_PIF); exact HPIM).
    apply (PIF_to_PBO HPIF).
Qed.

Theorem PBO_equiv_PIF: PBO <-> PIF.
Proof.
  split.
  - intros HPBO.
    apply (proj1 PIM_equiv_PIF).
    apply (PBO_to_PIM HPBO).
  - exact PIF_to_PBO.
Qed.

(** Repositório: %\url{https://github.com/flaviodemoura/ind_equiv}% *)
