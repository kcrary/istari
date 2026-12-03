
Require Import Coq.Lists.List.
Import ListNotations.

Require Import Tactics.
Require Import Sequence.
Require Import Syntax.
Require Import Subst.
Require Import SimpSub.
Require Import Promote.
Require Import Hygiene.
Require Import Rules.
Require Import DerivedRules.
Require Defs.
Require Import Obligations.
Require Import Morphism.
Require Import DefsEquiv.

Require Import ValidationUtil.
Require Import Relation.
Require Import Equivalence.
Require Import Equivalences.
Require Import Dynamic.
Require Import Defined.
Require Import DerivedRules.

Require ValidationNative.


Hint Rewrite def_fut def_sigma : prepare.


Lemma kindReversible_valid : kindReversible_obligation.
Proof.
prepare.
intros G a i k ext1 ext0 Hk Ha.
rewrite -> def_squash.
eapply tr_kind_reversible; eauto.
Qed.


Lemma integerReversible_valid : integerReversible_obligation.
Proof.
prepare.
intros G m ext0 Hm.
rewrite -> def_squash.
unfold Defs.integer in Hm |- *.
apply tr_nativetp_reversible; auto.
exact Native.zeroz.
Qed.


Lemma symbolReversible_valid : symbolReversible_obligation.
Proof.
prepare.
intros G m ext0 Hm.
rewrite -> def_squash.
unfold Defs.symbol in Hm |- *.
so Native.symbol_nonempty as (x & _).
apply tr_nativetp_reversible; auto.
Qed.
