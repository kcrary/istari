
Require Import Coq.Lists.List.
Import ListNotations.

Require Import Tactics.
Require Import Axioms.
Require Import Sigma.
Require Import Equality.
Require Import Sequence.
Require Import Relation.
Require Import Ordinal.
Require Import Syntax.
Require Import SimpSub.
Require Import Dynamic.
Require Import Ofe.
Require Import Uniform.
Require Import Intensional.
Require Import Candidate.
Require Import System.
Require Import Semantics.
Require Import SemanticsKnot.
Require Import Judgement.
Require Import Hygiene.
Require Import ProperClosed.
Require Import ProperFun.
Require Import Shut.

Require Import SemanticsFut.
Require Import Equivalence.
Require Import Equivalences.
Require Import ProperLevel.
Require Import Defined.
Require Import PageType.
Require Import Subsumption.
Require Import Truncate.
Require Import Urelsp.
Require Import Extend.
Require Import SemanticsEqual.
Require Import SemanticsPi.
Require Import SemanticsSet.
Require Import SemanticsSigma.
Require Import SemanticsSimple.
Require Import ProperDownward.
Require Import ProperLevel.
Require Import SoundUtil.
Require Import Model.
Require Import Constructor.
Require Import Spacify. 
Require Import Standard.
Require Import SemanticsKind.
Require Import SemanticsNative.


Local Ltac prove_hygiene :=
  repeat (apply hygiene_auto; cbn; repeat2 split; auto);
  eauto using hygiene_weaken, clo_min, hygiene_shift', hygiene_subst1, subst_closub;
  try (apply hygiene_var; cbn; auto; done).


Lemma interp_fut_invert :
  forall s i a R,
    interp toppg s i (fut a) R
    -> exists A,
         hygiene clo a
         /\ (i > 0 -> interp toppg s (pred i) a A)
         /\ den R = fut_urel stop i (den A).
Proof.
intros s i a R Hint.
invert (basic_value_inv _#6 value_fut Hint).
  {
  intros Hcla <- <-.
  exists (iubase empty_urel).
  do2 2 split; auto.
  intro H.
  omega.
  }

  {
  intros j A Hint' <- <-.
  exists A.
  do2 2 split; auto.
  eapply basic_closed; eauto.
  }
Qed.



(* This proof was written by a human, but the key idea for the proof
   came from an AI.  It's unclear where the AI got it.

   The key idea is that the desired upstream term cannot be expressed
   syntactically, but in the semantics we can cook up a candidate that
   will serve the purpose.  Candidates are standalone mathematical
   objects that do not rely on a step index, so they can move through
   time at will.

   Since the upstream term cannot be expressed syntactically, the
   squash is essential.  The restriction to kinds is because those are
   the types that are isomorphic to metric spaces, and thus those are
   the ones from which we can extract a candidate.

   The notion of reversibility is motivated by the notion called
   totality in First Steps in Synthetic Guarded Domain Theory:
   Step-Indexing in the Topos of Trees, by Birkedal, Moegelberg,
   Schwinghammer, and Stoevring.
*)
Lemma sound_kind_reversible :
  forall G lv k a,
    pseq G (deq k k (kind lv))
    -> pseq G (deq a a (fut k))
    -> pseq G (deq triv triv (squash (sigma k (equal (fut (subst sh1 k)) (subst sh1 a) (next (var 0)))))).
Proof.
intros G lv k a.
revert G.
refine (seq_pseq 3 [] lv [] k [] a 2 [] _ [] _ _ _); cbn.
intros G Hcllv Hclk Hcla Hseqk Hseqa.
rewrite -> seq_deq in Hseqk, Hseqa |- *.
intros i s s' Hs.
so (pwctx_impl_closub _#4 Hs) as (Hcls & Hcls').
so (Hseqk _#3 Hs) as (R & Hl & Hr & H & _).
simpsubin Hl.
simpsubin Hr.
invert (basic_value_inv _#6 value_kind Hl).
intros pg Hltpg Hintpg Hltspg Heq.
invert (basic_value_inv _#6 value_kind Hr).
intros pg' Hltpg' Hintpg' Hltspg' Heq'.
so (iukind_inj _#7 (eqtrans Heq (eqsymm Heq'))).
subst pg'.
clear Heq'.
subst R.
so (proof_irrelevance _ Hltpg Hltpg').
subst Hltpg'.
so (proof_irrelevance _ Hltspg Hltspg').
subst Hltspg'.
clear Hl Hr.
cbn in H.
decompose H.
intros _ Q K Hkindl Hkindr Hkl Hkr.
rewrite -> sintk_unroll in Hkindl, Hkindr.
rewrite -> sint_unroll in Hkl, Hkr.
eassert _ as Hspace; [refine (spacify _#6 Hkindl _) |].
  {
  refine (interp_increase _#6 _ Hkl).
  apply lt_page_impl_succ_le_page; auto.
  }
so (Hseqa i s s' Hs) as (FK & Hfkl & Hfkr & Ha & _).
simpsubin Hfkl.
simpsubin Hfkr.
exploit (extract_functional toppg i
           (den K)
           (equal (fut (subst sh1 (subst s k))) (subst sh1 (subst s a)) (next (var 0)))
           (equal (fut (subst sh1 (subst s' k))) (subst sh1 (subst s' a)) (next (var 0)))) as H.
  {
  setoid_rewrite -> (basic_impl_iutruncate _#6 Hkl) at 1.
  apply den_iutruncate.
  }

  {
  prove_hygiene.
  }

  {
  prove_hygiene.
  }

  {
  intros j m p Hmp.
  simpsub.
  so (basic_member_index _#9 Hkl Hmp) as Hj.
  destruct j as [| j].
    {
    assert (srel true (den (iufut0 stop)) 0 (subst s a) (subst s' a)) as H1.
      {
      so (interp_fut_invert _#4 Hfkl) as (R' & _ & _ & Heq).
      rewrite -> Heq in Ha.
      cbn in Ha |- *.
      decompose Ha.
      intros b c _ Hcl Hcl' Hstepb Hstepc _.
      exists b, c.
      do2 5 split; auto.
      intro H.
      omega.
      }
    assert (srel true (den (iufut0 stop)) 0 (next m) (next p)) as H2.
      {
      cbn.
      so (urel_closed _#5 Hmp) as (Hclm, Hclp).
      exists m, p.
      do2 5 split; auto using star_refl.
        {
        prove_hygiene.
        }

        {
        prove_hygiene.
        }

        {
        intro H.
        omega.
        }
      }
    exists (iuequal stop true 0 (iufut0 stop) (subst s a) (next m) (subst s' a) (next p) H1 H2).
    split.
      {
      apply interp_eval_refl.
      apply interp_equal.
      apply interp_eval_refl.
      apply interp_fut_zero.
      prove_hygiene.
      }

      {
      rewrite -> iuequal_swap.
      cbn.
      apply interp_eval_refl.
      apply interp_equal.
      apply interp_eval_refl.
      apply interp_fut_zero.
      prove_hygiene.
      }
    }
  invert (basic_value_inv _#6 value_fut Hfkl).
    {
    intros _ H _.
    omega.
    }
  intros i' K' Hkl' <- Heq.
  rename i' into i.
  so (interp_fun _#7 (basic_downward _#7 (Nat.le_succ_diag_r _) Hkl) Hkl').
  subst K'.
  clear Hkl'.
  invert (basic_value_inv _#6 value_fut Hfkr).
  intros K' Hkr' _.
  so (interp_fun _#7 (basic_downward _#7 (Nat.le_succ_diag_r _) Hkr) Hkr').
  subst K'.
  clear Hkr'.
  subst FK.
  cbn in Ha.
  decompose Ha.
  intros b c _ _ _ Hsteps Hsteps' H.
  so (H (Nat.lt_0_succ _)) as Hbc.
  clear H.
  cbn in Hbc.
  destruct Hbc as (_ & Hbc).
  assert (srel true (den (iufut stop (S j) (iutruncate (S j) K))) (S j) (subst s a) (subst s' a)) as H1.
    {
    cbn [srel].
    exists b, c.
    do2 5 split; auto.
      {
      prove_hygiene.
      }

      {
      prove_hygiene.
      }
    intros _.
    cbn.
    split; auto.
    apply (urel_downward_leq _#3 i); auto.
    omega.
    }
  assert (srel true (den (iufut stop (S j) (iutruncate (S j) K))) (S j) (next m) (next p)) as H2.
    {
    so (urel_closed _#5 Hmp) as (Hclm, Hclp).
    exists m, p.
    do2 5 split; auto using star_refl.
      {
      prove_hygiene.
      }

      {
      prove_hygiene.
      }
    intros _.
    split; auto.
    apply (urel_downward_leq _#3 (S j)); auto.
    }
  exists (iuequal stop true (S j) (iufut stop (S j) (iutruncate (S j) K)) (subst s a) (next m) (subst s' a) (next p) H1 H2).
  split.
    {
    apply interp_eval_refl.
    apply interp_equal.
    apply interp_eval_refl.
    apply interp_fut.
    apply (basic_downward _#3 (S i)).
      {
      omega.
      }
    refine (interp_increase _#6 _ Hkl).
    apply lt_page_impl_succ_le_page; auto.
    }

    {
    rewrite -> iuequal_swap.
    cbn.
    apply interp_eval_refl.
    apply interp_equal.
    apply interp_eval_refl.
    apply interp_fut.
    apply (basic_downward _#3 (S i)).
      {
      omega.
      }
    refine (interp_increase _#6 _ Hkr).
    apply lt_page_impl_succ_le_page; auto.
    }
  }
destruct H as (E & Hel & Her).
simpsub.
exists (iuset stop (iubase (unit_urel stop i)) (semiconst_ne (unit_urel stop i) (iusigma stop K E))).
do2 2 split.
  {
  unfold squash.
  apply interp_eval_refl.
  apply interp_set.
    {
    apply interp_eval_refl.
    apply interp_unit.
    }
  apply functional_i.
    {
    simpsub.
    cbn [Nat.add].
    prove_hygiene.
      {
      rewrite -> subst_compose.
      apply hygiene_shift_permit.
      prove_hygiene.
      }

      {
      rewrite <- (compose_sh_sh _ 1 1).
      rewrite -> subst_compose.
      rewrite -> subst_compose.
      apply hygiene_shift_permit.
      apply hygiene_shift_permit.
      prove_hygiene.
      }

      {
      rewrite <- (compose_sh_sh _ 1 1).
      rewrite -> subst_compose.
      rewrite -> subst_compose.
      apply hygiene_shift_permit.
      apply hygiene_shift_permit.
      prove_hygiene.
      }
    }

    {
    cbn.
    rewrite -> ceiling_unit.
    rewrite -> Nat.min_idempotent.
    reflexivity.
    }
  intros j m p Hj Hmp.
  simpsub.
  cbn.
  unfold semiconst.
  rewrite -> urelsp_index_inj.
  rewrite -> iutruncate_iusigma.
  apply interp_eval_refl.
  apply interp_sigma.
    {
    apply (basic_downward _#3 i); [omega |].
    refine (interp_increase _#6 _ Hkl).
    apply lt_page_impl_succ_le_page; auto.
    }
  so (functional_downward _#4 j _#3 Hj Hel) as Hel'.
  simpsubin Hel'.
  exact Hel'.
  }

  {
  unfold squash.
  apply interp_eval_refl.
  apply interp_set.
    {
    apply interp_eval_refl.
    apply interp_unit.
    }
  apply functional_i.
    {
    simpsub.
    cbn [Nat.add].
    prove_hygiene.
      {
      rewrite -> subst_compose.
      apply hygiene_shift_permit.
      prove_hygiene.
      }

      {
      rewrite <- (compose_sh_sh _ 1 1).
      rewrite -> subst_compose.
      rewrite -> subst_compose.
      apply hygiene_shift_permit.
      apply hygiene_shift_permit.
      prove_hygiene.
      }

      {
      rewrite <- (compose_sh_sh _ 1 1).
      rewrite -> subst_compose.
      rewrite -> subst_compose.
      apply hygiene_shift_permit.
      apply hygiene_shift_permit.
      prove_hygiene.
      }
    }

    {
    cbn.
    rewrite -> ceiling_unit.
    rewrite -> Nat.min_idempotent.
    reflexivity.
    }
  intros j m p Hj Hmp.
  simpsub.
  cbn.
  unfold semiconst.
  rewrite -> urelsp_index_inj.
  rewrite -> iutruncate_iusigma.
  apply interp_eval_refl.
  apply interp_sigma.
    {
    apply (basic_downward _#3 i); [omega |].
    refine (interp_increase _#6 _ Hkr).
    apply lt_page_impl_succ_le_page; auto.
    }
  so (functional_downward _#4 j _#3 Hj Her) as Her'.
  simpsubin Her'.
  exact Her'.
  }
assert (rel (den (iuset stop (iubase (unit_urel stop i)) (semiconst_ne (unit_urel stop i) (iusigma stop K E)))) i triv triv) as H.
2:{
  auto.
  }
cbn.
cut (exists t (Ht : rel (den K) i t t), rel (den (pi1 E (urelspinj (den K) i t t Ht))) i triv triv).
  {
  intros (t & Ht & HEt).
  so (urel_closed _#5 Ht) as (Hclt & _).
  assert (rel (unit_urel stop i) i triv triv) as Htriv.
    {
    do2 5 split; auto using star_refl; apply hygiene_auto; cbn; auto.
    }
  exists (ppair t triv), (ppair t triv), Htriv.
  rewrite -> urelsp_index_inj.
  split.
    {
    omega.
    }
  exists t, t, triv, triv, Ht.
  do2 4 split; auto using star_refl.
    {
    prove_hygiene.
    }
  
    {
    prove_hygiene.
    }
  }
cut (exists t , rel (den K) i t t /\ rel (den FK) i (subst s a) (next t)).
  {
  intros (t & Ht & Hat).
  so (urel_closed _#5 Ht) as (Hclt & _).
  exists t, Ht.
  invert Hel.
  intros _ _ Hact.
  so (Hact _ _ _ (le_refl _) Ht) as H.
  simpsubin H.
  invert (basic_value_inv _#6 value_equal H).
  clear H.
  intros p q FK' Hmp Hnq Hfkl' Heq.
  so (interp_fun _#7 Hfkl Hfkl').
  subst FK'.
  clear Hfkl'.
  setoid_rewrite <- Heq.
  clear Heq.
  do2 5 split; auto using star_refl.
  2:{
    prove_hygiene.
    }

  2:{
    prove_hygiene.
    }
  exists (next t).
  cbn.
  split; auto.
  invert (basic_value_inv _#6 value_fut Hfkl).
    {
    intros _ <- <-.
    exists t, t.
    do2 5 split; auto using star_refl; try prove_hygiene.
    intro H.
    exfalso.
    omega.
    }
  intros i' K' Hkl' <- <-.
  so (interp_fun _#7 (basic_downward _#7 (Nat.le_succ_diag_r _) Hkl) Hkl').
  subst K'.
  exists t, t.
  do2 5 split; auto using star_refl; try prove_hygiene.
  intros _.
  cbn.
  split; auto.
  apply urel_downward; auto.
  }
clear E Hel Her.
so (kinterp_level_bound _#5 Hkindl) as Hlevel.
destruct i as [| i].
  { 
  eassert (level Q << stop) as h.
    {
    apply le_ord_succ.
    apply (le_ord_trans _ (cin pg)); auto.
    apply cin_top.
    }
  invert (basic_value_inv _#6 value_fut Hfkl).
  intros _ <-.
  cbn in Ha.
  decompose Ha.
  intros b c _ _ _ Hstepsb Hstepsc _.
  exists (app (fromsp stop pg Q) (ext (objin (objsome (expair Q (space_inhabitant Q)) h)))).
  split.
    {
    eapply arrow_action_app.
      {
      apply spacification_fromsp; auto.
      }
    exists (proj 0 Q (std 1 Q (space_inhabitant Q))).
    split.
      {
      apply cinterp_eval_refl.
      apply interp_ext; auto.
      }

      {
      apply cinterp_eval_refl.
      apply interp_ext; auto.
      }
    }

    {
    exists b, (app (fromsp stop pg Q) (ext (objin (objsome (expair Q (space_inhabitant Q)) h)))).
    do2 5 split; auto using star_refl; try prove_hygiene.
      {
      apply fromsp_hygiene.
      }
    intro H.
    omega.
    }
  }
invert (basic_value_inv _#6 value_fut Hfkl).
intros K' Hkl' <-.
so (interp_fun _#7 (basic_downward _#7 (Nat.le_succ_diag_r _) Hkl) Hkl').
subst K'.
clear Hkl'.
cbn in Ha.
decompose Ha.
intros b c _ _ _ Hstepsb Hstepsc H.
so (H (Nat.lt_0_succ _)) as Hbc.
clear H.
destruct Hbc as (_ & Hbc).
cbn in Hbc.
so (urel_closed _#5 Hbc) as (Hclb & Hclc).
(* The heart of the proof is here. *)
so (arrow_action_app _#9 (urel_downward _#5 (spacification_tosp _#4 Hspace)) Hbc) as HbcQ.
destruct HbcQ as (X & HX & _).
set (Y := embed i Q X).
assert (cinterp pg true i (app (tosp stop pg Q) b) (projc i (expair Q Y))) as HY.
  {
  force_exact HX.
  f_equal.
  unfold projc.
  cbn.
  f_equal.
  unfold Y.
  symmetry.
  apply proj_embed.
  }
eassert (level Q << stop) as h.
  {
  apply le_ord_succ.
  apply (le_ord_trans _ (cin pg)); auto.
  apply cin_top.
  }
(* The actual upstream term. *)
exists (app (fromsp stop pg Q) (ext (objin (objsome (expair Q Y) h)))).
split.
  {
  apply (arrow_action_app _ (S i) (con_urel pg Q)).
    {
    apply spacification_fromsp; auto.
    }
  exists (proj (S i) Q (std (S (S i)) Q Y)).
  split.
    {
    apply cinterp_eval_refl.
    apply interp_ext; auto.
    }

    {
    apply cinterp_eval_refl.
    apply interp_ext; auto.
    }
  }

  {
  exists b.
  exists (app (fromsp stop pg Q) (ext (objin (objsome (expair Q Y) h)))).
  do2 5 split; auto using star_refl; try prove_hygiene.
    {
    apply fromsp_hygiene.
    }
  intros _.
  split; auto.
  cbn [pred].
  apply (urel_zigzag _#4 c (app (fromsp stop pg Q) (app (tosp stop pg Q) b))); auto.
    {
    apply (Hspace ander ander ander andel); auto.
    }
  apply (arrow_action_app _ (S i) (con_urel pg Q)).
    {
    change (rel (arrow_urel stop (S i) (con_urel pg Q) (den K)) i (fromsp stop pg Q) (fromsp stop pg Q)).
    apply urel_downward.
    apply spacification_fromsp; auto.
    }
  exists (proj i Q Y).
  split.
    {
    exact HY.
    }

    {
    change (cinterp pg false i (ext (objin (objsome (expair Q Y) h))) (projc i (expair Q Y))).
    rewrite -> (cbasic_impl_std _#6 HY).
    rewrite <- projc_stdc; auto.
    apply cinterp_eval_refl.
    apply interp_ext; auto.
    }
  }
Qed.


Lemma sound_nativetp_reversible :
  forall A f G m,
    A
    -> pseq G (deq m m (fut (nativetp A f)))
    -> pseq G (deq triv triv (squash (sigma (nativetp A f) (equal (fut (nativetp A f)) (subst sh1 m) (next (var 0)))))).
Proof.
intros A f G m a.
revert G.
refine (seq_pseq 1 [] m 1 [] _ _ _); cbn.
intros G Hclm Hseq.
rewrite -> seq_deq in Hseq |- *.
intros i s s' Hs.
so (pwctx_impl_closub _#4 Hs) as (Hcls & Hcls').
so (Hseq _#3 Hs) as (R & Hftl & Hftr & Hm & _).
simpsubin Hftl.
simpsubin Hftr.
exploit (extract_functional toppg i
           (native_urel A f stop i)
           (equal (fut (nativetp A f)) (subst sh1 (subst s m)) (next (var 0)))
           (equal (fut (nativetp A f)) (subst sh1 (subst s' m)) (next (var 0)))) as H.
  {
  rewrite -> ceiling_native.
  rewrite -> Nat.min_id.
  reflexivity.
  }

  {
  prove_hygiene.
  }

  {
  prove_hygiene.
  }

  {
  intros j n q Hnq.
  simpsub.
  so Hnq as (Hj & _).
  destruct j as [| j].
    {
    assert (srel true (den (iufut0 stop)) 0 (subst s m) (subst s' m)) as H1.
      {
      so (interp_fut_invert _#4 Hftl) as (R' & _ & _ & Heq).
      rewrite -> Heq in Hm.
      cbn in Hm |- *.
      decompose Hm.
      intros r t _ Hcl Hcl' Hstepb Hstepc _.
      exists r, t.
      do2 5 split; auto.
      intro H.
      omega.
      }
    assert (srel true (den (iufut0 stop)) 0 (next n) (next q)) as H2.
      {
      cbn.
      so (urel_closed _#5 Hnq) as (Hcln, Hclq).
      exists n, q.
      do2 5 split; auto using star_refl.
        {
        prove_hygiene.
        }

        {
        prove_hygiene.
        }

        {
        intro H.
        omega.
        }
      }
    exists (iuequal stop true 0 (iufut0 stop) (subst s m) (next n) (subst s' m) (next q) H1 H2).
    split.
      {
      apply interp_eval_refl.
      apply interp_equal.
      apply interp_eval_refl.
      apply interp_fut_zero.
      prove_hygiene.
      }

      {
      rewrite -> iuequal_swap.
      cbn.
      apply interp_eval_refl.
      apply interp_equal.
      apply interp_eval_refl.
      apply interp_fut_zero.
      prove_hygiene.
      }
    }
  invert (basic_value_inv _#6 value_fut Hftl).
    {
    intros _ H _.
    omega.
    }
  intros i' T Htl <- Heq.
  rename i' into i.
  invert (basic_value_inv _#6 value_fut Hftr).
  intros T' Htr Heq'.
  so (iufut_inj _#5 (eqtrans Heq (eqsymm Heq'))).
  subst T'.
  clear Heq'.
  subst R.
  invert (basic_value_inv _#6 (value_nativetp _ _) Htl).
  intros <-.
  cbn in Hm.
  decompose Hm.
  intros r t _ _ _ Hstepsr Hstepst H.
  so (H (Nat.lt_0_succ _)) as Hrt.
  clear H.
  cbn in Hrt.
  decompose Hrt.
  intros _ Hclr Hclt x Hrx Htx.
  assert (srel true (den (iufut stop (S j) (iutruncate (S j) (iubase (native_urel A f stop i))))) (S j) (subst s m) (subst s' m)) as H1.
    {
    cbn [srel].
    exists r, t.
    do2 5 split; auto.
      {
      prove_hygiene.
      }

      {
      prove_hygiene.
      }
    intros _.
    cbn.
    split; auto.
    do2 3 split.
      {
      omega.
      }

      {
      prove_hygiene.
      }

      {
      prove_hygiene.
      }
    exists x.
    auto.
    }
  assert (srel true (den (iufut stop (S j) (iutruncate (S j) (iubase (native_urel A f stop i))))) (S j) (next n) (next q)) as H2.
    {
    so (urel_closed _#5 Hnq) as (Hcln, Hclq).
    exists n, q.
    do2 5 split; auto using star_refl.
      {
      prove_hygiene.
      }

      {
      prove_hygiene.
      }
    intros _.
    split; auto.
    cbn.
    cbn in Hnq.
    decompose Hnq.
    intros _ _ _ y Hny Hqy.
    do2 3 split; auto using star_refl; try prove_hygiene.
    omega.
    }
  exists (iuequal stop true (S j) (iufut stop (S j) (iutruncate (S j) (iubase (native_urel A f stop i)))) (subst s m) (next n) (subst s' m) (next q) H1 H2).
  split.
    {
    apply interp_eval_refl.
    apply interp_equal.
    apply interp_eval_refl.
    apply interp_fut.
    apply (basic_downward _#3 i).
      {
      omega.
      }
    apply interp_eval_refl.
    apply interp_native.
    }

    {
    rewrite -> iuequal_swap.
    cbn.
    apply interp_eval_refl.
    apply interp_equal.
    apply interp_eval_refl.
    apply interp_fut.
    apply (basic_downward _#3 i).
      {
      omega.
      }
    apply interp_eval_refl.
    apply interp_native.
    }
  }
destruct H as (E & Hel & Her).
simpsub.
exists (iuset stop (iubase (unit_urel stop i)) (semiconst_ne (unit_urel stop i) (iusigma stop (iubase (native_urel A f stop i)) E))).
do2 2 split.
  {
  unfold squash.
  apply interp_eval_refl.
  apply interp_set.
    {
    apply interp_eval_refl.
    apply interp_unit.
    }
  apply functional_i.
    {
    simpsub.
    cbn [Nat.add].
    prove_hygiene.
    rewrite <- (compose_sh_sh _ 1 1).
    rewrite -> subst_compose.
    rewrite -> subst_compose.
    apply hygiene_shift_permit.
    apply hygiene_shift_permit.
    prove_hygiene.
    }

    {
    cbn.
    rewrite -> ceiling_unit.
    rewrite -> Nat.min_idempotent.
    reflexivity.
    }
  intros j n q Hj Hnq.
  simpsub.
  cbn.
  unfold semiconst.
  rewrite -> urelsp_index_inj.
  rewrite -> iutruncate_iusigma.
  apply interp_eval_refl.
  apply interp_sigma.
    {
    apply (basic_downward _#3 i); [omega |].
    apply interp_eval_refl.
    apply interp_native.
    }
  so (functional_downward _#4 j _#3 Hj Hel) as Hel'.
  simpsubin Hel'.
  exact Hel'.
  }

  {
  unfold squash.
  apply interp_eval_refl.
  apply interp_set.
    {
    apply interp_eval_refl.
    apply interp_unit.
    }
  apply functional_i.
    {
    simpsub.
    cbn [Nat.add].
    prove_hygiene.
    rewrite <- (compose_sh_sh _ 1 1).
    rewrite -> subst_compose.
    rewrite -> subst_compose.
    apply hygiene_shift_permit.
    apply hygiene_shift_permit.
    prove_hygiene.
    }

    {
    cbn.
    rewrite -> ceiling_unit.
    rewrite -> Nat.min_idempotent.
    reflexivity.
    }
  intros j n q Hj Hnq.
  simpsub.
  cbn.
  unfold semiconst.
  rewrite -> urelsp_index_inj.
  rewrite -> iutruncate_iusigma.
  apply interp_eval_refl.
  apply interp_sigma.
    {
    apply (basic_downward _#3 i); [omega |].
    apply interp_eval_refl.
    apply interp_native.
    }
  so (functional_downward _#4 j _#3 Hj Her) as Her'.
  simpsubin Her'.
  exact Her'.
  }
assert (rel (den (iuset stop (iubase (unit_urel stop i)) (semiconst_ne (unit_urel stop i) (iusigma stop (iubase (native_urel A f stop i)) E)))) i triv triv) as H.
2:{
  auto.
  }
cbn.
cut (exists t (Ht : rel (native_urel A f stop i) i t t), rel (den (pi1 E (urelspinj (native_urel A f stop i) i t t Ht))) i triv triv).
  {
  intros (t & Ht & HEt).
  so (urel_closed _#5 Ht) as (Hclt & _).
  assert (rel (unit_urel stop i) i triv triv) as Htriv.
    {
    do2 5 split; auto using star_refl; apply hygiene_auto; cbn; auto.
    }
  exists (ppair t triv), (ppair t triv), Htriv.
  rewrite -> urelsp_index_inj.
  split.
    {
    omega.
    }
  exists t, t, triv, triv, Ht.
  do2 4 split; auto using star_refl.
    {
    prove_hygiene.
    }
  
    {
    prove_hygiene.
    }
  }
cut (exists (x : A), rel (den R) i (subst s m) (next (native_elem (f x)))).
  {
  intros (x & Hmx).
  exists (native_elem (f x)).
  assert (rel (native_urel A f stop i) i (native_elem (f x)) (native_elem (f x))) as Hx.
    {
    do2 3 split; auto; try prove_hygiene.
    exists x.
    auto using star_refl.
    }
  exists Hx.
  invert Hel.
  intros _ _ Hact.
  so (Hact _ _ _ (le_refl _) Hx) as H.
  simpsubin H.
  invert (basic_value_inv _#6 value_equal H).
  clear H.
  intros p q FT Hmp Hnq Hftl' Heq.
  so (interp_fun _#7 Hftl Hftl').
  subst FT.
  clear Hftl'.
  setoid_rewrite <- Heq.
  clear Heq.
  do2 5 split; auto using star_refl.
  2:{
    prove_hygiene.
    }

  2:{
    prove_hygiene.
    }
  exists (next (native_elem (f x))).
  cbn.
  split; auto.
  invert (basic_value_inv _#6 value_fut Hftl).
    {
    intros _ <- <-.
    cbn.
    exists (native_elem (f x)), (native_elem (f x)).
    do2 5 split; auto using star_refl; try prove_hygiene.
    intro H.
    omega.
    }

    {
    intros i' Q Hql <- <-.
    invert (basic_value_inv _#6 (value_nativetp _ _) Hql).
    intros <-.
    exists (native_elem (f x)), (native_elem (f x)).
    do2 5 split; auto using star_refl; try prove_hygiene.
    intros _.
    do2 3 split; auto; try prove_hygiene.
    exists x.
    auto using star_refl.
    }
  }
destruct i as [| i].
  {
  exists a.
  invert (basic_value_inv _#6 value_fut Hftl).
  intros _ <-.
  cbn in Hm.
  decompose Hm.
  intros r t _ _ _ Hsteps _ _.
  exists r, (native_elem (f a)).
  do2 5 split; auto using star_refl; try prove_hygiene.
  intro H.
  omega.
  }
invert (basic_value_inv _#6 value_fut Hftl).
intros Q Hql <-.
invert (basic_value_inv _#6 (value_nativetp _ _) Hql).
intros <-.
cbn in Hm.
decompose Hm.
intros r t _ _ _ Hsteps Hsteps' H.
so (H (Nat.lt_0_succ _)) as Hrt.
clear H.
cbn in Hrt.
decompose Hrt.
intros _ Hclr _ x Hstepsr Hstepst.
exists x.
exists r, (native_elem (f x)).
do2 5 split; auto using star_refl; try prove_hygiene.
intros _.
do2 3 split; auto; try prove_hygiene.
exists x.
split; auto using star_refl.
Qed.
