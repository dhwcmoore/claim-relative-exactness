(** * Degreewise Short Exact Cochain Systems

    A [QShortExactCochainSystem K U I] packages a degreewise short
    exact sequence of truncated cochain complexes

    [
    0 \to K^\bullet \xrightarrow{i} U^\bullet \xrightarrow{p} I^\bullet \to 0
    ]

    as a [QTruncatedCochainMap] inclusion [i], a [QTruncatedCochainMap]
    projection [p], and three degreewise [short_exact_lmaps] witnesses.
    The three complexes [K], [U], [I] may have different dimensions in
    every degree; nothing here assumes [nK0 = nU0] and so on.

    Exactness is entirely degreewise: [exact_lmaps i p] identifies the
    kernel of [p] with the image of [i] at a single pair of ambient
    vector spaces, and [short_exact_lmaps i p] additionally requires
    [i] injective and [p] surjective at that pair. Since the kernel of
    [p] equals the image of [i], every composite [p (i k)] is
    automatically zero — this is proved once, generically, rather than
    per degree.

    No splitting, section, retraction, or selected preimage is part of
    this structure; [i] and [p] are ordinary [QLinearMap]s with no
    chosen inverse data. This unit does not construct a connecting map,
    prove any cohomology exactness theorem, or define identity or
    composition of cochain maps. *)

From Coq Require Import QArith.
From Coq Require Import Qcanon.

From LiftDescent Require Import QVector.
From LiftDescent Require Import QLinearMap.
From LiftDescent Require Import QTruncatedCochainComplex.
From LiftDescent Require Import QCochainMap.

Open Scope Qc_scope.

(** ** Part I: Basic properties of ordinary linear maps *)

Definition injective_lmap
    {n m : nat}
    (F : QLinearMap n m)
    : Prop :=
  forall x y : QVec n,
    lmap F x = lmap F y ->
    x = y.

Definition surjective_lmap
    {n m : nat}
    (F : QLinearMap n m)
    : Prop :=
  forall y : QVec m,
    exists x : QVec n,
      lmap F x = y.

Definition exact_lmaps
    {nK nU nI : nat}
    (i : QLinearMap nK nU)
    (p : QLinearMap nU nI)
    : Prop :=
  forall u : QVec nU,
    lmap p u = zero_vec nI
    <->
    exists k : QVec nK,
      lmap i k = u.

Definition short_exact_lmaps
    {nK nU nI : nat}
    (i : QLinearMap nK nU)
    (p : QLinearMap nU nI)
    : Prop :=
  injective_lmap i
  /\
  exact_lmaps i p
  /\
  surjective_lmap p.

(** ** Part II: The central record *)

Record QShortExactCochainSystem
    {nK0 nK1 nK2
     nU0 nU1 nU2
     nI0 nI1 nI2 : nat}
    (K : QTruncatedCochainComplex nK0 nK1 nK2)
    (U : QTruncatedCochainComplex nU0 nU1 nU2)
    (I : QTruncatedCochainComplex nI0 nI1 nI2)
    : Type := mkQShortExactCochainSystem {

  secs_inclusion :
    QTruncatedCochainMap K U;

  secs_projection :
    QTruncatedCochainMap U I;

  secs_exact_degree0 :
    short_exact_lmaps
      (tcm_f0 secs_inclusion)
      (tcm_f0 secs_projection);

  secs_exact_degree1 :
    short_exact_lmaps
      (tcm_f1 secs_inclusion)
      (tcm_f1 secs_projection);

  secs_exact_degree2 :
    short_exact_lmaps
      (tcm_f2 secs_inclusion)
      (tcm_f2 secs_projection)
}.

Arguments secs_inclusion
  {nK0 nK1 nK2
   nU0 nU1 nU2
   nI0 nI1 nI2
   K U I}.

Arguments secs_projection
  {nK0 nK1 nK2
   nU0 nU1 nU2
   nI0 nI1 nI2
   K U I}.

Arguments secs_exact_degree0
  {nK0 nK1 nK2
   nU0 nU1 nU2
   nI0 nI1 nI2
   K U I}.

Arguments secs_exact_degree1
  {nK0 nK1 nK2
   nU0 nU1 nU2
   nI0 nI1 nI2
   K U I}.

Arguments secs_exact_degree2
  {nK0 nK1 nK2
   nU0 nU1 nU2
   nI0 nI1 nI2
   K U I}.

(** ** Part III: Exactness implies zero composite *)

Theorem exact_lmaps_composite_zero
    {nK nU nI : nat}
    (i : QLinearMap nK nU)
    (p : QLinearMap nU nI)
    (H : exact_lmaps i p)
    (k : QVec nK) :
  lmap p (lmap i k) = zero_vec nI.
Proof.
  apply (H (lmap i k)).
  exists k.
  reflexivity.
Qed.

(** ** Part IV: Kernel elements have preimages *)

Theorem exact_lmaps_kernel_preimage
    {nK nU nI : nat}
    (i : QLinearMap nK nU)
    (p : QLinearMap nU nI)
    (H : exact_lmaps i p)
    (u : QVec nU) :
  lmap p u = zero_vec nI ->
  exists k : QVec nK,
    lmap i k = u.
Proof.
  intro Hu.
  apply (H u).
  exact Hu.
Qed.

(** ** Part V: Short-exact component projections *)

Theorem short_exact_lmaps_injective
    {nK nU nI : nat}
    (i : QLinearMap nK nU)
    (p : QLinearMap nU nI)
    (H : short_exact_lmaps i p) :
  injective_lmap i.
Proof.
  destruct H as [Hi _].
  exact Hi.
Qed.

Theorem short_exact_lmaps_exact
    {nK nU nI : nat}
    (i : QLinearMap nK nU)
    (p : QLinearMap nU nI)
    (H : short_exact_lmaps i p) :
  exact_lmaps i p.
Proof.
  destruct H as [_ [He _]].
  exact He.
Qed.

Theorem short_exact_lmaps_surjective
    {nK nU nI : nat}
    (i : QLinearMap nK nU)
    (p : QLinearMap nU nI)
    (H : short_exact_lmaps i p) :
  surjective_lmap p.
Proof.
  destruct H as [_ [_ Hs]].
  exact Hs.
Qed.

(** ** Part VI: Short-exact operational consequences *)

Theorem short_exact_lmaps_composite_zero
    {nK nU nI : nat}
    (i : QLinearMap nK nU)
    (p : QLinearMap nU nI)
    (H : short_exact_lmaps i p)
    (k : QVec nK) :
  lmap p (lmap i k) = zero_vec nI.
Proof.
  apply (exact_lmaps_composite_zero i p (short_exact_lmaps_exact i p H) k).
Qed.

Theorem short_exact_lmaps_kernel_preimage
    {nK nU nI : nat}
    (i : QLinearMap nK nU)
    (p : QLinearMap nU nI)
    (H : short_exact_lmaps i p)
    (u : QVec nU) :
  lmap p u = zero_vec nI ->
  exists k : QVec nK,
    lmap i k = u.
Proof.
  apply (exact_lmaps_kernel_preimage i p (short_exact_lmaps_exact i p H) u).
Qed.

(** ** Part VII: Probes *)

Section CompileTimeProbes.

  Context
    {nK0 nK1 nK2
     nU0 nU1 nU2
     nI0 nI1 nI2 : nat}
    (K : QTruncatedCochainComplex nK0 nK1 nK2)
    (U : QTruncatedCochainComplex nU0 nU1 nU2)
    (I : QTruncatedCochainComplex nI0 nI1 nI2)
    (S : QShortExactCochainSystem K U I).

  Example injective_lmap_type_probe : Prop :=
    injective_lmap
      (tcm_f0 (secs_inclusion S)).

  Example surjective_lmap_type_probe : Prop :=
    surjective_lmap
      (tcm_f0 (secs_projection S)).

  Example exact_lmaps_type_probe : Prop :=
    exact_lmaps
      (tcm_f0 (secs_inclusion S))
      (tcm_f0 (secs_projection S)).

  Example short_exact_lmaps_type_probe : Prop :=
    short_exact_lmaps
      (tcm_f0 (secs_inclusion S))
      (tcm_f0 (secs_projection S)).

  Example secs_inclusion_type_probe :
    QTruncatedCochainMap K U :=
    secs_inclusion S.

  Example secs_projection_type_probe :
    QTruncatedCochainMap U I :=
    secs_projection S.

  Example secs_exact_degree0_probe :
    short_exact_lmaps
      (tcm_f0 (secs_inclusion S))
      (tcm_f0 (secs_projection S)) :=
    secs_exact_degree0 S.

  Example secs_exact_degree1_probe :
    short_exact_lmaps
      (tcm_f1 (secs_inclusion S))
      (tcm_f1 (secs_projection S)) :=
    secs_exact_degree1 S.

  Example secs_exact_degree2_probe :
    short_exact_lmaps
      (tcm_f2 (secs_inclusion S))
      (tcm_f2 (secs_projection S)) :=
    secs_exact_degree2 S.

End CompileTimeProbes.
