(** * Cochain Maps and Induced Cohomology Maps

    A [QTruncatedCochainMap C D] is a degreewise rational linear map
    [F^0, F^1, F^2] between the graded pieces of two truncated cochain
    complexes, satisfying the two commuting-square equations pointwise:

    [
    d_D^0 F^0 = F^1 d_C^0,
    \qquad
    d_D^1 F^1 = F^2 d_C^1.
    ]

    This unit proves that [F] carries cocycles to cocycles and
    coboundaries to coboundaries in each relevant degree, and
    constructs the induced maps on the selected [H^0] and [H^1]
    representations of [QCochainCohomology].

    The induced [H^1] map is not simply [F^1]. Because [H^1] is
    represented by a residual-selected embedded subspace rather than a
    literal quotient carrier, the induced map must apply the target
    complex's own residual selection to the image under [F^1]:

    [
    H^1(F)(h) = R_{d_D^0}(F^1(h)).
    ]

    The bridge theorem [cochain_h1_representative_decomposition] and
    the two quotient-compatibility theorems
    ([cochain_map_h1_respects_b1], [cochain_map_h1_on_representative])
    together confirm that this constructed map agrees with the ordinary
    quotient-induced map [H^1(F)([z]) = [F^1 z]], without asserting
    literal quotient-class equality, since no quotient-class carrier
    exists in this representation.

    This unit does not define identity or composition of cochain maps,
    cochain-map category laws, cochain isomorphisms, induced [H^2]
    maps, short exact cochain complexes, connecting homomorphisms, long
    exact sequences, Čech or cellular adapters, or any claim-relative
    obstruction. *)

From Coq Require Import QArith.
From Coq Require Import Qcanon.

From LiftDescent Require Import QVector.
From LiftDescent Require Import QLinearMap.
From LiftDescent Require Import QTruncatedCochainComplex.
From LiftDescent Require Import QSubspace.
From LiftDescent Require Import QSubspaceMap.
From LiftDescent Require Import QImageExtension.
From LiftDescent Require Import QLinearFunctional.
From LiftDescent Require Import QCochainCohomology.

Open Scope Qc_scope.

(** ** Part I: The central record *)

Record QTruncatedCochainMap
    {nC0 nC1 nC2 nD0 nD1 nD2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    (D : QTruncatedCochainComplex nD0 nD1 nD2)
    : Type := mkQTruncatedCochainMap {

  tcm_f0 :
    QLinearMap nC0 nD0;

  tcm_f1 :
    QLinearMap nC1 nD1;

  tcm_f2 :
    QLinearMap nC2 nD2;

  tcm_d0_commutes :
    forall x : QVec nC0,
      lmap (tcc_d0 D) (lmap tcm_f0 x)
      =
      lmap tcm_f1 (lmap (tcc_d0 C) x);

  tcm_d1_commutes :
    forall z : QVec nC1,
      lmap (tcc_d1 D) (lmap tcm_f1 z)
      =
      lmap tcm_f2 (lmap (tcc_d1 C) z)
}.

Arguments tcm_f0
  {nC0 nC1 nC2 nD0 nD1 nD2 C D}.

Arguments tcm_f1
  {nC0 nC1 nC2 nD0 nD1 nD2 C D}.

Arguments tcm_f2
  {nC0 nC1 nC2 nD0 nD1 nD2 C D}.

Arguments tcm_d0_commutes
  {nC0 nC1 nC2 nD0 nD1 nD2 C D}.

Arguments tcm_d1_commutes
  {nC0 nC1 nC2 nD0 nD1 nD2 C D}.

(** ** Part II: Preservation of cocycles and coboundaries *)

Theorem cochain_map_preserves_z0
    {nC0 nC1 nC2 nD0 nD1 nD2 : nat}
    {C : QTruncatedCochainComplex nC0 nC1 nC2}
    {D : QTruncatedCochainComplex nD0 nD1 nD2}
    (F : QTruncatedCochainMap C D)
    (x : QVec nC0) :
  subspace_mem (cochain_z0 C) x ->
  subspace_mem
    (cochain_z0 D)
    (lmap (tcm_f0 F) x).
Proof.
  intro Hx.
  change (lmap (tcc_d0 C) x = zero_vec nC1) in Hx.
  change (lmap (tcc_d0 D) (lmap (tcm_f0 F) x) = zero_vec nD1).
  rewrite (tcm_d0_commutes F x).
  rewrite Hx.
  apply lmap_preserves_zero.
Qed.

Theorem cochain_map_preserves_z1
    {nC0 nC1 nC2 nD0 nD1 nD2 : nat}
    {C : QTruncatedCochainComplex nC0 nC1 nC2}
    {D : QTruncatedCochainComplex nD0 nD1 nD2}
    (F : QTruncatedCochainMap C D)
    (z : QVec nC1) :
  subspace_mem (cochain_z1 C) z ->
  subspace_mem
    (cochain_z1 D)
    (lmap (tcm_f1 F) z).
Proof.
  intro Hz.
  change (lmap (tcc_d1 C) z = zero_vec nC2) in Hz.
  change (lmap (tcc_d1 D) (lmap (tcm_f1 F) z) = zero_vec nD2).
  rewrite (tcm_d1_commutes F z).
  rewrite Hz.
  apply lmap_preserves_zero.
Qed.

Theorem cochain_map_preserves_b1
    {nC0 nC1 nC2 nD0 nD1 nD2 : nat}
    {C : QTruncatedCochainComplex nC0 nC1 nC2}
    {D : QTruncatedCochainComplex nD0 nD1 nD2}
    (F : QTruncatedCochainMap C D)
    (b : QVec nC1) :
  subspace_mem (cochain_b1 C) b ->
  subspace_mem
    (cochain_b1 D)
    (lmap (tcm_f1 F) b).
Proof.
  intros [x Hx].
  exists (lmap (tcm_f0 F) x).
  rewrite (tcm_d0_commutes F x).
  rewrite Hx.
  reflexivity.
Qed.

(** ** Part III: Representative decomposition bridge *)

Theorem cochain_h1_representative_decomposition
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    (z : QVec nC1) :
  subspace_mem (cochain_z1 C) z ->
  exists b : QVec nC1,
    subspace_mem (cochain_b1 C) b
    /\
    vadd
      (from_map (cochain_h1_representative_map C) z)
      b
    =
    z.
Proof.
  intros _.
  exists (lmap (linear_map_image_projection (tcc_d0 C)) z).
  split.
  - apply linear_map_image_projection_in_image.
  - change (vadd (vadd z (vneg (lmap (linear_map_image_projection (tcc_d0 C)) z)))
                 (lmap (linear_map_image_projection (tcc_d0 C)) z)
            = z).
    rewrite (vadd_assoc z
               (vneg (lmap (linear_map_image_projection (tcc_d0 C)) z))
               (lmap (linear_map_image_projection (tcc_d0 C)) z)).
    rewrite (vadd_opp_l (lmap (linear_map_image_projection (tcc_d0 C)) z)).
    apply vadd_0_r.
Qed.

(** ** Part IV: Induced H0 map *)

Definition cochain_map_h0
    {nC0 nC1 nC2 nD0 nD1 nD2 : nat}
    {C : QTruncatedCochainComplex nC0 nC1 nC2}
    {D : QTruncatedCochainComplex nD0 nD1 nD2}
    (F : QTruncatedCochainMap C D)
    : QLinearMapFrom nC0 nD0 (cochain_h0 C) :=
  restrict_domain
    (cochain_h0 C)
    (tcm_f0 F).

Theorem cochain_map_h0_into_h0
    {nC0 nC1 nC2 nD0 nD1 nD2 : nat}
    {C : QTruncatedCochainComplex nC0 nC1 nC2}
    {D : QTruncatedCochainComplex nD0 nD1 nD2}
    (F : QTruncatedCochainMap C D)
    (x : QVec nC0) :
  subspace_mem (cochain_h0 C) x ->
  subspace_mem
    (cochain_h0 D)
    (from_map (cochain_map_h0 F) x).
Proof.
  intro Hx.
  change (subspace_mem (cochain_z0 D) (lmap (tcm_f0 F) x)).
  apply (cochain_map_preserves_z0 F x).
  exact Hx.
Qed.

(** ** Part V: Induced H1 map *)

Definition cochain_map_h1
    {nC0 nC1 nC2 nD0 nD1 nD2 : nat}
    {C : QTruncatedCochainComplex nC0 nC1 nC2}
    {D : QTruncatedCochainComplex nD0 nD1 nD2}
    (F : QTruncatedCochainMap C D)
    : QLinearMapFrom nC1 nD1 (cochain_h1 C).
Proof.
  refine {|
    from_map := fun h =>
      from_map
        (cochain_h1_representative_map D)
        (lmap (tcm_f1 F) h);
    from_add := _;
    from_scale := _;
  |}.
  - intros h1 h2 Hh1 Hh2.
    pose proof (cochain_h1_in_z1 C h1 Hh1) as Hz1.
    pose proof (cochain_h1_in_z1 C h2 Hh2) as Hz2.
    rewrite (lmap_add (tcm_f1 F) h1 h2).
    exact (from_add (cochain_h1_representative_map D)
             (lmap (tcm_f1 F) h1) (lmap (tcm_f1 F) h2)
             (cochain_map_preserves_z1 F h1 Hz1)
             (cochain_map_preserves_z1 F h2 Hz2)).
  - intros a h Hh.
    pose proof (cochain_h1_in_z1 C h Hh) as Hz.
    rewrite (lmap_scale (tcm_f1 F) a h).
    exact (from_scale (cochain_h1_representative_map D)
             a (lmap (tcm_f1 F) h)
             (cochain_map_preserves_z1 F h Hz)).
Defined.

Theorem cochain_map_h1_into_h1
    {nC0 nC1 nC2 nD0 nD1 nD2 : nat}
    {C : QTruncatedCochainComplex nC0 nC1 nC2}
    {D : QTruncatedCochainComplex nD0 nD1 nD2}
    (F : QTruncatedCochainMap C D)
    (h : QVec nC1) :
  subspace_mem (cochain_h1 C) h ->
  subspace_mem
    (cochain_h1 D)
    (from_map (cochain_map_h1 F) h).
Proof.
  intro Hh.
  pose proof (cochain_h1_in_z1 C h Hh) as Hz.
  change (subspace_mem (cochain_h1 D)
            (from_map (cochain_h1_representative_map D) (lmap (tcm_f1 F) h))).
  apply (cochain_h1_representative_in_h1 D).
  apply (cochain_map_preserves_z1 F h Hz).
Qed.

(** ** Part VI: Quotient compatibility *)

Theorem cochain_map_h1_respects_b1
    {nC0 nC1 nC2 nD0 nD1 nD2 : nat}
    {C : QTruncatedCochainComplex nC0 nC1 nC2}
    {D : QTruncatedCochainComplex nD0 nD1 nD2}
    (F : QTruncatedCochainMap C D)
    (z b : QVec nC1) :
  subspace_mem (cochain_z1 C) z ->
  subspace_mem (cochain_b1 C) b ->
  from_map
    (cochain_h1_representative_map D)
    (lmap (tcm_f1 F) (vadd z b))
  =
  from_map
    (cochain_h1_representative_map D)
    (lmap (tcm_f1 F) z).
Proof.
  intros Hz Hb.
  rewrite (lmap_add (tcm_f1 F) z b).
  apply (cochain_h1_representative_add_b1 D).
  - apply (cochain_map_preserves_z1 F z Hz).
  - apply (cochain_map_preserves_b1 F b Hb).
Qed.

Theorem cochain_map_h1_on_representative
    {nC0 nC1 nC2 nD0 nD1 nD2 : nat}
    {C : QTruncatedCochainComplex nC0 nC1 nC2}
    {D : QTruncatedCochainComplex nD0 nD1 nD2}
    (F : QTruncatedCochainMap C D)
    (z : QVec nC1) :
  subspace_mem (cochain_z1 C) z ->
  from_map
    (cochain_map_h1 F)
    (from_map (cochain_h1_representative_map C) z)
  =
  from_map
    (cochain_h1_representative_map D)
    (lmap (tcm_f1 F) z).
Proof.
  intro Hz.
  destruct (cochain_h1_representative_decomposition C z Hz) as [b [Hb Hdecomp]].
  pose proof (cochain_h1_representative_map_preserves_z1 C z Hz) as Hzrep.
  pose proof (cochain_map_h1_respects_b1 F
                (from_map (cochain_h1_representative_map C) z) b Hzrep Hb) as Hkey.
  rewrite Hdecomp in Hkey.
  change (from_map (cochain_h1_representative_map D)
            (lmap (tcm_f1 F) (from_map (cochain_h1_representative_map C) z))
          = from_map (cochain_h1_representative_map D) (lmap (tcm_f1 F) z)).
  symmetry.
  exact Hkey.
Qed.

(** ** Part VII: Probes *)

Section CompileTimeProbes.

  Context
    {nC0 nC1 nC2 nD0 nD1 nD2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    (D : QTruncatedCochainComplex nD0 nD1 nD2)
    (F : QTruncatedCochainMap C D).

  Example tcm_f0_type_probe :
    QLinearMap nC0 nD0 :=
    tcm_f0 F.

  Example tcm_f1_type_probe :
    QLinearMap nC1 nD1 :=
    tcm_f1 F.

  Example tcm_f2_type_probe :
    QLinearMap nC2 nD2 :=
    tcm_f2 F.

  Example tcm_d0_commutes_probe
      (x : QVec nC0) :
    lmap (tcc_d0 D) (lmap (tcm_f0 F) x)
    =
    lmap (tcm_f1 F) (lmap (tcc_d0 C) x).
  Proof.
    apply tcm_d0_commutes.
  Qed.

  Example tcm_d1_commutes_probe
      (z : QVec nC1) :
    lmap (tcc_d1 D) (lmap (tcm_f1 F) z)
    =
    lmap (tcm_f2 F) (lmap (tcc_d1 C) z).
  Proof.
    apply tcm_d1_commutes.
  Qed.

  Example cochain_map_h0_type_probe :
    QLinearMapFrom nC0 nD0 (cochain_h0 C) :=
    cochain_map_h0 F.

  Example cochain_map_h1_type_probe :
    QLinearMapFrom nC1 nD1 (cochain_h1 C) :=
    cochain_map_h1 F.

End CompileTimeProbes.
