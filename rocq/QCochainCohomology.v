(** * Cochain Cohomology

    Given a [QTruncatedCochainComplex], this unit defines:

    - [cochain_z0], [cochain_z1] as kernel subspaces;
    - [cochain_b1] as the image subspace of [d^0];
    - [cochain_h0], represented directly by [cochain_z0] (there is no
      degree-minus-one differential in this truncated object, so there
      is no quotient in degree zero);
    - [cochain_h1], represented by the image of the inherited residual
      map for [d^0], restricted to [cochain_z1].

    The selected [H^1] carrier is an embedded representative subspace
    of [C^1], not a literal quotient type. The selected complement may
    depend on the elimination choices baked into the inherited residual
    map; no claim of independence from those choices is made. The
    quotient semantics this representative is intended to carry is
    supplied instead by two theorems below: the representative map's
    kernel on [cochain_z1] is exactly [cochain_b1], and adding a
    coboundary to a cocycle does not change its selected representative.

    This unit does not define cochain-map functoriality, a connecting
    map, Čech data, cellular data, or any claim-relative obstruction. *)

From Coq Require Import QArith.
From Coq Require Import Qcanon.

From LiftDescent Require Import QVector.
From LiftDescent Require Import QLinearMap.
From LiftDescent Require Import QTruncatedCochainComplex.
From LiftDescent Require Import QSubspace.
From LiftDescent Require Import QSubspaceMap.
From LiftDescent Require Import QImageExtension.
From LiftDescent Require Import QLinearFunctional.

Open Scope Qc_scope.

(** ** Part I: Cocycles and coboundaries *)

Definition cochain_z0
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    : QSubspace nC0 :=
  kernel_subspace (tcc_d0 C).

Definition cochain_z1
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    : QSubspace nC1 :=
  kernel_subspace (tcc_d1 C).

Definition cochain_b1
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    : QSubspace nC1 :=
  image_subspace (tcc_d0 C).

(** ** Part II: Degree-zero cohomology *)

Definition cochain_h0
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    : QSubspace nC0 :=
  cochain_z0 C.

(** ** Part III: Degree-one representative map *)

Definition cochain_h1_representative_map
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    : QLinearMapFrom nC1 nC1 (cochain_z1 C) :=
  restrict_domain
    (cochain_z1 C)
    (image_residual_map (tcc_d0 C)).

(** ** Part IV: Degree-one cohomology representative subspace *)

Definition cochain_h1
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    : QSubspace nC1.
Proof.
  refine {|
    subspace_mem := fun h =>
      exists z : QVec nC1,
        subspace_mem (cochain_z1 C) z /\
        from_map (cochain_h1_representative_map C) z = h;
    subspace_zero := _;
    subspace_add := _;
    subspace_scale := _;
  |}.
  - exists (zero_vec nC1).
    split.
    + apply (subspace_zero (cochain_z1 C)).
    + change (lmap (image_residual_map (tcc_d0 C)) (zero_vec nC1) = zero_vec nC1).
      apply lmap_preserves_zero.
  - intros h1 h2 [z1 [Hz1 Heq1]] [z2 [Hz2 Heq2]].
    exists (vadd z1 z2).
    split.
    + apply (subspace_add (cochain_z1 C) z1 z2 Hz1 Hz2).
    + rewrite <- Heq1, <- Heq2.
      apply (from_add (cochain_h1_representative_map C) z1 z2 Hz1 Hz2).
  - intros a h [z [Hz Heq]].
    exists (vscale a z).
    split.
    + apply (subspace_scale (cochain_z1 C) a z Hz).
    + rewrite <- Heq.
      apply (from_scale (cochain_h1_representative_map C) a z Hz).
Defined.

(** ** Part V: Coboundaries are cocycles *)

Theorem cochain_b1_in_z1
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    (b : QVec nC1) :
  subspace_mem (cochain_b1 C) b ->
  subspace_mem (cochain_z1 C) b.
Proof.
  intros [x Hx].
  change (lmap (tcc_d1 C) b = zero_vec nC2).
  rewrite <- Hx.
  apply (tcc_d1_d0_zero C).
Qed.

(** ** Part VI: The representative map preserves cocycles *)

Theorem cochain_h1_representative_map_preserves_z1
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    (z : QVec nC1) :
  subspace_mem (cochain_z1 C) z ->
  subspace_mem
    (cochain_z1 C)
    (from_map (cochain_h1_representative_map C) z).
Proof.
  intro Hz.
  change (subspace_mem (cochain_z1 C)
            (vadd z (vneg (lmap (linear_map_image_projection (tcc_d0 C)) z)))).
  rewrite <- (vscale_neg_1 (lmap (linear_map_image_projection (tcc_d0 C)) z)).
  apply (subspace_add (cochain_z1 C)).
  - exact Hz.
  - apply (subspace_scale (cochain_z1 C)).
    apply (cochain_b1_in_z1 C).
    apply linear_map_image_projection_in_image.
Qed.

(** ** Part VII: The representative map has kernel B1 on Z1 *)

Theorem cochain_h1_representative_map_zero_iff_b1
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    (z : QVec nC1) :
  subspace_mem (cochain_z1 C) z ->
  (from_map (cochain_h1_representative_map C) z
     = zero_vec nC1
   <->
   subspace_mem (cochain_b1 C) z).
Proof.
  intros _.
  exact (image_residual_zero_iff_image (tcc_d0 C) z).
Qed.

(** ** Part VIII: Every cocycle has an H1 representative *)

Theorem cochain_h1_representative_in_h1
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    (z : QVec nC1) :
  subspace_mem (cochain_z1 C) z ->
  subspace_mem
    (cochain_h1 C)
    (from_map (cochain_h1_representative_map C) z).
Proof.
  intro Hz.
  exists z.
  split.
  - exact Hz.
  - reflexivity.
Qed.

(** ** Part IX: Every selected H1 representative is a cocycle *)

Theorem cochain_h1_in_z1
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    (h : QVec nC1) :
  subspace_mem (cochain_h1 C) h ->
  subspace_mem (cochain_z1 C) h.
Proof.
  intros [z [Hz Heq]].
  rewrite <- Heq.
  apply (cochain_h1_representative_map_preserves_z1 C z Hz).
Qed.

(** ** Part X: Adding a coboundary does not change the representative *)

Theorem cochain_h1_representative_add_b1
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2)
    (z b : QVec nC1) :
  subspace_mem (cochain_z1 C) z ->
  subspace_mem (cochain_b1 C) b ->
  from_map
    (cochain_h1_representative_map C)
    (vadd z b)
  =
  from_map
    (cochain_h1_representative_map C)
    z.
Proof.
  intros Hz Hb.
  pose proof (cochain_b1_in_z1 C b Hb) as Hb_z1.
  rewrite (from_add (cochain_h1_representative_map C) z b Hz Hb_z1).
  pose proof (image_residual_on_image (tcc_d0 C) b Hb
    : from_map (cochain_h1_representative_map C) b = zero_vec nC1) as Hbzero.
  rewrite Hbzero.
  apply vadd_0_r.
Qed.

(** ** Part XI: Probes *)

Section CompileTimeProbes.

  Context
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2).

  Example cochain_z0_type_probe :
    QSubspace nC0 :=
    cochain_z0 C.

  Example cochain_z1_type_probe :
    QSubspace nC1 :=
    cochain_z1 C.

  Example cochain_b1_type_probe :
    QSubspace nC1 :=
    cochain_b1 C.

  Example cochain_h0_type_probe :
    QSubspace nC0 :=
    cochain_h0 C.

  Example cochain_h1_representative_map_type_probe :
    QLinearMapFrom nC1 nC1 (cochain_z1 C) :=
    cochain_h1_representative_map C.

  Example cochain_h1_type_probe :
    QSubspace nC1 :=
    cochain_h1 C.

End CompileTimeProbes.
