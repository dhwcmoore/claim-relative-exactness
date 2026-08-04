(** * Truncated Cochain Complex

    This unit represents only degrees 0, 1, and 2. It stores two
    rational linear coboundary maps

    [
    C^0 \xrightarrow{d^0} C^1 \xrightarrow{d^1} C^2
    ]

    and requires the pointwise law [d^1(d^0 x) = 0].

    It does not yet define cochains as elements under new names. It
    does not define kernels, images, cocycles, coboundaries, or
    cohomology. It does not define morphisms of cochain complexes. It
    does not introduce Čech or cellular-sheaf data. It does not
    establish CR1 or any later claim-relative theorem.

    The object is an algebraic core to which those later constructions
    will be adapted. *)

From LiftDescent Require Import QVector.
From LiftDescent Require Import QLinearMap.

Open Scope Qc_scope.

(** ** The truncated cochain complex *)

Record QTruncatedCochainComplex
    (nC0 nC1 nC2 : nat)
    : Type := mkQTruncatedCochainComplex {

  tcc_d0 :
    QLinearMap nC0 nC1;

  tcc_d1 :
    QLinearMap nC1 nC2;

  tcc_d1_d0_zero :
    forall x : QVec nC0,
      lmap tcc_d1 (lmap tcc_d0 x) = zero_vec nC2
}.

Arguments tcc_d0 {nC0 nC1 nC2}.
Arguments tcc_d1 {nC0 nC1 nC2}.
Arguments tcc_d1_d0_zero {nC0 nC1 nC2}.

(** ** Compile-time probes *)

Section CompileTimeProbes.

  Context
    {nC0 nC1 nC2 : nat}
    (C : QTruncatedCochainComplex nC0 nC1 nC2).

  Example tcc_d0_type_probe :
    QLinearMap nC0 nC1 :=
    tcc_d0 C.

  Example tcc_d1_type_probe :
    QLinearMap nC1 nC2 :=
    tcc_d1 C.

  Example tcc_zero_composite_probe
      (x : QVec nC0) :
    lmap (tcc_d1 C) (lmap (tcc_d0 C) x) = zero_vec nC2.
  Proof.
    apply tcc_d1_d0_zero.
  Qed.

End CompileTimeProbes.
