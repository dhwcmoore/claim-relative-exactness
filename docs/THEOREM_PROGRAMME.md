# Theorem Programme

This document lists proposed results. Except where explicitly marked as inherited, these are research targets, not established theorems.

## Inherited finite base

The copied Rocq development already establishes the finite rational theorem ladder R0-R12 of `lift-descent-exactness`.

The inherited results include:

- affine repair and claim fibres;
- descent exact sequence;
- separator and gauge witness completeness;
- operational verdict and four-sector profile;
- canonical exact value;
- universal exact quotient;
- isomorphic transport;
- noninvertible preservation and reflection;
- ROC and PCE correspondences.

## New theorem ladder

### CR0. Finite exactification reflection

Repackage the inherited universal exact quotient as a functorial exactification construction for claims over a fixed presentation.

Fix a presentation `D:U\to V`. Define a category whose:

- objects are claims `L:U\to W`;
- morphisms from `L:U\to W` to `L':U\to W'` are linear maps `c:W\to W'` satisfying `cL=L'`;
- exact objects satisfy `L(\ker D)=0`.

Target statement:

```math
\operatorname{Ex}_D(L)=\pi_L\circ L:U\to W/L(\ker D)
```

is left adjoint to the inclusion of exact claims, i.e. a reflector into the full subcategory of exact objects.

This theorem may be mathematically standard. Its role is to expose the categorical structure needed by the later sheaf construction.

### CR1. Local-lift cocycle theorem

Given a locally realisable residue and a selected family of local lifts, prove that overlap differences lie in the kernel object and satisfy the degree-one cocycle condition.

Prove that changing the selected local lifts changes the cocycle by a coboundary.

### CR2. Global-lift obstruction theorem

Define the state obstruction class

```math
\alpha_D(r)\in H^1(X,\mathcal K).
```

Prove:

```math
\alpha_D(r)=0
```

if and only if the local lifts can be adjusted to glue into a global repair.

### CR3. Canonical quotient-claim theorem

Define

```math
\mathcal A=\operatorname{im}(L|_{\mathcal K}),
\qquad
\mathcal Q=\mathcal W/\mathcal A.
```

Prove that every locally realisable residue determines a canonical section

```math
q_r\in H^0(X,\mathcal Q)
```

independent of local-lift choices, even when no global state exists.

### CR4. Claim-visibility naturality theorem

Define

```math
\beta_L(r)=\partial_L(q_r)\in H^1(X,\mathcal A).
```

Prove the comparison identity

```math
\beta_L(r)
=
H^1(\bar\lambda)(\alpha_D(r)).
```

This identity is expected to follow from naturality of connecting homomorphisms. The project must not present the naturality principle itself as a new discovery.

### CR5. Strict claim representability theorem

Prove that `q_r` has a global representative in `H^0(X,\mathcal W)` if and only if

```math
\beta_L(r)=0.
```

Characterise the set of representatives, when inhabited, as a torsor or affine space under the appropriate global ambiguity group.

### CR6. Universal versus relative exactness theorem

Prove:

```math
\lambda=0
\Longrightarrow
\beta_L(r)=0
```

for every locally realisable residue.

Construct explicit counterexamples to the converse:

```math
\lambda\neq0,
\qquad
\alpha_D(r)\neq0,
\qquad
\beta_L(r)=0.
```

This is the key sector in which no global state exists but the actual state obstruction is invisible to the claim.

### CR7. Claim-relative classification theorem

The core classification assumes local realisability: its input is a residue

```math
r\in H^0(X,\mathcal I)
```

already known to factor through the image sheaf. Construct an exhaustive and exclusive classification of such residues separating at least:

1. global repairability;
2. globally obstructed but claim-invisible residue;
3. globally obstructed and claim-visible residue;
4. universally descending claim;
5. residue-relatively exact but not universally descending claim;
6. strict claim representability;
7. uniqueness or residual ambiguity of strict representatives.

The classification should not collapse distinct state and claim failures into one verdict.

An extended classification may prepend a prior local-realisability gate whose input is the wider

```math
r\in H^0(X,\mathcal V)
```

asking whether `r` factors through `\mathcal I` before the claim-relative theory above ever applies. This mirrors the architecture already used in PCE, where admissibility is kept outside the internal linear verdict rather than forced into it (see the inherited `rocq/QAdmissibilityGate.v`).

### CR8. Finite witness soundness and completeness

For a finite rational Čech or cellular model (instantiating the cochain core of `MATHEMATICAL_TARGET.md` Section 6), define explicit certificate forms for:

- a global repair;
- a nontrivial state obstruction: a cocycle `z \in Z^1(\mathcal K)` (i.e. `d^1_{\mathcal K}(z) = 0`) together with a separator `y : C^1(\mathcal K) \to \mathbb Q` such that `y \circ d^0_{\mathcal K} = 0` and `y(z) \neq 0`;
- a state-obstruction trivialisation: `t \in C^0(\mathcal K)` with `d^0_{\mathcal K}(t) = z`;
- a claim-invisibility witness: for the pushed cocycle `\bar\lambda_1(z) \in C^1(\mathcal A)`, a witness `a \in C^0(\mathcal A)` with `d^0_{\mathcal A}(a) = \bar\lambda_1(z)`, certifying `\alpha_D(r) \neq 0` but `\beta_L(r) = 0` (likely one of the project's most important concrete certificates);
- a claim-visible obstruction witness: a separator `s : C^1(\mathcal A) \to \mathbb Q` such that `s \circ d^0_{\mathcal A} = 0` and `s(\bar\lambda_1(z)) \neq 0`, certifying `\beta_L(r) \neq 0`;
- a canonical quotient claim;
- a strict claim representative;
- nonuniqueness of representatives.

Prove soundness and completeness relative to the finite model. The state-obstruction and claim-visibility forms should reuse the inherited separator-witness machinery (`rocq/QSeparatorWitness.v`) rather than a new construction.

### CR9. Presentation transport theorem

Define morphisms of distributed presentations and prove transport under isomorphism.

For noninvertible transformations, separate preservation from reflection for:

- local realisability;
- global realisability;
- state obstruction nontriviality;
- universal descent;
- relative exactness;
- strict claim representability;
- quotient-claim equality.

### CR10. Exactification and base-change theorem

Determine conditions under which claim exactification commutes with restriction, pullback, pushforward, or change of presentation.

Record counterexamples where the expected compatibility fails.

### CR11. Persistent claim-relative obstruction

Future target only.

For a filtered family of presentations, study the persistence of the distinguished state and claim obstruction classes. Any novelty claim must go beyond the established persistence of kernels, images, and cokernels.

## Phase plan

### Phase 0: foundation and inheritance

- copy finite theory;
- record exact provenance;
- state target and non-claims;
- delimit occupied literature;
- approve the initial representation.

### Phase 1: finite rational cochain systems

#### Unit 1: truncated cochain complexes

Define a finite rational cochain system `C^0 --d^0--> C^1 --d^1--> C^2` with proof of `d^1 d^0 = 0`.

#### Unit 2: cocycles, coboundaries, and cohomology

Define `Z^0`, `Z^1`, `B^1`, `H^0`, `H^1`. The quotient representation should initially reuse the existing image-residual or exact-quotient machinery rather than introducing an unrelated quotient implementation.

#### Unit 3: maps of cochain systems

Define degreewise linear maps commuting with both coboundaries. Prove induced maps on `H^0` and `H^1`.

#### Unit 4: short exact cochain systems

Define degreewise short exact sequences and construct the explicit connecting map `\partial : H^0(\mathcal I) \to H^1(\mathcal K)`.

#### Unit 5: connecting-map exactness

Prove `\partial(r) = 0` if and only if `r` has a global degree-zero lift. This is the cochain-level form of CR2.

#### Unit 6: finite cohomology witnesses

For a cocycle `z \in Z^1`, prove that nontriviality of its class can be certified by a functional `y : C^1 \to \mathbb Q` satisfying `y \circ d^0 = 0` and `y(z) \neq 0`, reusing the separator machinery from the inherited repository. A triviality certificate is a cochain `t \in C^0` satisfying `d^0(t) = z`. These give the exact producer-checker boundary needed later.

### Phase 2: distributed linear presentations

- local vector spaces and restrictions;
- compatible local presentation maps;
- kernel and image systems;
- global and local sections.

### Phase 3: state obstruction

- local-lift differences;
- obstruction class;
- global-lift criterion;
- constructive witnesses.

### Phase 4: claim quotient and visibility

- ambiguity image;
- quotient claim;
- claim-visible obstruction;
- naturality and representability.

### Phase 5: classification

- universal versus relative exactness;
- complete sector classification;
- canonical and strict claim values;
- separating examples.

### Phase 6: presentation morphisms

- isomorphic transport;
- noninvertible preservation and reflection;
- exactification compatibility.

### Phase 7: formal correspondence and demonstrator

- correspondence with the inherited finite theory;
- proof-carrying certificate schema;
- finite regional example;
- tamper and mismatch rejection.
