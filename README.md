# Claim-Relative Exactness

`claim-relative-exactness` develops a local-to-global theory of what a nominated claim can determine when compatible local states need not assemble into a global state.

The project begins from the completed finite rational theory in [`lift-descent-exactness`](https://github.com/dhwcmoore/lift-descent-exactness), copied from public `main` at commit:

```text
2895ce50f0f9b3c85a348e4883efc0d911516fe8
```

The inherited Rocq development supplies the finite linear base:

- lifting obstruction for a residue;
- claim descent through a presentation;
- separator and gauge witnesses;
- exactness profiles and operational verdicts;
- canonical exact values;
- a universal exact quotient;
- invertible transport and noninvertible preservation/reflection;
- ROC and PCE instantiations.

The new project asks what survives when the presentation is distributed over regions and local repairs exist without a global repair.

## Foundational question

Let

```math
0 \longrightarrow \mathcal K
\longrightarrow \mathcal U
\xrightarrow{D} \mathcal I
\longrightarrow 0
```

be an exact sequence of sheaves, cellular sheaves, or an explicitly finite equivalent structure over a space or region system. Let

```math
L:\mathcal U\longrightarrow\mathcal W
```

be a nominated claim map, and let

```math
r\in H^0(X,\mathcal I)
```

be a locally realisable residue.

The state-lifting obstruction is

```math
\alpha_D(r)=\partial_D(r)\in H^1(X,\mathcal K).
```

A nonzero class means that local repairs cannot be adjusted into one global repair.

Restrict the claim to the kernel:

```math
\lambda=L|_{\mathcal K}:\mathcal K\longrightarrow\mathcal W.
```

Let

```math
\mathcal A=\operatorname{im}\lambda,
\qquad
\mathcal Q=\mathcal W/\mathcal A,
```

and let

```math
\bar\lambda:\mathcal K\twoheadrightarrow\mathcal A
```

be the image factor of `\lambda`.

The quotient claim annihilates local repair ambiguity and induces

```math
\overline L:\mathcal I\longrightarrow\mathcal Q.
```

Hence the residue has a canonical quotient claim

```math
q_r=\overline L(r)\in H^0(X,\mathcal Q)
```

even when no global state exists.

The claim-visible part of the state obstruction is expected to satisfy

```math
\beta_L(r)
=
\partial_{\mathcal A}(q_r)
=
H^1(\bar\lambda)(\alpha_D(r)).
```

The naturality identity itself is standard homological algebra. The intended contribution is the theory organised around it:

- global state realisability;
- universal claim descent;
- residue-relative claim exactness;
- globally obstructed but claim-invisible cases;
- canonical quotient claims without global states;
- constructive finite witnesses;
- preservation and reflection under presentation morphisms;
- a machine-checked finite cellular implementation.

## Status

**Phase 0 only.**

The inherited finite rational Rocq files are present and unchanged. No new local-to-global theorem is yet claimed to be proved. The current work is a foundation and research-programme draft awaiting review before any founding commit, tag, remote creation, or push.

## Project documents

- [`docs/PROJECT_FOUNDATION.md`](docs/PROJECT_FOUNDATION.md): mathematical motivation and central distinctions.
- [`docs/MATHEMATICAL_TARGET.md`](docs/MATHEMATICAL_TARGET.md): proposed objects, obstruction classes, and implementation profile.
- [`docs/THEOREM_PROGRAMME.md`](docs/THEOREM_PROGRAMME.md): planned theorem ladder.
- [`docs/LITERATURE_BOUNDARY.md`](docs/LITERATURE_BOUNDARY.md): occupied literature and qualified novelty target.
- [`docs/NON_CLAIMS_LOCAL_TO_GLOBAL.md`](docs/NON_CLAIMS_LOCAL_TO_GLOBAL.md): explicit limits and prohibited overclaims.
- [`docs/SOURCE_INHERITANCE.md`](docs/SOURCE_INHERITANCE.md): exact provenance of the inherited base.
- [`docs/FOUNDING_STATE.md`](docs/FOUNDING_STATE.md): uncommitted repository state and completed checks.

The original lift-descent documents remain in `docs/` because they specify the inherited finite theory on which this project builds.

## Initial implementation strategy

The mathematical target is sheaf-valued, but the formal Rocq core should not commit to any particular geometric presentation. The architecture is:

1. **formal core:** finite rational truncated cochain complexes, `C^0 --d^0--> C^1 --d^1--> C^2` with `d^1 d^0 = 0`, and the resulting `H^0`, `H^1` built on the inherited image and quotient machinery;
2. **first concrete adapter:** explicit finite Čech diagrams over a finite region cover, whose local-lift overlap differences instantiate a degree-one cocycle in the core;
3. **later adapter:** finite cellular sheaves on a cell complex.

The central theorems depend on cochain spaces, coboundary maps, short exact sequences of cochain systems, and induced and connecting maps, not on open sets, cells, or sheafification, so the core is built once and reused by both adapters. See [`docs/MATHEMATICAL_TARGET.md`](docs/MATHEMATICAL_TARGET.md#6-initial-finite-formalisation-profile) for the detailed profile.

The project should not begin by formalising arbitrary sites, topoi, derived categories, or unrestricted sheaf cohomology.

## Build

The inherited finite base uses Rocq and canonical rational arithmetic.

```bash
make check
```

The current Makefile checks:

- compilation;
- `coqchk` validation;
- absence of `Admitted`;
- absence of project-defined axioms, parameters, and conjectures;
- source inventory consistency.

## Licence

GNU Affero General Public License v3.0 or later. See `LICENSE` and `NOTICE`.
