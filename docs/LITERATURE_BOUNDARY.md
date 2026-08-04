# Literature Boundary

## 1. Purpose

This document prevents the project from claiming novelty merely by combining familiar vocabulary. It records which parts of the programme are established mathematical territory and identifies the narrower synthesis that requires investigation.

The current conclusion is provisional. It is not a completed systematic review.

## 2. Established neighbouring mathematics

### 2.1 Estimability and kernel invariance

The condition

```math
L(\ker D)=0
```

is the algebraic core of estimability for linear functions in rank-deficient linear models. Nonuniqueness of a parameter vector can coexist with uniqueness of a nominated linear function.

The project must not claim discovery of this condition.

### 2.2 Theorems of the alternative

Separator witnesses for failure of linear solvability are classical. Farkas-type and Fredholm-type alternatives already provide exact negative certificates.

The project must not claim discovery of separator certificates.

### 2.3 Quotient factorisation

Factorisation through a quotient by a subobject on which a map vanishes is standard algebra and category theory.

The universal exact quotient in the finite base is valuable as part of a verified diagnostic architecture, not because quotient universality itself is new.

### 2.4 Formalised linear algebra

Rocq, Lean, Isabelle, and HOL already contain substantial formalised linear algebra, optimisation, module theory, matrix algorithms, and exact certificates.

The project must not claim to be the first formalisation of Gaussian elimination, exact sequences, quotients, Farkas certificates, or estimability.

### 2.5 Proof-producing and proof-carrying verification

The producer-checker architecture is established. A complex untrusted search process may emit a compact certificate checked by a smaller trusted verifier.

The project’s possible contribution concerns the semantics and classification carried by the certificate, not the general architecture.

### 2.6 Sheaf consistency and cohomological obstruction

Sheaves, Čech cohomology, cellular sheaves, and contextuality literature already use cohomology to detect failures of local data to assemble into global sections.

The project must not claim discovery of local-to-global obstruction, cohomological gluing failure, or naturality of connecting homomorphisms.

### 2.7 Relative obstruction

Recent literature uses relative sheaf constructions, grounding morphisms, mapping cones, and spectral diagnostics. The phrase “relative obstruction” is already occupied in neighbouring work.

The project should use the more specific phrase **claim-relative exactness** and define it precisely.

## 3. Distinctions that remain potentially productive

The following combined architecture has not yet been established as novel, but it remains the target of the search.

### 3.1 Nominated-claim visibility of a state obstruction

The project assigns a state obstruction

```math
\alpha_D(r)\in H^1(X,\mathcal K)
```

and studies its image under the nominated claim:

```math
H^1(\bar\lambda)(\alpha_D(r)).
```

The emphasis is not merely on relative inconsistency between sheaves. It is on determining which part of the failure of global state construction matters to one declared claim.

### 3.2 Canonical claim without global state

The project seeks a canonical quotient claim

```math
q_r\in H^0(X,\mathcal Q)
```

that exists even when no global repair exists.

This activates a case that is inert in the finite global theory: globally obstructed state construction with a surviving exact claim remainder.

### 3.3 Universal versus residue-relative exactness

Universal descent requires the entire kernel map to vanish. Residue-relative exactness requires only the actual obstruction class to become trivial under the claim.

The intended separating case is:

```math
\lambda\neq0,
\qquad
\alpha_D(r)\neq0,
\qquad
H^1(\bar\lambda)(\alpha_D(r))=0.
```

### 3.4 Complete constructive classification

The project aims to integrate:

- local realisability;
- global state obstruction;
- claim visibility;
- quotient claims;
- strict claim representability;
- representative ambiguity;
- presentation transport;
- explicit finite witnesses;
- machine verification.

The novelty claim, if ultimately defensible, will concern this precise synthesis rather than any component theorem.

## 4. Required literature searches before publication

1. Sheaf-theoretic data integration and consistency radii.
2. Cellular sheaf cohomology and distributed sensing.
3. Contextuality and cohomological obstruction to global sections.
4. Relative sheaf cohomology, mapping cones, and grounded sheaves.
5. Torsors and obstruction to lifting quotient sections.
6. Estimable functions in distributed or sheaf-valued linear models.
7. Cohomological identifiability and gauge freedom.
8. Formalised Čech or cellular cohomology in Rocq, Lean, Isabelle, and HOL.
9. Proof certificates for nontrivial cohomology classes.
10. Naturality and base change for quotient claims.

## 5. Permitted provisional claim

Until the literature search and theorem development are complete, the strongest permitted description is:

> The project investigates a claim-relative local-to-global classification that combines state gluing obstructions, nominated-claim visibility, canonical quotient claims, constructive witnesses, and formal verification over finite rational presentations.

The project must not state that this architecture is unprecedented without further evidence.
