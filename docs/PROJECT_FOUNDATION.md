# Project Foundation

## 1. Starting point

The inherited theory studies one finite rational presentation

```math
(U,V,W,D,r,L),
```

where

```math
D:U\to V,
\qquad
r\in V,
\qquad
L:U\to W.
```

It separates two questions:

1. Does a repair `u` exist with `D(u)=r`?
2. Is `L(u)` invariant across all repairs?

The first question is controlled by the class of `r` in `coker D`. The second is controlled by the restriction of `L` to `ker D`.

The finite theory is complete enough to classify every instance, construct witnesses for obstruction and underdetermination, recover a canonical exact value when the claim descends, and quotient away the unavoidable output ambiguity when it does not.

That theory assumes one global presentation and one global residue. It cannot express a case in which every region admits a local repair but the local repairs cannot be glued into one global state.

## 2. New phenomenon

The new project studies distributed presentations. The basic data are local rather than merely global. A residue may be realisable on every region and still fail to possess a global realisation.

Let

```math
0\to\mathcal K\to\mathcal U\xrightarrow{D}\mathcal I\to0
```

be exact. For a global section

```math
r\in H^0(X,\mathcal I),
```

choose local lifts `u_i` over a cover. On overlaps, the differences

```math
k_{ij}=u_i-u_j
```

lie in `\mathcal K` and form a cocycle. Its cohomology class

```math
\alpha_D(r)\in H^1(X,\mathcal K)
```

measures the obstruction to changing the local lifts so that they glue.

The central question is not only whether this obstruction vanishes. It is whether the nominated claim can see it.

## 3. Claim visibility

Let

```math
L:\mathcal U\to\mathcal W
```

and restrict it to the state ambiguity:

```math
\lambda=L|_{\mathcal K}:\mathcal K\to\mathcal W.
```

Factor `\lambda` through its image:

```math
\bar\lambda:\mathcal K\twoheadrightarrow\mathcal A,
\qquad
\mathcal A=\operatorname{im}\lambda.
```

The state obstruction may be nonzero while its image under the claim vanishes:

```math
\alpha_D(r)\neq0,
\qquad
H^1(\bar\lambda)(\alpha_D(r))=0.
```

This means that no global state exists, but the particular failure of global state gluing is invisible to the nominated claim.

This is different from universal descent. Universal descent requires

```math
\lambda=0,
```

so that every possible kernel variation is claim-invisible. Residue-relative exactness requires only that the actual obstruction class of this residue be claim-invisible.

The distinction is:

```math
\text{universal descent}
\quad\Longrightarrow\quad
\text{relative exactness at every residue},
```

but the converse need not hold.

## 4. Canonical quotient claim

Define

```math
\mathcal A=\operatorname{im}\lambda,
\qquad
\mathcal Q=\mathcal W/\mathcal A.
```

The quotient claim kills every local repair ambiguity and therefore factors through `\mathcal I`:

```math
\overline L:\mathcal I\to\mathcal Q.
```

Every locally realisable residue then determines

```math
q_r=\overline L(r)\in H^0(X,\mathcal Q).
```

This quotient claim is meaningful even when there is no global repair in `H^0(X,\mathcal U)`.

The project aims to prove that the obstruction to lifting `q_r` to an unquotiented global claim is precisely the claim-visible image of the state obstruction.

## 5. Central distinctions

The project must preserve the following distinctions.

### 5.1 Local realisability versus global realisability

A residue can belong to the image sheaf and admit local lifts without lying in the image of global sections.

### 5.2 State obstruction versus claim obstruction

A failure to construct a global state need not prevent a nominated claim from being globally determined.

### 5.3 Universal descent versus residue-relative exactness

A claim may fail to annihilate all possible state ambiguity while still annihilating the particular obstruction carried by one residue.

### 5.4 Quotient claim versus unquotiented representative

A canonical section of `\mathcal Q` may exist even when no global section of `\mathcal W` represents it.

### 5.5 Algebraic exactness versus representational fidelity

The theory begins from a distributed algebraic presentation. It does not prove that concrete evidence has been faithfully encoded into that presentation.

## 6. Intended mathematical contribution

The naturality of connecting homomorphisms, the existence of sheaf cohomology, and the use of cohomology to detect failure of gluing are established mathematics.

The intended contribution is narrower:

1. a claim-relative obstruction architecture connecting state gluing to nominated claim determination;
2. a distinction between universal and residue-relative exactness;
3. a canonical quotient claim that survives failure of global state realisability;
4. a complete classification of state and claim sectors;
5. constructive finite certificates for each sector;
6. presentation transport with separate preservation and reflection conditions;
7. a Rocq formalisation over finite rational data.

No novelty claim is established merely by writing down the programme. Novelty must be tested against the literature and supported by completed theorems and examples.
