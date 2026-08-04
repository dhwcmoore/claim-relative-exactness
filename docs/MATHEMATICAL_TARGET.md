# Mathematical Target

## 1. Abstract target

Let `X` be a space, finite topological space, cell complex, region poset, or site supporting the required kernels, images, quotients, global sections, and first cohomology.

Let

```math
D:\mathcal U\to\mathcal V
```

be a morphism of sheaves of vector spaces or modules. Write

```math
\mathcal K=\ker D,
\qquad
\mathcal I=\operatorname{im}D.
```

The intrinsic presentation sequence is

```math
0\to\mathcal K\to\mathcal U\to\mathcal I\to0.
```

Let

```math
r\in H^0(X,\mathcal I)
```

be a locally realisable residue.

Let

```math
L:\mathcal U\to\mathcal W
```

be a nominated claim map.

Restrict the claim to the kernel:

```math
\lambda:\mathcal K\to\mathcal W.
```

Factor it through its image:

```math
\mathcal K\twoheadrightarrow\mathcal A\hookrightarrow\mathcal W,
\qquad
\mathcal A=\operatorname{im}\lambda.
```

Define the quotient claim object

```math
\mathcal Q=\operatorname{coker}(\mathcal A\hookrightarrow\mathcal W).
```

## 2. State-lifting obstruction

The connecting homomorphism of

```math
0\to\mathcal K\to\mathcal U\to\mathcal I\to0
```

gives

```math
\partial_D:H^0(X,\mathcal I)\to H^1(X,\mathcal K).
```

Define

```math
\alpha_D(r)=\partial_D(r).
```

Under the usual exactness hypotheses,

```math
\alpha_D(r)=0
```

if and only if `r` is the image of a global section of `\mathcal U`.

## 3. Quotient claim

Because the composite

```math
\mathcal K\to\mathcal U\xrightarrow{L}\mathcal W\to\mathcal Q
```

is zero, the quotient claim factors through `\mathcal I`:

```math
\overline L:\mathcal I\to\mathcal Q.
```

Define

```math
q_r=H^0(\overline L)(r)\in H^0(X,\mathcal Q).
```

The first exactness target is that `q_r` is independent of all choices used to describe `r` by local lifts.

## 4. Claim-visible obstruction

The short exact sequence

```math
0\to\mathcal A\to\mathcal W\to\mathcal Q\to0
```

gives

```math
\partial_L:H^0(X,\mathcal Q)\to H^1(X,\mathcal A).
```

Define

```math
\beta_L(r)=\partial_L(q_r).
```

The central comparison target is a naturality theorem identifying `\beta_L(r)` with the pushforward of `\alpha_D(r)` along the induced map from `\mathcal K` to `\mathcal A`:

```math
\beta_L(r)=H^1(\bar\lambda)(\alpha_D(r)).
```

Here `\bar\lambda:\mathcal K\twoheadrightarrow\mathcal A` is the image factor of `\lambda`.

The exact formulation must respect the chosen category and the image construction available there.

## 5. Exactness notions

### Global state realisability

```math
\operatorname{GlobalLift}(r)
\iff
\alpha_D(r)=0.
```

### Universal claim descent

```math
\operatorname{UniversalDescent}(L)
\iff
\lambda=0.
```

### Residue-relative claim exactness

```math
\operatorname{RelativeExact}(r,L)
\iff
\beta_L(r)=0.
```

### Strict claim representability

A strict global claim representative is a section

```math
w\in H^0(X,\mathcal W)
```

whose image in `H^0(X,\mathcal Q)` is `q_r`.

The anticipated criterion is:

```math
\operatorname{RelativeExact}(r,L)
```

if and only if at least one strict global claim representative exists.

Uniqueness requires a separate condition, expected to be controlled by the global sections of `\mathcal A` or by a chosen normalisation.

## 6. Initial finite formalisation profile

The first Rocq implementation should not attempt the abstract target directly, and should not commit directly to a Čech or cellular presentation either. It should first isolate the finite rational cochain algebra that both presentations will instantiate.

### 6.1 Formal core: finite truncated cochain systems

For each coefficient system `\mathcal F` (i.e. `\mathcal K`, `\mathcal U`, `\mathcal I`, `\mathcal W`, `\mathcal A`, or `\mathcal Q`), the core needs:

1. finite-dimensional `Qc` cochain spaces `C^0(\mathcal F)`, `C^1(\mathcal F)`, `C^2(\mathcal F)`;
2. coboundary maps `d^0_{\mathcal F} : C^0(\mathcal F) \to C^1(\mathcal F)` and `d^1_{\mathcal F} : C^1(\mathcal F) \to C^2(\mathcal F)`;
3. a proof that `d^1_{\mathcal F} \circ d^0_{\mathcal F} = 0`;
4. `H^0(\mathcal F) = \ker d^0_{\mathcal F}`, `Z^1(\mathcal F) = \ker d^1_{\mathcal F}`, `B^1(\mathcal F) = \operatorname{im} d^0_{\mathcal F}`, `H^1(\mathcal F) = Z^1(\mathcal F) / B^1(\mathcal F)`, reusing the inherited image-residual and universal-exact-quotient machinery rather than a new quotient implementation;
5. degreewise linear maps between cochain systems commuting with both coboundaries, and their induced maps on `H^0` and `H^1`;
6. degreewise short exact sequences of cochain systems and the explicit connecting map `\partial : H^0(\mathcal I) \to H^1(\mathcal K)`;
7. exact rational witnesses for cocycle nontriviality and coboundary triviality.

A single degree-one cochain and coboundary is not sufficient. Testing `d^1 d^0 = 0` and defining `H^1 = \ker d^1 / \operatorname{im} d^0` both require `C^2`. For an explicit Čech model, `C^2` corresponds to triple intersections, and the cocycle equation is tested on those triples.

### 6.2 First adapter: explicit finite Čech diagrams

Proposed data:

1. a finite ordered index type of regions;
2. finite-dimensional `Qc` vector spaces at each region and at each nonempty pairwise and triple overlap;
3. explicit restriction linear maps, with verified restriction compatibility;
4. the alternating Čech coboundary maps `d^0` and `d^1` built from those restrictions;
5. a proof that the resulting `d^1 d^0 = 0`, instantiating the core requirement of Section 6.1;
6. local-lift overlap differences as an explicit degree-one cocycle;
7. local presentation maps and claim maps compatible with restrictions.

### 6.3 Later adapter: finite cellular sheaves

Deferred until the core and the Čech adapter are stable. Expected additional concerns: face-poset variance conventions, cell orientations and incidence signs, stalk dimensions varying by cell, cellular cochain assembly, and the precise relation between cellular and ordinary sheaf cohomology.

## 7. Questions that must be settled before implementation

1. **Settled:** the first formal object is a finite truncated cochain system (Section 6.1). Explicit Čech diagrams are the first adapter (Section 6.2); cellular sheaves are a later adapter (Section 6.3).
2. Which variance convention is used for restriction maps.
3. Whether image objects are represented intrinsically or by explicit subspaces.
4. Whether cohomology is defined as a quotient or by normal-form representatives.
5. How nontrivial cohomology classes receive independently checkable witnesses.
6. **Settled:** the core classification (CR7) assumes local realisability, i.e. takes `r \in H^0(X,\mathcal I)` as given. Failure of local realisability belongs to a later, separate outer gate whose input is the wider `r \in H^0(X,\mathcal V)`, not to the core classification.
7. How presentation morphisms act on covers, stalks, cochains, and obstruction classes.
8. Which parts of the abstract theorem depend on field structure, finite dimensionality, or splitting.
