# Source Inheritance

## 1. Source repository

The initial working tree was copied from:

```text
Repository: dhwcmoore/lift-descent-exactness
Branch:     main
Commit:     2895ce50f0f9b3c85a348e4883efc0d911516fe8
Commit message: docs: define Phase 7 adapter programme
Visibility: public
```

The archive used to construct this working tree was:

```text
lift-descent-exactness-main.zip
SHA-256: 5d52825a59a985091a980ba5bcf99bce1c00ad36cb4f8564fed70d007bd57dd7
```

## 2. History policy

The new project is intended to begin with a clean founding history rather than preserving the Git history of `lift-descent-exactness`.

At the current review stage:

- no founding commit is authorised;
- no tag is authorised;
- no remote repository is created;
- no push is authorised;
- the inherited source commit is recorded explicitly instead of being hidden.

## 3. Inherited source

The following are copied as the finite formal base:

- `rocq/` and all 41 Rocq source files;
- `_CoqProject`;
- `Makefile`;
- `scripts/check_inventory.sh`;
- the AGPL-3.0-or-later `LICENSE`;
- the original mathematical documentation in `docs/`.

The Rocq source is initially unchanged. Its logical namespace remains:

```text
LiftDescent
```

Renaming that namespace would create a large nonmathematical diff and is deferred until there is a concrete reason to do it.

## 4. New project files

The following files define the new research programme:

- `README.md`;
- `docs/PROJECT_FOUNDATION.md`;
- `docs/MATHEMATICAL_TARGET.md`;
- `docs/THEOREM_PROGRAMME.md`;
- `docs/LITERATURE_BOUNDARY.md`;
- `docs/NON_CLAIMS_LOCAL_TO_GLOBAL.md`;
- `docs/SOURCE_INHERITANCE.md`;
- the revised project `NOTICE`.

## 5. Licence and attribution

The inherited source and the new project remain under the GNU Affero General Public License v3.0 or later.

The original author and source repository are the same GitHub account, but explicit source provenance remains necessary for scholarly and engineering traceability.

## 6. Independence

After the founding copy, the new project should not silently track or mirror future changes to `lift-descent-exactness`.

Any later import from the source repository should be recorded with:

- source commit;
- copied paths;
- reason for import;
- local modifications;
- compatibility consequences.
