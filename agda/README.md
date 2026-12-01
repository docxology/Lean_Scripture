# Cubical Agda bridge — Navya-Nyāya

Lean's `Prop` is proof-irrelevant: every two proofs of `a = b` are equal
(`Scripture.Core.Logic.Intensional.uip`). Lean's `Type` is also not univalent.
So Lean cannot state two things that matter for Navya-Nyāya:

- an identification of relational structures that carries content;
- the use of an equivalence of encodings as an equality.

These modules restate the Lean Navya-Nyāya files in cubical type theory and
then prove what the Lean side cannot express.

Every module carries `{-# OPTIONS --cubical --safe --guardedness #-}`. Under
`--safe` the following are all rejected: postulates, `TERMINATING` pragmas, and
unsafe primitives. `--guardedness` is required because the cubical library is
compiled with it, and the flag is infective.

## Modules

| Agda module | Lean counterpart | Content |
|---|---|---|
| `NavyaNyaya.Padartha` | `Scripture.NavyaNyaya.Padartha` | Seven categories. Coextensive but distinct properties (`coextensive` holds by `funExt`, which is a theorem in cubical type theory, while `coextension-without-identity` shows the properties differ). Delimited absence (`delimitor-matters`, `relation-matters`), `double-absence`, and decidable equality of the finite sorts. |
| `NavyaNyaya.Vyapti` | `Scripture.NavyaNyaya.Vyapti` | Pervasion over the four loci: `smoke-pervaded-by-fire`, `fire-not-pervaded-by-smoke` (the iron ball), `decVyapti`, and kevalānvayī vacuity. It also contains two bridges, described below. |
| `NavyaNyaya.Cognition` | `CogR` / `CogT` | A qualified cognition has four parts: viśeṣya (qualificand), prakāra (qualifier), prakāratāvacchedaka (limitor of qualifierhood) and saṃsarga (relation). It is encoded two ways, and `cognitionPath : CogR ≡ CogT` (by `ua`) identifies them. `discreteCogR` is decidable equality transported from the Σ side. `truthPath` shows that the two truth definitions are one function over the identified type. |
| `NavyaNyaya.Tadatmya` | `Scripture.Core.Logic.Intensional` | Identity of a relational structure without h-set collapse; see below. |
| `Everything` | — | Entry point. |

### The vyāpti bridges

`NavyaNyaya.Vyapti` contains two bridges:

1. `vyapti≡gangesa` (by `hPropExt`) proves that the direct definition and
   Gaṅgeśa's first definition in the *Vyāptipañcaka* are equal types.
   Gaṅgeśa's definition is *sādhyābhāvavad-avṛttitvam*: the reason does not
   occur in any locus where the property to be proved is absent. Because the
   types are equal, `smoke-pervaded-by-fire-gangesa` is obtained by transport.
2. `situationPath` (by `ua` and `ua→`) identifies two encodings of the same
   inference situation: the Lean-style locus type and a two-bit row table.
   `smoke-pervaded-by-fire-rows` and `fire-not-pervaded-by-smoke-rows` are
   obtained by transport along this path; neither is re-proved.

### Identity without h-set collapse

The structure in `NavyaNyaya.Tadatmya` is the mutual-absence (anyonyābhāva)
frame on {pot, cloth}. It is identical with itself in two ways:

- `refl`;
- the identification that exchanges pot and cloth, built with `ua` and `ua→2`.

The results:

- `exchange-moves-pot`: transport along the exchange sends pot to cloth.
- `exchange≢refl`: the two identifications are different.
- `¬isPropSelfIdentity`: so the frame's self-identity type is not a proposition.
- `¬isSetRelFrame`: so the type of frames is not a set.
- `isSetRelatum`: the relata themselves still form a set. Identity of
  individuals is propositional, but identity of structures is not.

## Pinned versions

| Component | Pin |
|---|---|
| Agda | 2.8.0, official static Linux binary `https://github.com/agda/agda/releases/download/v2.8.0/Agda-v2.8.0-linux.tar.xz`, SHA-256 `824081b8dcbe431289a50ac6bd83e451f390c51c3884ac7a8c4a5c0df2632faf` |
| cubical | `https://github.com/agda/cubical`, tag `v0.9`, commit `b150186d2544e7efeddd31e5d14a8b9ecbb100f7` (library name `cubical-0.9`; its README pairs v0.9 with Agda v2.8.0) |

The modules build their `Iso`s with the positional `iso` constructor. That
keeps them independent of the field rename on cubical master (`rightInv` and
`leftInv` became `sec` and `ret`). Even so, only the pinned commit is
supported, and `scripts/agda_check.py` refuses any other commit.

## Checking

```bash
curl -sSfL -o /tmp/agda.tar.xz https://github.com/agda/agda/releases/download/v2.8.0/Agda-v2.8.0-linux.tar.xz
```

```bash
echo "824081b8dcbe431289a50ac6bd83e451f390c51c3884ac7a8c4a5c0df2632faf  /tmp/agda.tar.xz" | sha256sum -c -
```

```bash
mkdir -p .cache/agda && tar -xJf /tmp/agda.tar.xz -C .cache/agda
```

```bash
git clone -q --depth 1 --branch v0.9 https://github.com/agda/cubical .cache/agda/cubical
```

```bash
python3 scripts/agda_check.py --agda .cache/agda/agda --cubical .cache/agda/cubical
```

The script writes a throwaway Agda `libraries` file, so no user-level Agda
configuration is read. It also checks the Agda version, the cubical library
name and commit, and that every module's first line is a `--cubical --safe`
pragma. Its exit code is Agda's.

Timing on this sandbox:

- about 27 s cold: 79 cubical modules plus the 5 bridge modules;
- about 2 s with cubical interface files cached.

CI runs the same steps in `.github/workflows/agda.yml`. That workflow caches
the binary, the cubical checkout and its `_build` interface files.
