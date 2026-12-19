# Lean proofs of lower bounds on Golomb ruler length

Lean 4 proofs that every Golomb ruler with `n` marks has two marks at least `L` apart, for the nine pairs below. Each theorem has the type
`LeapsInBounds.Golomb.LowerBound n L` of [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds) (the statement file `LeapsInBounds/Statements/Golomb.lean`, byte for byte as in that repository),
has no hypothesis, and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

The proofs are integer proof trees (K. Hashimoto's shifted-rank method) exported as Lean modules, one theorem per tree node and one `decide +kernel` per leaf. They are far too large for the
500 kB limit of that repository, so they are kept here, with a checker, and attested from there. How the trees are built, what worked and what did not is in the
[notes](https://github.com/daniel-munro/leaps-in-bounds/blob/main/notes/golomb-ruler.md) of that repository.

| n | L | Theorem | Modules | Source |
|---:|---:|---|---:|---:|
| 11 | 72 | `Pure11L72.lower_11` | 939 | 54 MB |
| 12 | 85 | `Pure12L85.lower_12` | 984 | 52 MB |
| 13 | 101 | `Pure13L101.lower_13` | 2,173 | 97 MB |
| 14 | 118 | `Pure14L118.lower_14` | 1,050 | 42 MB |
| 15 | 137 | `Pure15L137.lower_15` | 310 | 10 MB |
| 16 | 158 | `Pure16L158.lower_16` | 228 | 7.6 MB |
| 17 | 181 | `Pure17L181.lower_17` | 1,329 | 54 MB |
| 20 | 259 | `Pure20L259.lower_20` | 385 | 8.0 MB |
| 29 | 586 | `Pure29L586.lower_29` | 328 | 18 MB |

The 29-mark proof does not use the optimum for 28 marks. The 11- and 12-mark bounds are the exact optima (72 and 85).

## Layout

- `bounds/<name>/src/`: the import closure of the theorem, one `.lean` file per module: the generated modules (`<name>C0` ... `C<k>`), the support module `SignedFrontier` (and `CertHelpers` for 11 and 12 marks),
  and four files of Leaps in Bounds (`LeapsInBounds/Statements/Golomb.lean`, `LeapsInBounds/Proofs/GolombWindowFive.lean`, `LeapsInBounds/Proofs/GolombShiftedPolymatroid/{Core,Bridge}.lean`), unmodified.
- `bounds/<name>/FinalCheck.lean`: states the theorem at its exact type and prints its axioms.
- `bounds/<name>/SHA256SUMS`: the SHA-256 of every file above.
- `check/check.js`: rebuilds a bundle (see below).
- `trees/`: the integer proof trees the modules were written from (17 files, `SHA256SUMS`), and below, the generator.

## Checking a bound

You need Node.js and a Lake project with Lean and Mathlib already built. The `formal/` project of Leaps in Bounds works (Lean 4.36.0, Mathlib `v4.36.0`; run `lake exe cache get` there first). The modules were first built with
Lean 4.37.0-rc1 and Mathlib `903b0b6f8adcb9254cd914395f1e1c7902548c2b`.

    cd bounds/Pure20L259 && sha256sum -c SHA256SUMS && cd ../..
    node check/check.js <path to the Lake project> --bundle bounds/Pure20L259 --workers 6

`check.js` compiles every module in dependency order, in parallel, into `bounds/Pure20L259/out/`, then compiles `FinalCheck.lean` and prints the type and axioms of the theorem; it ends with `BOUND CHECKED`.

To also run the checker of Leaps in Bounds itself (`scripts/check_lean.lean`, unchanged), add `--platform <path to a checkout of leaps-in-bounds>`; the Lake project must then be that checkout's `formal/`. It checks that the theorem's type is exactly `LeapsInBounds.Golomb.LowerBound n L`, replays every declaration through the kernel and allows only the three standard axioms. Two negative controls (the same theorem against `LowerBound n (L+1)` and `LowerBound (n+1) L`) must be rejected; the run ends with `PLATFORM CHECK PASSED`. Memory is limited to 16 GB per Lean process (`--memory MB` changes that); a module needs up to about 2.4 GB. CPU time per bound, measured while several checks ran at once: from 1.4 hours (16 marks) to 11 hours (13 marks).

## Where the modules come from

`trees/<name>.tree.json` is the proof tree; the generator that turns it into the modules is in [ogr-ng-v3](https://github.com/craig-johnston/ogr-ng-v3/tree/main/lean/bounds/generator) (`emit_pure.js` and `regroup.js`; `emit_cert.js` for 11 and 12 marks).
Regenerating from the trees gives byte-identical modules for 13, 14, 15, 16, 17, 20 and 29 marks; for 11 and 12 marks the exact parameters were not recovered, so those two sets are only checkable, not regenerable.
The names `SignedFrontier` and `CertHelpers` are fixed by the hashes of the files that import them.

## Licence

MIT for the files written here. Files under `bounds/*/src/LeapsInBounds/` are from [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds) (MIT, Daniel Munro; `THIRD_PARTY_LICENSE_leaps-in-bounds.txt`).
The method and the shifted-rank checker they rely on are K. Hashimoto's.
