# Verification record

Checked 11 December 2026 with Lean 4.36.0 and [mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The source snapshot contains no build products or machine-specific paths.

## Claims checked

| Declaration | Meaning |
| --- | --- |
| `GrekosResult.asymptotic` | A function characterized for every order and threshold by the finite-exception definition satisfies both explicit finite bounds and the limit. The characterization uniquely determines each value. |
| `GrekosResult.witness` | For each order at least nine, a single set covers every natural number at that order and has no smaller cofinite sumset. Arbitrarily large elements individually leave a basis whose order lies between the stated bounds. |

The original proof was adapted to Lean’s module system. Its imports and section are public, the body of `Rep` is exposed for the sumset conversion, and the source header was adjusted. No change was made to the mathematical arguments. The short statements use no project-specific definitions.

## Observed locally

* The proof and solution compiled with warnings treated as errors. All five original axiom reports and both public statements used only `propext`, `Classical.choice` and `Quot.sound`. The independent challenge compiled with two expected warnings for the comparison targets.
* Lake accepted the project configuration, and `lake env lean` rechecked the solution using local dependency paths. All nine dependency checkouts matched the revisions in the manifest. This tested installed dependencies. A fresh network checkout was outside the test.
* Separate Lean exports of Challenge and Solution were compared using the 4.36.0 implementations of `Lake.Check.compareAt` and `Lake.Check.checkAxioms`, including the primitive targets from Lake. Both declarations matched, and the axiom check passed.
* The exported solution passed the default Lean kernel replay, NanoDa and con-ron. All three exited successfully. Con-ron reported 11,256 accepted declarations.
* The local machine runs Windows. Lake’s normal sandboxed Comparator command requires Linux namespaces. The component checks above were run individually. No hosted Palomar check, editorial decision, human referee report or certification of priority is implied.

## Source hashes

SHA-256 over the exact files tested, with LF line endings.

```text
3ab8b8eb2bf07e053865854c171c577807d5fa36240ed553290cd31fa6736082  Grekos.lean
51500fe4e0a577e0bca4be5426548dfbdefbd7340a659e5700b6eacd32706e91  Challenge.lean
0f6c64e830fd62eec234dd0a09db4829944031cd49aeb025d8f95ac0bb105c15  Solution.lean
```
