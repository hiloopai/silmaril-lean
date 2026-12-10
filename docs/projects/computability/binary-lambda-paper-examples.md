# Binary lambda calculus paper examples

The primary source is John Tromp’s *Binary Lambda Calculus and Combinatory
Logic*, dated March 8, 2006, in *Kolmogorov Complexity and Applications*,
Dagstuhl Seminar Proceedings 06051, pp. 1–20. The encoding is §2.4,
Definition 2, p. 4. [DOI 10.4230/DagSemProc.06051.4][dagstuhl-doi]

## Source versions

| Artifact | Locators and correspondence | SHA-256 |
| --- | --- | --- |
| [Tromp, Dagstuhl proceedings PDF, March 8, 2006][dagstuhl-pdf] | §2.4, Definition 2 gives the wire format. Theorems 1–2 give the 210-bit `E`. §4.1, p. 11 gives the 236-bit `U ≡ E ⟨Ω⟩`. | `829e915b2b0f6ec73680c387782b062a4d407f74996898bec8525371927857d5` |
| [Tromp, *Binary Lambda Calculus and Combinatory Logic*, May 14, 2014][tromp-2014] | §2.4, Theorems 1–2 and §4.1 retain the same wire rules and the 210-bit `E` and 236-bit `U` expressions. | `29538600955730c6318c9bb8547a4a801cb6a2e5628f6de159cbb073e986e07b` |
| [Tromp, *Functional Bits*, April 23, 2023][tromp-2023] | §2.5, Definition 2 retains the wire rules. Theorem 2 and §4.1 use the 206-bit `E` and 232-bit `U`. | `ad5d556e5a54573c8ce47a53ba5dd637d7954bd1ee4b7278ced85bbaf5da1aed` |
| [Tromp, *Functional Bits*, September 24, 2026][tromp-2026] | §2.5, Theorem 2, p. 6 and §4.1, pp. 11–12 give the same revised expressions. §4.1 footnote 2 points to a later 190-bit implementation. This is the version served at the `LC.pdf` URL cited by the codec header at the time of this check. | `6fd4a8db8b653fcbf58f59da1115a65b7aebbfe6a8e4851dff02efd073d232e3` |
| [Tromp, *Binary lambda calculus*, web snapshot][tromp-web] | “Lambda encoding” prints the pairing function and 232-bit `U` with their one-based de Bruijn expressions and wire codes. | `ab4da0cbe829762338e3fbeb68f0f955f0e811462a01ac683780c944453d7b14` |
| [Grygiel and Lescanne, *Counting Terms in the Binary Lambda Calculus*, arXiv:1401.0379v1, January 2, 2014][counting-pdf] | §2, p. 3 gives the encoding and size model in one-based notation. §4, p. 4 gives the counting recurrence. Reference [18] cites the Dagstuhl proceedings. | `bbc3c6ffec01b97a2375cf24ee4acac44c1fd3be32e7f8aa2741d50ee2bc2550` |

The World Scientific chapter titled *Binary Lambda Calculus and Combinatory
Logic* has its own DOI, pages 237–260. The comparison uses the dated author PDFs
above. The publisher full text was unavailable for comparison. [World Scientific DOI][world-scientific]

## Checked examples

Each `_code` theorem checks that `encode` returns the supplied bit list and `decode`
consumes that exact list and returns the supplied term. The theorems check
closure for the closed examples, the minimum ambient depth for `λ3`, and the
stated lengths of the interpreter terms. The source uses `0` and `1` as wire
digits, represented by Lean `Bool.false` and `Bool.true`. Dagstuhl §2.2 also
represents *stream data* by lambda terms, where the lambda term `true` stands
for a data bit `0` and `false` stands for `1`. [Lean definitions][defs] · [Lean theorems][thms]

| Lean term | Source expression | Wire code and provenance |
| --- | --- | --- |
| `identity` | `I ≡ λx.x` | `0010`, printed in Dagstuhl §2.4, p. 4. |
| `falseTerm` | `nil ≡ false ≡ λx y.y` | `000010`, printed in Dagstuhl §2.4, p. 4. |
| `trueTerm` | `[0] ≡ true ≡ λx y.x` | `0000110`, printed in Dagstuhl §2.4, p. 4. |
| `selfApply` | `λx.x x` | `00011010`, printed in Dagstuhl §2.4, p. 4. |
| `constantFalse` | `λx.false` | `00000010`, printed in Dagstuhl §2.4, p. 4. |
| `pair` | `λx y z.z x y` | `0000000101101110110`, printed in the pinned web snapshot. Dagstuhl §2.1, p. 3 gives the tuple body `⟨P,Q⟩ ≡ λz.z P Q`. |
| `omega` | `Ω ≡ (λx.x x)(λx.x x)` | `010001101000011010`, derived from Dagstuhl §2.1, p. 3. |
| `fixpointY` | `Y ≡ λf.((λx.x x)(λx.f (x x)))` | `0001000110100001110011010`, derived from Dagstuhl §2.1, p. 3. §3.2, p. 9 gives the 25-bit size. |
| `freeIndex` | `λ3` with zero-based index 3 | `0011110`, derived from Dagstuhl §2.4, p. 5. |
| `dagstuhlInterpreter` | `E ≡ (λx.x x)(λx.M (x x))` | 210 bits derived from Dagstuhl §2.4, Theorem 2, p. 5. |
| `dagstuhlUniversal` | `U ≡ E (λp.p Ω)` | 236 bits derived from Dagstuhl §4.1, p. 11. |
| `revisedInterpreter` | `E` after the additional shortening in *Functional Bits* §2.5, Theorem 2 | 206 bits derived from the revised expression. |
| `revisedUniversal` | `U ≡ E (λp.p Ω)` using the revised `E` | 232 bits printed in the pinned web snapshot. |

For the Dagstuhl `E`, `M` is `λe c s. s (λa t. t (λb. a E₀ E₁))`, with
`E₀` and `E₁` expanded from the proof and `⟨y,z⟩` expanded to `λp.p y z`.
The paper first displays `Y M` at 217 bits and describes the single rewrite to
the 210-bit expression used here. In `U`, the unary tuple `⟨Ω⟩` expands to
`λp.p Ω`. The two 2006 bit literals are derived from these expressions. [Dagstuhl PDF][dagstuhl-pdf]

In the revised `E`, the right operand of `λx.x x` is
`λx c s. s (λa t e c. t (λb. a E₀ E₁)) (x x) c`. The inner `λe c` binds
the occurrences in the two cases. The web snapshot’s independently printed
one-based `U`, read with left-associative application and each index decreased
by one, gives this revised `E` applied to `λp.p Ω`. The Lean fixture checks
that term against the four printed lines of bits in order. [2026 PDF][tromp-2026] · [Web expression and code][tromp-web]

## Overlap with the counting paper

Grygiel–Lescanne §2 uses `i = n + 1` for Lean’s `Term.var n`. The wire code
`1^i 0` therefore equals Dagstuhl’s `1^(n+1)0`, and their variable size `i + 1`
equals `n + 2`. The abstraction and application prefixes are `00` and `01`,
and each constructor adds two bits to the sum of its subterm sizes. Under
`d` local binders with `m` ambient binders, the one-based bound `i ≤ d + m`
is the zero-based bound `n < d + m` in `WellScoped m`. This is the index bound
expressed by the variable case of §4, equation (2). It bounds permitted free
indices, including gaps, regardless of how many distinct free indices occur.
The `m = 0` case corresponds to `Closed`. The five closed witnesses in
Dagstuhl §2.4 have sizes 4, 6, 7, 8, and 8, matching the reported `S₀,ₙ`
multiplicities through size 8. Section 8, p. 11 mentions the 210-bit
self-interpreter as a size comparison for generated terms. The expression
and its behavioral specification come from Dagstuhl §2.4. [arXiv:1401.0379v1][counting-abs] · [Dagstuhl PDF][dagstuhl-pdf]

## Outstanding

- Term reduction, interpreter correctness in Dagstuhl Theorems 1–2, and
  universality and stream behavior from §4.1 are semantic claims outside the
  codec equalities. [Dagstuhl PDF][dagstuhl-pdf]
- The 217-bit unreduced interpreter, the later 190-bit implementation,
  the §3 binary combinatory logic code, and the §4–5 complexity programs are
  outside the example set. [Dagstuhl PDF][dagstuhl-pdf] · [2026 PDF, §4.1 footnote 2][tromp-2026]
- Exhaustiveness or minimality of the small closed examples, counting
  recurrences and asymptotics, unranking, and uniform generation remain
  separate results. [Dagstuhl PDF][dagstuhl-pdf] · [arXiv:1401.0379v1][counting-abs]

## Check the examples

```sh
lake build --wfail +Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Thms
```

[dagstuhl-doi]: https://doi.org/10.4230/DagSemProc.06051.4
[dagstuhl-pdf]: https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06051/DagSemProc.06051.4/DagSemProc.06051.4.pdf
[world-scientific]: https://doi.org/10.1142/9789812770837_0014
[tromp-2014]: https://raw.githubusercontent.com/tromp/tromp.github.io/b4de12e566c1fb0fa3f3babe89bac885f4c966a4/cl/LC.pdf
[tromp-2023]: https://raw.githubusercontent.com/tromp/tromp.github.io/ba9d2fd792c4f44151a71c2a420849ed625fbc99/cl/LC.pdf
[tromp-2026]: https://raw.githubusercontent.com/tromp/tromp.github.io/752154ffcf040eedf98fcd0b2842a4759c29af13/cl/LC.pdf
[tromp-web]: https://github.com/tromp/tromp.github.io/blob/b82c1b811dc56f5482afebc24d19a9b968136bfc/cl/Binary_lambda_calculus.html
[counting-abs]: https://arxiv.org/abs/1401.0379v1
[counting-pdf]: https://arxiv.org/pdf/1401.0379v1
[defs]: ../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/PaperExamples/Defs.lean
[thms]: ../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/PaperExamples/Thms.lean
