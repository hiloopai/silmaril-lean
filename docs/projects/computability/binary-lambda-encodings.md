# Behavioral soundness of binary lambda encodings

Tromp’s *Binary Lambda Calculus and Combinatory Logic* (Dagstuhl, March 8, 2006)
defines the Booleans, tuples and Scott numerals in §2.1 and finite bit strings
in §2.2. The paper uses zero-based de Bruijn indices in §2.3. The proceedings
PDF has SHA-256
`829e915b2b0f6ec73680c387782b062a4d407f74996898bec8525371927857d5`.
[Proceedings PDF][paper] · [DOI][doi]

| Encoding | Lambda term | Checked behavior |
| --- | --- | --- |
| Boolean | `true ≡ λx y.x`, `false ≡ λx y.y` | Selects the corresponding closed branch. |
| Church numeral | `λf x. fⁿ x` | Iterates a closed function on a closed seed. Successor, addition and multiplication reach the canonical numeral for all natural inputs. |
| Scott numeral | `[0] ≡ true`, `[n+1] ≡ λz s.s [n]` | Scott successor reaches `[n+1]`. |
| Pair | `⟨M,N⟩ ≡ λk.k M N` | The pairing combinator produces the tuple. Applying the tuple to a selector exposes the components, and the two projections recover the corresponding component. |
| Finite list | `nil ≡ false`, `⟨head,tail⟩` | Applying the list to a Scott numeral selects the closed element at any in-bounds index. |
| Finite bit string | Boolean list ending in `nil` | Leftmost reduction returns the Boolean for any in-bounds data bit. Data bit 0 uses lambda `true` and data bit 1 uses lambda `false`. |

The definitions of `true`, `false` and the pairing combinator
`λx y k.k x y` agree with the terms in `PaperExamples`. For example, the
paper’s `(011 : nil)` is `bitList [false, true, true]`, represented as
`⟨true,⟨false,⟨false,nil⟩⟩⟩`. [Paper examples][examples] · [Definitions][defs]

`BetaStep` and `BetaSteps` describe full β-reduction, including reductions
under abstractions. An elimination theorem can expose a closed term that
still contains redexes. Church arithmetic and bit indexing have `HaltsIn`
theorems whose targets are full normal forms, with an existential
leftmost-outermost step count. The theorem for the neutral wrapper
`λk.k M N` states that, for closed `M` and `N`, it reaches a full normal
form exactly when both components do. Its bound head stays a variable during
normalization, so every step takes place in one of the two components.
[Theorems][thms] · [Reduction semantics][semantics]

## Checks

```sh
lake build --wfail +Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Thms \
  +Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Thms
scripts/check-layout.sh
```

[paper]: https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06051/DagSemProc.06051.4/DagSemProc.06051.4.pdf
[doi]: https://doi.org/10.4230/DagSemProc.06051.4
[examples]: binary-lambda-paper-examples.md
[defs]: ../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Encodings/Defs.lean
[thms]: ../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Encodings/Thms.lean
[semantics]: ../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Semantics/Thms.lean
