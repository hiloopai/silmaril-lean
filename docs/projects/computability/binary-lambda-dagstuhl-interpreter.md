# Tromp’s 210-bit Dagstuhl interpreter

`Dagstuhl.interpret` applies the exact `PaperExamples.dagstuhlInterpreter` from
John Tromp’s *Binary Lambda Calculus and Combinatory Logic*, dated March 8, 2006.
Section 2.2, Definition 1, p. 4 specifies the stream representation. The proof
of §2.4, Theorem 2, p. 5 gives `E` as `Y M` and its 210-bit form
`(λx.x x)(λx.M (x x))`. The four decoding cases appear on pp. 6–7.
The exact PDF has SHA-256 `829e915b2b0f6ec73680c387782b062a4d407f74996898bec8525371927857d5`.
[DOI 10.4230/DagSemProc.06051.4][doi] · [Proceedings PDF][pdf] · [Encoding concordance](binary-lambda-paper-examples.md)

## Statement and scope

`streamPrefix bits N` makes `(bits : N)` by prepending lambda-encoded bit
cells. Each cell is `λp.p head tail`, with the paper’s lambda `true` for
wire `0` and lambda `false` for wire `1`. `nil` is the closed empty-list term.
The residual `N` can be any closed term, including a further stream or Ω.

- `encode_reduces_environment` gives a directed `BetaSteps` reduction from
  `E C (encode M : N)` to `C (λz.M z[]) N` for arbitrary source syntax `M`
  and closed continuation `C` and residual `N`.
- `closed_encode_reduces` specializes this to `C (λz.M) N` under `Closed M`,
  as in Dagstuhl Theorem 1.
- `parsePrefix_reduces` starts with an arbitrary input bit list and a
  successful codec parse `some (M, suffix)`. It passes `streamPrefix suffix N`
  to the continuation as the intact residual.

The environment abstraction keeps every in-scope index. For a free index
`n` at depth `d`, it follows `n − d` tails from `z` by applying lambda `false`
repeatedly, then selects the head with lambda `true`. This uses the projections
in the interpreter’s successor and zero cases. `selectBinding_foldr` proves
that this expression retrieves the designated entry of a list of closed
bindings. This gives the intended lookup on the paper’s pair-list environment.
For a symbolic environment, the result records the spelling with explicit
projections. The paper also uses the Scott numeral notation `z [n − d]`.

The relation is the full β-reduction from `Semantics.Thms`. The theorem
supports closed `C` and `N` in the zero-based BLC term representation.
The paper’s named free residual `z` would require an extension of that carrier.
A continuation may compute further, and a residual can have redexes, so the
parametric endpoint is a reachable term. For application and abstraction the
proof uses full β-congruence to select a branch inside the recursive call’s
continuation. The concrete checks below separately use leftmost evaluation.
[Definitions][defs] · [Theorems][thms]

## Checked traces

All examples use the pairing continuation `λx y z.z x y`. The identity
code is `0010`, and the two-bit suffix is `10`.

| Input source | Residual | Leftmost contractions | Result check |
| --- | --- | --- | --- |
| Identity | Nil | 34 | `HaltsIn`, pair of `λz.I` and Nil |
| Identity | `10 : Nil` | 34 | `HaltsIn`, pair of `λz.I` and the preserved `10 : Nil` |
| Identity | Ω | 34 | `runFor`, pair of `λz.I` and the preserved Ω |
| Open index `1` | Nil | 32 | `HaltsIn`, pair of `λz.(z false) true` and Nil |
| Application `I I` | Nil | 83 | `HaltsIn`, pair of `λz.I` and Nil |

The structural proof composes checked symbolic traces for `10`, `11`, `00`,
and `01`, following the four cases in the paper. `encode_reduces` identifies
the parser closure before its administrative applications are contracted.
The environment proof then reaches the source abstraction by induction on
its syntax. Both use the existing codec and reduction semantics.

```sh
lake build --wfail +Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Thms
make check CHECK_TARGETS='+Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Thms'
```

[doi]: https://doi.org/10.4230/DagSemProc.06051.4
[pdf]: https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06051/DagSemProc.06051.4/DagSemProc.06051.4.pdf
[defs]: ../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Dagstuhl/Defs.lean
[thms]: ../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Dagstuhl/Thms.lean
