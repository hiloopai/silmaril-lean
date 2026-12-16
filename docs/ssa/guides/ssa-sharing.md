# Sharing in Neel Krishnaswami’s SSA back-translation

**Neel Krishnaswami** wrote *λ_SSA, ordinary SSA, and the label calculus*
(`notes/ssa.md`) and the original Lean translations and proofs in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`. In §5 item 5 he asks
how to avoid copying a where-group for each label in §2.8 and a case
continuation for each arm in §4.2. The solutions and size proofs here
are new. The original translations and round trips remain unchanged.
See the [attribution and source pin](../../../NOTICES/KrishnaswamiSSA/README.md).

A recursive family can be compiled to **one block taking a sum tag**.
A lexical caller can reach that block by any of the original labels.
After conversion to strict SSA, the result is equivalent to the original
where-group and has size linear in the caller, the label term and the
two interfaces. No choice of nesting, dominance or termination proof is
required.

## Using the translation

Import [`Silmaril.SSA.SSASharing.Thms`](../../../Silmaril/SSA/SSASharing/Thms.lean).
The [definitions](../../../Silmaril/SSA/SSASharing/Defs.lean) are in
`SSA.Sharing`. For a label term `t : Lbl S Γ L M` and a lexical caller
`b : Rgn S Γ (leaves M)`, use

```lean
(link (M := M) (back t) (normalize b)).ssa
```

This has type `Ord.SRgn S Γ (leaves L)`. Omit `.ssa` for an ANF region
(`Ord.ARgn`). Use `.rgn` to view either form as lexical SSA. For a
label-calculus region `r : Reg S Γ L`, use `back r` directly.

1. `lower` adapts Krishnaswami’s `LTm.D`. A label product becomes a
   sum. A fixed point has one iteration body, with a tag selecting the
   entry on each trip. A stoup let sequences two computations. Explicit
   lets name projections’ injections and applications’ arguments before
   use. This avoids copying expressions by substitution.
2. `bind` adapts `Ord.ANFren`. For a case expression, `join` binds one
   continuation outside the scrutinee. Both arms end in `jump`. The
   block sees only the original labels. Iteration still becomes a
   recursive where-block. `normalize` applies this pass to lexical
   regions, retaining each existing where-group and its label list.
3. `back` binds the lowered computation to `route`, which dispatches
   the result to the leaves of the exit interface `L`. For a label term
   it expects one additional value of type `M.erase`.
4. `link` supplies that value. At each product in `M`, `withEntries`
   declares two forwarding blocks that inject left or right and jump
   to the parent. Common paths share their injections. At an arrow the
   caller uses the available label directly. At ⊤ there is no entry.

Use `enter` to observe a **single** leaf. Materializing `enter` separately
for every leaf would copy the body again. `link` embeds the whole caller
and body once. The translation can change the shape of recursive groups,
add jumps and introduce administrative lets.

## Correspondence with the source

| Claim in `notes/ssa.md` | Main declarations in `SSA.Sharing` |
| --- | --- |
| §2.8 (Flat), (B1) | `exitEquiv` packages the port’s inverse renamings on positions. The types of `back`, `enter` and `link` enforce typing. |
| (B2), regions | `tr_back` recovers the source after substituting `LTm.flat L`. `back_eqv` compares directly with `LTm.backRgn`. |
| (B2), label terms | `tr_back_lab` handles a free tag. `tab_back` recovers the record. `tr_enter` recovers every projected leaf. `enter_eqv` compares with `LTm.fam`. |
| (B3) | `back_tr` uses `Ren.ofLty`, the forward map of `exitEquiv`. |
| §4.2 (R2) | `tr_bind`, `bind_eqv`, `normalize_eqv`, `strict_eqv` cover both effects, including arbitrary case scrutinees and iterations. |
| §5 item 5 | `tr_link_back`, `link_normalize_eqv`, `strict_link_eqv` implement substitution of the entire family, also for callers with their own recursive blocks. |

The proofs use Krishnaswami’s *λ_iter, EEC with iteration, and the label
calculus* (`notes/lambda-iter-and-eec.md` §§4.2–4.3) and its companion
`notes/proofs.md` §§2.2, 6.8–6.9. In particular, `lower_eqv` and
`tr_route` reduce (B2) to `RoundTrip.C_D_dispatch` and
`RoundTrip.C_D_dispatch_lab`. The linking proof tracks the interpretation
of each old and new label as the scope grows. It uses nonrecursion for the
forwarders. A left leaf of a product lies after the right leaves in the
de Bruijn list, even when payload types coincide.

Equality is Krishnaswami’s `LEqv` and the inherited `Rgn.Eqv`. Only the
general-purpose `tr_link` asks for a dispatch equation for a user-supplied
body. `tr_link_back` proves it for the compiler. The optional
[model header](../../../Silmaril/SSA/SSASharing/Models/Thms.lean) applies
`Interp.sound_lab` to give equality of denotations for every interpretation
in an indexed Elgot Freyd category over a distributive cartesian base.

The non-case ANF clauses and corresponding proofs adapt
`lean/SSA/Ord/Strict.lean`. Other source dependencies include
`lean/SSA/Lex/{Flat,Back}.lean` and
`lean/SSA/Trans/{Defs,Dispatch,RoundTripLab}.lean`. For the original ANF
and strict conversion see Jad Elkhaleq Ghalayini and Neel Krishnaswami,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2),
Figures 23–26 and equations 19, 20 and 28. Reflection of inherited equality
into that paper’s presentation is a separate question.

## Size and limits

`rgnSize` counts expanded lexical constructors, operands, and one
declaration per block. `blockSum` enumerates positions independently of
payload type. References and primitive symbols have constant cost.
`tmSize` and `labSize` count constructors, including embedded expressions.
`interfaceSize` counts arrows, products and ⊤. `forks` counts products.

| Result | Size in constructors |
| --- | --- |
| `bind_size`, `bindCost_le` | Exactly `bindCost a + size r`, with `bindCost a ≤ 8 * tmSize a`. |
| `normalize_size`, `strict_size` | At most 8 and 64 times the lexical input size, respectively. |
| `back_size` | At most `24 * labSize u + 6 * interfaceSize L`, including exit dispatch. |
| `link_size` | Exactly `2 + 9 * forks M + size caller + size body`. |
| `whS_size`, `ssa_size` | Collecting strict blocks adds their declarations and bodies once. Strict conversion costs at most eight times the ANF size. |
| `link_normalize_size`, `strict_link_size` | Combine the preceding bounds for an arbitrary lexical caller. |

`fam_fix_size` and `fam_slet_size` quantify the original multiplicity.
The [examples](../../../Silmaril/SSA/SSASharing/Examples/Thms.lean)
compare a sequence of `n` cases using the same continuation of size `k`.
The original ANF has size `2^n * (10 + k) - 8`. The shared ANF has size
`14*n + 2 + k`. A two-entry mutually recursive loop with equal payload
types uses 88 constructors including its caller. The empty exit dispatcher
costs six.

These bounds exclude type annotations, index bit lengths, compiler running
time and dynamic execution cost. They apply to the generated SSA syntax.
Expanding it again with `Rgn.tr` or tabulating a record for the correctness
proof has no such bound here. Small inputs may grow.

## Verification

From the repository root, with its pinned Lean toolchain, run

```bash
set -eo pipefail
lake --wfail build +Silmaril.Proofs.SSA.SSASharing.Axioms
make check CHECK_TARGETS=+Silmaril.Proofs.SSA.SSASharing.Axioms
find Silmaril/{,Proofs/}SSA/SSASharing -name '*.lean' |
  sed 's/\.lean$//; s|/|.|g' |
  LEAN_NUM_THREADS=1 lake env xargs -P2 -I{} env SILMARIL_REPLAY_MODULE={} \
    lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
```

The [audit](../../../Silmaril/Proofs/SSA/SSASharing/Axioms.lean)
includes the examples, model corollaries and private proofs. It checks
transitive dependencies against the [standard axiom policy](../../../policy.toml).
The [replay driver](../../projects/compiler-explorer.md#kernel-replay-driver)
checks each module on top of its imports.
