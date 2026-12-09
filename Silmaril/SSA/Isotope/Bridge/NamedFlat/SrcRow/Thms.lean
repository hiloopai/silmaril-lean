module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.SrcRow.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.SrcRow

/-! # Source rows elaborate to open row certificates

**Elaboration under renaming** (`body_rename'`). Suppose two register maps
agree up to a slot renaming `ρ` on a body's free registers. Then the
body's elaborations agree up to that renaming. Binders lift `ρ` by
`Tm.up`.

**The source theorem** (`SrcRow.toORow_code'`). Take a source row that
passes the source check `wf` and whose typed elaboration succeeds. Then
its RTL body elaborates, with the capture-exposing names, to the code of
the resulting open row certificate (#8104).

For `r := f(a); p := v; rest`, the continuation `rest` is elaborated
twice: inline in the block, under `p`, `r` and the parameter, and on its
own, under `p` and the captures. The two agree up to the renaming
`inlineρ`: slot `0` stays slot `0`, and capture `j` moves from slot `j + 1`
to slot `j + 3`. The renaming is exactly the substitution that
`Flat.inlineC` applies with `capσ`. The source check supplies the
agreement, because:
- `rest` reads only `p` and the captures;
- `r` and the parameter are not captures.

**Carried certificate data.**
- `toORow_depth'`: the pending count is the source depth.
- `toORow_oneRequest'`: every segment is one-request.
- `toORow_enum'`: the explicit state types give enumeration intermediates.

The certificate is computed from source syntax and checked by the typing
checker `Body.check?`. It does not restate an SSA certificate.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase

universe v w

section Rename

variable {V K : Type w} {F : Type v} [DecidableEq V] {labels : Nat}

/-- **Elaboration commutes with slot renaming.** -/
theorem body_rename' (index : K → Option (Fin labels)) {n m : Nat} (ρ : Fin n → Fin m) {N₁ : Names V n}
    {N₂ : Names V m} (b : CFG.Body V K F) (h : ∀ x ∈ b.toRegion.fv, N₂ x = (N₁ x).map ρ) :
    body index N₂ b = (body index N₁ b).map (LambdaSSA.Flat.bsubst fun i => .bv (ρ i)) :=
  body_rename index ρ b h

end Rename

/-- An accepted capture-exposing elaboration elaborates every block body. -/
theorem elaborateCaptures_block' {V K : Type w} {F : Type v} [DecidableEq V] [DecidableEq K] {n : Nat}
    {graph : CFG V K F} {exits : List K} {captures : Fin n → V}
    {g : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateCaptures graph exits captures = some g) (j : Fin graph.blocks.length) :
    body (labelIndex graph.blocks exits) (captureNames captures graph.blocks[j].2.param) graph.blocks[j].2.body =
      some (g.block j) :=
  elaborateCaptures_block accepted j

namespace SrcRow

variable {V K : Type w} [DecidableEq V] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {c exits blocks : Nat}
  (index : K → Option (Fin (blocks + exits))) (captures : Fin c → V) (β : BoundCtx (Ty α) c)
  (R : Fin blocks → Ty α) (D : Fin exits → Ty α)

/-- **A checked source row elaborates to its open row certificate.** -/
theorem toORow_code' (src : SrcRow V K Φ α) (param : V) (A : Ty α) {o : ORowChain Φ β R D A}
    (hwf : src.wf (Finset.univ.image captures) param = true) (h : toORow index captures β R D param A src = some o) :
    NamedFlat.body index (captureNames captures param) src.body = some o.code :=
  toORow_code index captures β R D src param A hwf h

/-- **The pending count is the source depth.** -/
theorem toORow_depth' (src : SrcRow V K Φ α) (param : V) (A : Ty α) {o : ORowChain Φ β R D A}
    (h : toORow index captures β R D param A src = some o) : o.mids.length = src.depth :=
  toORow_depth index captures β R D src param A h

theorem toORow_oneRequest' (src : SrcRow V K Φ α) (param : V) (A : Ty α) {o : ORowChain Φ β R D A}
    (hwf : src.wf (Finset.univ.image captures) param = true) (h : toORow index captures β R D param A src = some o) :
    o.OneRequest :=
  toORow_oneRequest index captures β R D src param A hwf h

theorem toORow_enum' (src : SrcRow V K Φ α) (param : V) (A : Ty α) {o : ORowChain Φ β R D A}
    (he : src.EnumStates) (h : toORow index captures β R D param A src = some o) : o.Enum :=
  toORow_enum index captures β R D src param A he h

end SrcRow

end Silmaril.Isotope.Bridge.NamedFlat
