module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32NegCastDispatch

/-! # The production dispatcher on the negated `f32` ascription

The node is `f32NegCastAt s li hi lop lo hl lc hc`, i.e. `(-s : f32)`: the shape
`Convert.floatLit .f32 b` has for a negative `b`, with explicit locations and hints. The
configuration is the production registry `configWith refs false`.

* `elabAt_negFloat`: from the one-root entry store `[f32]`, the dispatcher elaborates `-s` to
  the typed negation. Production `typeUnOp` keeps the operand's cell for `neg` on a `.float`
  literal, so the literal and the negation share cell `1`, and the store becomes `[f32, float]`.
* `offer_none`: every registered lane declines the negated cast with the state unchanged.
* `elabDescWith_f32NegCast`: one dispatcher step, under explicit premises on the recursion's
  result (cell `1`, store `[f32, float]`).
* `elabAt_f32NegCast`, `elabWith_f32NegCast`: the recursive dispatcher, at fuel `fuel + 3` and at
  production `dispatchFuel`. They assume the classifier premise and the one-root entry store. The
  result is the typed cast on cell `2`, with store `f32CastStore`.
* `elabWith_f32NegCast_bits`: the same for `s = floatMag 8 23 b.toNat` for every `b : BitVec 32`,
  with the classifier premise discharged by `floatType_f32` (#9370).

**Not covered:** lowering of the negated node, whether the spelling denotes the bits of `b`, and
parsing.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch

theorem elabAt_negFloat (cfg : Config) (n : Nat) (env : ModuleEnv) (st : State) (s : String)
    (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints) (ht : Literal.floatType s = .float)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabAt cfg (n + 2) (negFloatAt s li hi lop lo hl)).run env).run st =
      .ok (.mk (.unOp ⟨.neg, lop⟩ (.mk (.float s) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl,
        { st with store := { nodes := #[.root (.valtype ⟨.f32, none⟩), .root .float] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.elabAt_negFloat
    cfg n env st s li hi lop lo hl ht hs

theorem offer_none (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr) (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st : State) (s : String) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints) (lc : Loc)
    (hc : Hints) :
    ((forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane)
      (_acc : Option TypedInstr × Unit) => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (f32NegCastAt s li hi lop lo hl lc hc) then
          return .done (some r, ())
        else
          return .yield (none, ())) env).run st) = .ok ((none, ()), st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.offer_none
    refs rec chk env st s li hi lop lo hl lc hc

theorem elabDescWith_f32NegCast (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr) (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st st1 : State) (v' : TypedInstr)
    (s : String) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (hrec : ((rec (negFloatAt s li hi lop lo hl)).run env).run st = .ok (v', st1))
    (hcell : v'.info.cells = #[1])
    (hstore : st1.store = { nodes := #[.root (.valtype ⟨.f32, none⟩), .root .float] }) :
    ((elabDescWith (configWith refs false) rec chk (f32NegCastAt s li hi lop lo hl lc hc)).run env).run st =
      .ok (.mk (.cast v' (.ascribed .f32)) ⟨#[2], lc⟩ hc, { st1 with store := f32CastStore }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.elabDescWith_f32NegCast
    refs rec chk env st st1 v' s li hi lop lo hl lc hc hrec hcell hstore

theorem elabAt_f32NegCast (refs : List (String × String × Bool)) (fuel : Nat)
    (env : ModuleEnv) (st : State) (s : String) (li : Loc) (hi : Hints) (lop lo : Loc)
    (hl : Hints) (lc : Loc) (hc : Hints) (ht : Literal.floatType s = .float)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabAt (configWith refs false) (fuel + 3) (f32NegCastAt s li hi lop lo hl lc hc)).run env).run
        st =
      .ok (.mk (.cast (.mk (.unOp ⟨.neg, lop⟩ (.mk (.float s) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl)
          (.ascribed .f32)) ⟨#[2], lc⟩ hc,
        { st with store := f32CastStore }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.elabAt_f32NegCast
    refs fuel env st s li hi lop lo hl lc hc ht hs

theorem elabWith_f32NegCast (refs : List (String × String × Bool))
    (env : ModuleEnv) (st : State) (s : String) (li : Loc) (hi : Hints) (lop lo : Loc)
    (hl : Hints) (lc : Loc) (hc : Hints) (ht : Literal.floatType s = .float)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabWith (configWith refs false) (f32NegCastAt s li hi lop lo hl lc hc)).run env).run st =
      .ok (.mk (.cast (.mk (.unOp ⟨.neg, lop⟩ (.mk (.float s) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl)
          (.ascribed .f32)) ⟨#[2], lc⟩ hc,
        { st with store := f32CastStore }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.elabWith_f32NegCast
    refs env st s li hi lop lo hl lc hc ht hs

theorem elabWith_f32NegCast_bits (refs : List (String × String × Bool))
    (env : ModuleEnv) (st : State) (b : BitVec 32) (li : Loc) (hi : Hints) (lop lo : Loc)
    (hl : Hints) (lc : Loc) (hc : Hints)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabWith (configWith refs false)
        (f32NegCastAt (Decompile.Param.floatMag 8 23 b.toNat) li hi lop lo hl lc hc)).run env).run st =
      .ok (.mk (.cast (.mk (.unOp ⟨.neg, lop⟩
          (.mk (.float (Decompile.Param.floatMag 8 23 b.toNat)) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl)
          (.ascribed .f32)) ⟨#[2], lc⟩ hc,
        { st with store := f32CastStore }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.elabWith_f32NegCast_bits
    refs env st b li hi lop lo hl lc hc hs

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch
