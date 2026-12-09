module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32CastDispatch

/-! # The production dispatcher on the direct `f32` ascription

The node is `f32CastAt s lo hl lc hc`, i.e. `(s : f32)` with an unsigned float literal `s`, and
the configuration is the production registry `configWith refs false`.

* `offer_none`: every registered lane (control, methods, memory, simd, gc, handlers, calls)
  declines the node with the state unchanged, for any recursion, environment and state.
* `elabDescWith_f32Cast`: one dispatcher step. Its premises are explicit: the recursion
  elaborates the literal to some `v'` on cell `1`, leaving the two-root store
  `[f32, float]`. The step then returns the ascription on the fresh cell `2`, with all three
  roots settled to `f32` (`f32CastStore`).
* `elabAt_f32Cast`, `elabWith_f32Cast`: the recursive dispatcher, at any fuel `fuel + 2` and at
  the production `dispatchFuel`. They assume the classifier premise
  `Literal.floatType s = .float` and the one-root entry store `[f32]`, and compose #9299's
  literal step with #9356's conversion equation.

**Not covered:** the negated spelling `(-s : f32)`, other entry stores, any claim that a given
finite spelling satisfies the classifier premise, and parsing (`Task.exprF32Lit` stays open).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem offer_none (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr) (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st : State) (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints) :
    ((forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane)
      (_acc : Option TypedInstr × Unit) => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (f32CastAt s lo hl lc hc) then
          return .done (some r, ())
        else
          return .yield (none, ())) env).run st) = .ok ((none, ()), st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.offer_none refs rec chk env st s lo hl lc hc

theorem elabDescWith_f32Cast (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr) (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st st1 : State) (v' : TypedInstr)
    (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (hrec : ((rec (.mk (.float s) lo hl)).run env).run st = .ok (v', st1))
    (hcell : v'.info.cells = #[1])
    (hstore : st1.store = { nodes := #[.root (.valtype ⟨.f32, none⟩), .root .float] }) :
    ((elabDescWith (configWith refs false) rec chk (f32CastAt s lo hl lc hc)).run env).run st =
      .ok (.mk (.cast v' (.ascribed .f32)) ⟨#[2], lc⟩ hc, { st1 with store := f32CastStore }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.elabDescWith_f32Cast
    refs rec chk env st st1 v' s lo hl lc hc hrec hcell hstore

theorem elabAt_f32Cast (refs : List (String × String × Bool)) (fuel : Nat)
    (env : ModuleEnv) (st : State) (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (ht : Literal.floatType s = .float)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabAt (configWith refs false) (fuel + 2) (f32CastAt s lo hl lc hc)).run env).run st =
      .ok (.mk (.cast (.mk (.float s) ⟨#[1], lo⟩ hl) (.ascribed .f32)) ⟨#[2], lc⟩ hc,
        { st with store := f32CastStore }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.elabAt_f32Cast
    refs fuel env st s lo hl lc hc ht hs

theorem elabWith_f32Cast (refs : List (String × String × Bool))
    (env : ModuleEnv) (st : State) (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (ht : Literal.floatType s = .float)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabWith (configWith refs false) (f32CastAt s lo hl lc hc)).run env).run st =
      .ok (.mk (.cast (.mk (.float s) ⟨#[1], lo⟩ hl) (.ascribed .f32)) ⟨#[2], lc⟩ hc,
        { st with store := f32CastStore }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.elabWith_f32Cast
    refs env st s lo hl lc hc ht hs

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch
