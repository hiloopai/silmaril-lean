module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Examples.Defs
public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.CTree
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.Named

public section

namespace Silmaril.Wasm.Wax.Full.PlainReadback.Examples

open Decompile.Param

/-- The two named fields, including the self-export and inferred signature,
satisfy the spelling, bracketing and field conditions from the backend input. -/
theorem demo_matches :
    ∃ o, Resolve.module_ {} demo = .ok o ∧ Matches demo o.payload ∧
      Bridge.toCoreModule o.payload = .ok (demoCore, {}) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.Named.demo_matches

theorem demo_readback :
    ∃ s, Wat.renderModule .plain demo = .ok s ∧ CoreWat.textCore s = some demoCore := by
  obtain ⟨_, _, h, hm⟩ := demo_matches
  obtain ⟨s, _, _, hs, hp, _, hv⟩ := readback h
  rw [hm] at hv; cases hv; exact ⟨s, hs, hp⟩

/-- Two bare fields with explicit type use. The proof composes the existing
individual type and function results without using the family module parse. -/
theorem ctree_fields (t : Wasm.IntType) (c : CTree t) :
    Fields (ctreeWaxTree t c) (ctreeFields t c) (cpassOuts t c) (cpassOuts t c) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.ctree_fields t c

/-- Production resolution and the field criterion for every depth, operator
and bit pattern in the i32 and i64 constant-tree family. -/
theorem ctree_matches (t : Wasm.IntType) (c : CTree t) :
    ∃ o, Resolve.module_ {} (ctreeLowered t c) = .ok o ∧
      Matches (ctreeLowered t c) o.payload :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.ctree_matches t c

end Silmaril.Wasm.Wax.Full.PlainReadback.Examples
