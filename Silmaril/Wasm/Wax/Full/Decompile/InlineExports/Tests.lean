module

import Silmaril.Wasm.Wax.Full.Decompile.InlineExports.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.InlineExports.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.InlineExports.Tests

-- A private slot, repeated named and bare exports, an intervening memory and a mutable global.
private def source := "const _skip: i32 = 0;
#[export = \"z\"] #[export] #[export = \"a\"] const g: i32 = 7;
#[export] memory mem: i32 [1];
#[export = \"next\"] let h: i32 = 9;"

private def compiled : Option Wasm.Module := do
  let p ← (parseString source).toOption
  (RoundTrip.compileCore p).toOption

#guard match (compiled.getD {}).exports with
  | [⟨"z", .global i⟩, ⟨"g", .global j⟩, ⟨"a", .global k⟩,
      ⟨"mem", .memory m⟩, ⟨"next", .global n⟩] =>
    [i.toNat, j.toNat, k.toNat, m.toNat, n.toNat] == [1, 1, 1, 0, 2]
  | _ => false

-- A descending pair rules out every source in the profile.
example {p : Module Loc} {m : Wasm.Module} (hp : PlainInlineI32 p)
    (i j : Wasm.GlobalIdx) (hij : j.toNat < i.toNat)
    (he : m.exports = [⟨"b", .global i⟩, ⟨"a", .global j⟩]) :
    RoundTrip.compileCore p ≠ .ok m := by
  intro h
  have hs := compileCore hp h
  rw [he, List.pairwise_cons] at hs
  exact Nat.not_le_of_lt hij (hs.1 _ (List.mem_singleton_self _) i j rfl rfl)

end Silmaril.Wasm.Wax.Full.Decompile.InlineExports.Tests
