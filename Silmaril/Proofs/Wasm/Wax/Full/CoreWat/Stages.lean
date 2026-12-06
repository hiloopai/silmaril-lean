module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
-- `Std.Legacy.Range.forIn'` (the `for _ in [a:b]` loop) has a body that core does not expose to
-- `module` importers; the Wax parser's fuel loops use it, so the kernel needs it to reduce the
-- front end. This is the only core module whose body the front-end stage needs (minimal set,
-- found by elimination).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Reusable stage lemmas for discharging the `CoreWat` premises

* the front-end stage of `singletonSrc`, decided by the kernel from a `module` file;
* `isSingleI32Const m = true ↔ m = singleI32Const`, so a Bridge stage can be decided on `Bool`;
* `ok_of_toOption`, to turn a decided `toOption` equation into an `Except` equation.

Only the front-end stage is verified here. The later `decide +kernel` calls that would discharge
the premises (lowering, rendering, resolution, the Bridge projection) are not run yet and may
meet further visibility frontiers: other core bodies hidden from `module` importers (for
`parseTokens`'s closure alone there are 13, of which only `Std.Legacy.Range.forIn'` is needed
by the front end).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.CoreWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.CoreWat
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

theorem ok_of_toOption {ε α : Type} {e : Except ε α} {a : α} (h : e.toOption = some a) :
    e = .ok a := by
  cases e <;> simp_all [Except.toOption]

theorem eq_of_isSingleI32Const {m : Wasm.Module} (h : isSingleI32Const m = true) :
    m = singleI32Const := by
  obtain ⟨types, imports, tags, globals, memories, tables, funcs, data, elems, start, exports⟩ := m
  simp only [isSingleI32Const, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hi⟩, htg⟩, hg⟩, hm⟩, htb⟩, hd⟩, he⟩, hs⟩, hf⟩, hx⟩ := h
  subst ht hi htg hg hm htb hd he hs
  split at hf
  · rename_i f
    obtain ⟨fty, flocals, body⟩ := f
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hf
    obtain ⟨⟨hft, hfl⟩, hb⟩ := hf
    subst hfl
    split at hb
    · rename_i b hbody
      have hbody' : body = [Instr.intConst IntType.i32 b] := hbody
      have hb' : b = 7#32 := eq_of_beq hb
      subst hbody' hb'
      split at hx
      · rename_i fi
        have h1 : fty = ⟨⟨0, by decide⟩⟩ := Wasm.Idx.toNat_injective hft
        have h2 : fi = ⟨⟨0, by decide⟩⟩ := Wasm.Idx.toNat_injective (eq_of_beq hx)
        subst h1 h2
        rfl
      · cases hx
    · cases hb
  · cases hf

theorem isSingleI32Const_iff (m : Wasm.Module) :
    isSingleI32Const m = true ↔ m = singleI32Const :=
  ⟨eq_of_isSingleI32Const, fun h => h ▸ rfl⟩

set_option maxHeartbeats 4000000 in
theorem openConds_singleton :
    ((frontEnd {} singletonSrc.toUTF8).toOption.map Pipeline.openConds).map List.isEmpty =
      some true := by
  decide +kernel

theorem frontEnd_singleton :
    ∃ m, frontEnd {} singletonSrc.toUTF8 = .ok m ∧ Pipeline.openConds m = [] := by
  have h := openConds_singleton
  cases hf : frontEnd {} singletonSrc.toUTF8 with
  | error e =>
    rw [hf] at h
    cases h
  | ok m =>
    rw [hf] at h
    refine ⟨m, rfl, ?_⟩
    have h' : (Pipeline.openConds m).isEmpty = true := Option.some.inj h
    exact List.isEmpty_iff.mp h'

end Silmaril.Proofs.Wasm.Wax.Full.CoreWat
