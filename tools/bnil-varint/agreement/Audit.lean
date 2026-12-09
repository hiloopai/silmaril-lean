module

import Lean
import Silmaril.Machine.BNIL.Agreement.Thms

open Lean Silmaril.Machine.BNIL.Agreement

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``get_eq, ``get_exec_iff, ``decoder_exec,
      ``measured_eq_ten_iff, ``exec_unique, ``execs_unique, ``length_exec_iff, ``length_execs_iff,
      ``fixture_exec, ``fixture_execs, ``length_eq, ``put_eq, ``put_tail, ``calls, ``covered, ``fixture_calls, ``linked_slots] do
    let used ← collectAxioms decl
    logInfo m!"{decl} depends on {used}"
    for name in used do
      unless allowed.contains name do
        throwError "{decl} depends on disallowed axiom {name}"

open Silmaril.Machine.BNIL

-- The length routine counts seven-bit groups even when the encoding uses a
-- full eighth payload bit in its last byte.
example : measured 0x7fffffffffffffff = 9 ∧ measured 0x8000000000000000 = 10 :=
  ⟨rfl, rfl⟩

-- Equal small budgets need not give equal outcomes. These examples hold for
-- arbitrary contents of the two uninspected slots.
example (a b : Silmaril.Machine.BNIL.Function) (s : State) :
    run ⟨#[putLL, a, b, lengthLL]⟩ ⟨[]⟩ 2 3 [0, 0] s 4 =
      .error "instruction budget exhausted" ∧
    run ⟨#[putHL, a, b, lengthHL]⟩ ⟨[]⟩ 2 3 [0, 0] s 4 = .ok (1, s) :=
  by
    simp only [run, Std.Legacy.Range.forIn_eq_forIn_range']
    exact ⟨rfl, rfl⟩

-- At address 0, only the first store (to 1) fits. The second check traps.
example (s : State) :
    putShort ⟨[⟨1, 1⟩]⟩ 0 0 128 s = .error s!"out-of-bounds access at {(0 : UInt64)} width {(1 : Nat)}" := rfl

-- An access failure is a semantic outcome even though exhaustion is excluded.
example (a b : Silmaril.Machine.BNIL.Function) (s : State) :
    Exec ⟨#[putHL, a, b, lengthHL]⟩ ⟨[⟨1, 1⟩]⟩ ⟨0, 0, [0, 128, 0]⟩ s
      (.error s!"out-of-bounds access at {(0 : UInt64)} width {(1 : Nat)}") := by
  refine ⟨10, ?_, ?_⟩
  · exact put_eq _ _ _ _ _ _ _ _ (by decide) (by decide) (.inr (.inr rfl))
  · intro h
    exact (by decide : some 'o' ≠ some 'i') (congrArg (List.head? ∘ String.toList) (Except.error.inj h))

-- Noncanonical 80 00 is a two-byte input. Even with the destination
-- overlapping both bytes, the store follows the two reads.
example (f : Silmaril.Machine.BNIL.Function) (sp : UInt64) :
    let s : State := {memory := storeBytes {} 0x1000 2 .little 0x80}
    let p : Program := ⟨#[putHL, f, getHL f, lengthHL]⟩
    Exec p ⟨[⟨0x1000, 8⟩]⟩ ⟨1, 2, [0x1000, 0x1000, sp]⟩ s
      (.ok (2, writeResult 1 0x1000 0 (readEvent 1 0x1001 0 (readEvent 1 0x1000 128 s)))) := by
  intro s p
  have input : ShortInput s 0x1000 128 0 := by
    simp [ShortInput, s, storeBytes, List.range_succ, byteAt, byteShift]
    rw [Std.HashMap.getElem_insert]
    simp
  exact (get_exec_iff p _ 1 0x1000 0x1000 sp s 128 0 (.inr (.inr rfl)) input _).mpr rfl
