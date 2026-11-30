module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Defs
public import Silmaril.Semantics.FunctionBag.Thms
import Silmaril.Elf.Corpus.SqliteJulianDay.Thms
import Silmaril.X86.PureLeaf.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.Bag

open Silmaril.Elf.Corpus.SqliteJulianDay
open Silmaril.Elf.Corpus.SqliteJulianDay.Bag
open Silmaril.Semantics.FunctionBag
open Silmaril.X86 (MState Word)
open Silmaril.X86.PureLeaf

private theorem determinate {exit : Word} {slot n : Nat} {m a b : MState}
    (first : FirstReturn exit slot n m a) (second : FirstReturn exit slot n m b) : a = b := by
  induction first with
  | ret _ _ e =>
    cases second with
    | ret _ _ e' => exact Silmaril.X86.Ext.Outcome.returned.inj (e.symm.trans e')
  | next _ _ _ _ e _ ih =>
    cases second with
    | next _ _ _ _ e' _ =>
      cases Silmaril.X86.Ext.Outcome.retired.inj (e.symm.trans e')
      exact ih ‹FirstReturn exit slot _ _ _›

theorem validation (base slot : Nat) (exit : Word) :
    Validation (sameInterface slot) ((assembly slot).step (MachineStep base slot exit))
      ((registerIR slot).step (IRStep exit)) (Admitted base slot exit) Eq where
  covered := by
    rintro f before trace move after ⟨rfl, _, _, _⟩ ⟨member, _, _, rfl, rfl⟩
    exact ⟨member, fun _ h => h⟩
  handoff := by
    rintro _ _ _ _ _ _ _ ⟨_, _, _, _, h⟩
    cases h
  pointwise := by
    rintro f before other trace move after ⟨rfl, mapped, call, stack⟩ rfl
      ⟨member, _, first, rfl, rfl⟩
    have certified := check_registers_sound candidate_checks mapped call
    rw [stack] at certified
    have equal := determinate first certified
    exact ⟨after, ⟨member, equal, by simp [stack], rfl⟩, rfl⟩

theorem oneMember {raw : Silmaril.Formats.ELF.Bytes} {base slot : Nat} {exit : Word} {m : MState}
    (bound : LeafBound raw) (entry : Admitted base slot exit leaf m) :
    ∃ final,
      Run ((assembly slot).step (MachineStep base slot exit)) leaf m [⟨.load, slot, 8, false⟩] none final ∧
      Run (Step.Within (leafShape slot) ((registerIR slot).step (IRStep exit)))
        leaf m [⟨.load, slot, 8, false⟩] none final ∧
      final.core.read .rax = result (m.core.read .rdi) ∧ final.memory = m.memory := by
  obtain ⟨file, parsed, selected, _⟩ := bound
  have bound' : Bound raw object := by simp [Bound, parsed, selected]
  obtain ⟨final, first, value, memory⟩ := first_return bound' entry.2.1 entry.2.2.1
  rw [entry.2.2.2] at first
  have run : Run ((assembly slot).step (MachineStep base slot exit))
      leaf m [⟨.load, slot, 8, false⟩] none final :=
    .returned ⟨by simp [leafShape], entry.2.1, first, rfl, rfl⟩
  obtain ⟨other, lifted, rfl, _, _⟩ :=
    Validation.lift (sameInterface slot) (validation base slot exit) run entry rfl
  exact ⟨final, run, lifted, value, memory⟩

end Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.Bag
