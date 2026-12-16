module

public import Silmaril.Dwarf.Bindings.CallData.Defs
import Silmaril.Dwarf.Bindings.Slice.Thms
import Silmaril.Proofs.Dwarf.Bindings.Result
import Silmaril.Proofs.Dwarf.Bindings.Transfer

public section
namespace Silmaril.Proofs.Dwarf.Bindings.CallData
open Silmaril.Dwarf Silmaril.Dwarf.Bindings Silmaril.Dwarf.Bindings.CallData
open Silmaril.Proofs.Dwarf.Bindings.Result

variable {s : Transfer.Snapshot} {t : Info.Target} {facts : Evidence}

private theorem compared {name v : Nat} (ok : compareExpression s t name v = .ok ()) :
    ∀ a, t.die.attribute name = some a → Transfer.ScalarTrue s t a v := by
  intro a ha
  simp [compareExpression, ha, bind_ok, ite_ok, throw, pure_ok] at ok
  exact Transfer.scalar_sound ok

theorem check_sound {arg : Transfer.Argument} {fact : Result (Option Pointee)}
    (ok : check s t arg fact = .ok ()) : DataTrue s t arg fact := by
  simp only [check, bind_ok, mapError_ok] at ok
  obtain ⟨e, he, ok⟩ := ok
  cases e with
  | none =>
    simp [ite_ok, pure_ok, throw] at ok
    exact .inl ⟨he, ok⟩
  | some obj =>
    simp only [bind_ok, mapError_ok, ite_ok, pure_ok, throw, reduceCtorEq, false_and,
      exists_false, and_false, false_or, or_false, Decidable.not_not] at ok
    obtain ⟨claim, size, width, ptr, _, addr, _, value, v, load, eq, _⟩ := ok
    subst v
    exact .inr ⟨obj, he, claim, by omega, by omega, width, ptr, compared addr, compared value, load⟩

theorem arguments_sound {site : CallSite} {ts : List Info.Target} {args : List Transfer.Argument}
    (ok : arguments s facts site ts args = .ok ()) :
    Transfer.ArgumentsTrue s site ts args ∧
      ∀ pair ∈ ts.zip args, DataTrue s pair.1 pair.2 (facts pair.2.die) := by
  induction ts generalizing args with
  | nil =>
    cases args with
    | nil => exact ⟨.nil, by simp⟩
    | cons _ _ => cases ok
  | cons t ts ih =>
    cases args with
    | nil => cases ok
    | cons a args =>
      simp only [arguments, bind_ok] at ok
      obtain ⟨_, passed, _, data, rest⟩ := ok
      obtain ⟨tail, all⟩ := ih rest
      refine ⟨.cons (Transfer.checkPassed_sound passed) tail, ?_⟩
      intro pair hp
      rcases List.mem_cons.mp hp with rfl | mem
      · exact check_sound data
      · exact all pair mem

theorem validate_sound {profile : Info.Profile} {pin : Info.Target} {key : CallKey}
    {truth : Result Transfer.Event} (ok : CallData.validate s profile pin key truth facts = .ok ()) :
    CallData.Correct s profile pin key truth facts := by
  simp only [CallData.validate, Transfer.validateUsing, bind_ok, mapError_ok, ite_ok, throw,
    reduceCtorEq, false_and, exists_false, and_false, false_or, or_false] at ok
  obtain ⟨xs, hx, e, he, site, found, _, agrees, t, ht, size, c, hc, eq, args⟩ := ok
  obtain ⟨_, rows, _, unique⟩ := (lookupCall_iff ..).mp found
  cases rows
  exact ⟨xs, e, site, t, Slice.collect_complete hx, he, unique, agrees,
    Projection.target_sound ht, size, eq ▸ Transfer.recoverCallee_sound hc, arguments_sound args⟩

end Silmaril.Proofs.Dwarf.Bindings.CallData
end
