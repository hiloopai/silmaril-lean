module

public import Silmaril.X86.Body.Defs
import Silmaril.X86.PureLeaf.Canonical.Thms
import Silmaril.Semantics.TranslationCeiling.Thms

public section

namespace Silmaril.Proofs.X86.Body

open Silmaril.X86 Silmaril.X86.Body Silmaril.X86.PureLeaf
open Silmaril.Machine
open Behaviour (Semantics)
open Silmaril.Semantics.TranslationCeiling

theorem checkView_iff {A V : Type*} [DecidableEq V] {view : A → Option V} {a b : A} :
    checkView view a b = true ↔ SharesView view a b := by
  cases ha : view a <;> cases hb : view b <;> simp [checkView, SharesView, ha, hb, eq_comm]

theorem viewEquiv_iff {A V : Type*} {view : A → Option V}
    (a b : {a : A // ∃ v, view a = some v}) :
    (viewEquiv view) a b ↔ SharesView view a.val b.val := by
  obtain ⟨v, hv⟩ := a.property
  change view a.val = view b.val ↔ SharesView view a.val b.val
  constructor
  · exact fun h => ⟨v, hv, h ▸ hv⟩
  · rintro ⟨value, ha, hb⟩
    exact ha.trans hb.symm

theorem refinement_comp_le {A B C Input Obs : Type*}
    {left : A → Contract Input Obs} {middle : B → Contract Input Obs}
    {right : C → Contract Input Obs} :
    (Contract.refinement left middle).comp (Contract.refinement middle right) ≤
      Contract.refinement left right :=
  observation_comp_le (fun _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => Set.Subset.rfl)

private theorem firstReturn_beh {exit : Word} {slot n : Nat} {initial final : MState}
    (run : FirstReturn exit slot n initial final) :
    (Ext.sem (fun _ => False)).Beh (exit, initial) (.returned final) := by
  induction run with
  | ret _ _ returned => exact Ext.beh_returned .refl returned
  | next _ _ _ _ retired _ ih => exact Semantics.Beh.of_reach (Ext.reach_of (.single retired)) ih

theorem observations_of_firstReturn {f : FunctionObject} (entry : Entry f)
    {n : Nat} {final : MState} {Obs : Type*}
    (run : FirstReturn entry.exit (entry.initial.core.read .rsp).toNat n entry.initial final)
    (observe : Behaviour.Outcome MState MState Ext.Fault → Obs) :
    entry.observations observe = {observe (.returned final)} := by
  have returned := firstReturn_beh run
  ext obs
  constructor
  · rintro ⟨outcome, run, rfl⟩
    have same := Semantics.Beh.unique Ext.sem_deterministic run returned
    rw [same]
    exact Set.mem_singleton _
  · intro h
    exact ⟨.returned final, returned, (Set.mem_singleton_iff.mp h).symm⟩

theorem observations_nonempty {f : FunctionObject} (entry : Entry f)
    {Obs : Type*} (observe : Behaviour.Outcome MState MState Ext.Fault → Obs) :
    (entry.observations observe).Nonempty := by
  obtain ⟨outcome, run⟩ := Semantics.Beh.exists (Ext.sem_progress (Exhausted := fun _ => False))
    (entry.exit, entry.initial)
  exact ⟨observe outcome, outcome, run, rfl⟩

theorem canonical_contract {f : FunctionObject} {domain : Canonical.Inputs → Prop}
    {result : Canonical.Inputs → BitVec 32} (correct : Canonical.CorrectOn f domain result)
    {Input : Type*} (calls : Input → Entry f) (inputs : Input → Canonical.Inputs)
    (matched : ∀ i, Canonical.inputs (calls i).initial.core = inputs i)
    (admitted : ∀ i, domain (inputs i)) :
    contract calls observeResult = fun i => {.returned (result (inputs i))} := by
  funext i
  have hi := matched i
  obtain ⟨_, final, run, _, value⟩ := correct.run (calls i).mapped (calls i).ready
    (hi ▸ admitted i)
  change (calls i).observations observeResult = _
  rw [observations_of_firstReturn (calls i) run observeResult]
  simp only [observeResult, value, hi]

private theorem validate_of_view {f : FunctionObject} {args : List Canonical.Arg}
    {expr : Canonical.Expr} (h : canonicalView args f = some expr) :
    Canonical.validate f args = .ok expr := by
  cases hv : Canonical.validate f args <;> simp_all [canonicalView, Except.toOption]

theorem canonical_sound {f g : FunctionObject} {Input : Type*} {args : List Canonical.Arg}
    (h : SharesView (canonicalView args) f g) (left : Input → Entry f) (right : Input → Entry g)
    (matched : ∀ i, Canonical.inputs (left i).initial.core =
      Canonical.inputs (right i).initial.core) :
    contract left observeResult = contract right observeResult := by
  obtain ⟨expr, hf, hg⟩ := h
  have correctF := Canonical.validate_sound (validate_of_view hf)
  have correctG := Canonical.validate_sound (validate_of_view hg)
  let inputs i := Canonical.inputs (right i).initial.core
  rw [canonical_contract correctF left inputs matched (fun _ => trivial),
    canonical_contract correctG right inputs (fun _ => rfl) (fun _ => trivial)]

end Silmaril.Proofs.X86.Body
