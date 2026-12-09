module

public import Silmaril.X86.Body.Defs
import Silmaril.Proofs.X86.Body.Basic

public section

namespace Silmaril.X86.Body

open PureLeaf
open Silmaril.Machine

theorem checkView_iff {A V : Type*} [DecidableEq V] {view : A → Option V} {a b : A} :
    checkView view a b = true ↔ SharesView view a b :=
  Proofs.X86.Body.checkView_iff

/-- Close a `SharesView view a b` goal by kernel reduction of `checkView`.
Two failed projections produce `checkView = false`; this tactic never
manufactures a witness from them. The goal must be elaborated; pass the view
and objects explicitly if inference cannot determine the types. -/
macro "body_eq_check" : tactic =>
  `(tactic| exact checkView_iff.mp (by decide +kernel))

theorem viewEquiv_iff {A V : Type*} {view : A → Option V}
    (a b : {a : A // ∃ v, view a = some v}) :
    (viewEquiv view) a b ↔ SharesView view a.val b.val :=
  Proofs.X86.Body.viewEquiv_iff a b

/-- Ext listings retain enough information to recover the bytes, even with
the origin reset to zero. -/
theorem bytes_eq_of_relativeListing {a b : Decompile.Region}
    (h : SharesView relativeListing a b) : a.bytes = b.bytes := by
  obtain ⟨_, ha, hb⟩ := h
  exact (Decompile.Region.decode?_covers (r := ⟨0, a.bytes⟩) ha).symm.trans
    (Decompile.Region.decode?_covers (r := ⟨0, b.bytes⟩) hb)

/-- Sound equivalences for one interpretation remain sound when joined in
the setoid lattice, which closes the union under equivalence. -/
theorem sup_sound {A Value : Type*} {interpret : A → Value} {r s : Setoid A}
    (hr : r ≤ Setoid.ker interpret) (hs : s ≤ Setoid.ker interpret) :
    r ⊔ s ≤ Setoid.ker interpret :=
  sup_le hr hs

/-- At a common scenario type, matching intermediate contracts compose in
the direction of inclusion. -/
theorem Contract.refinement_comp_le {A B C Input Obs : Type*}
    {left : A → Contract Input Obs} {middle : B → Contract Input Obs}
    {right : C → Contract Input Obs} :
    (refinement left middle).comp (refinement middle right) ≤ refinement left right :=
  Proofs.X86.Body.refinement_comp_le

theorem Contract.project_mono {Input Obs Obs' : Type*} (f : Obs → Obs') :
    Monotone (project f : Contract Input Obs → Contract Input Obs') :=
  fun _ _ h i => Set.image_mono (h i)

theorem Contract.transport {Input Input' Obs : Type*}
    {a b : Contract Input Obs} (h : a ≤ b) (map : Input' → Input) :
    a ∘ map ≤ b ∘ map :=
  fun i => h (map i)

theorem contract_project {f : FunctionObject} {Input Obs Obs' : Type*}
    (calls : Input → Entry f) (observe : Behaviour.Outcome MState MState Ext.Fault → Obs)
    (project : Obs → Obs') :
    Contract.project project (contract calls observe) = contract calls (project ∘ observe) := by
  funext i
  exact Set.image_image _ _ _

theorem Entry.observations_nonempty {f : FunctionObject} (entry : Entry f)
    {Obs : Type*} (observe : Behaviour.Outcome MState MState Ext.Fault → Obs) :
    (entry.observations observe).Nonempty :=
  Proofs.X86.Body.observations_nonempty entry observe

/-- A witnessed finite first return fixes the complete modeled outcome
before projection. The run premise also retains the exact data trace. -/
theorem Entry.observations_of_firstReturn {f : FunctionObject} (entry : Entry f)
    {n : Nat} {final : MState} {Obs : Type*}
    (run : FirstReturn entry.exit (entry.initial.core.read .rsp).toNat n entry.initial final)
    (observe : Behaviour.Outcome MState MState Ext.Fault → Obs) :
    entry.observations observe = {observe (.returned final)} :=
  Proofs.X86.Body.observations_of_firstReturn entry run observe

/-- Use a separately proved canonical result spec on admitted scenarios.
The result is the sole projected machine outcome at each scenario. -/
theorem canonical_contract {f : FunctionObject} {domain : Canonical.Inputs → Prop}
    {result : Canonical.Inputs → BitVec 32} (correct : Canonical.CorrectOn f domain result)
    {Input : Type*} (calls : Input → Entry f) (inputs : Input → Canonical.Inputs)
    (matched : ∀ i, Canonical.inputs (calls i).initial.core = inputs i)
    (admitted : ∀ i, domain (inputs i)) :
    contract calls observeResult = fun i => {.returned (result (inputs i))} :=
  Proofs.X86.Body.canonical_contract correct calls inputs matched admitted

/-- Successful equality of canonical expressions gives equal projected
outcomes when the two admitted calls supply equal canonical inputs. -/
theorem canonical_sound {f g : FunctionObject} {Input : Type*} {args : List Canonical.Arg}
    (h : SharesView (canonicalView args) f g) (left : Input → Entry f) (right : Input → Entry g)
    (matched : ∀ i, Canonical.inputs (left i).initial.core =
      Canonical.inputs (right i).initial.core) :
    contract left observeResult = contract right observeResult :=
  Proofs.X86.Body.canonical_sound h left right matched

end Silmaril.X86.Body
