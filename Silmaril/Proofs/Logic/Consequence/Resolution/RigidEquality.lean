module

public import Silmaril.Logic.Consequence.Resolution.RigidEquality.Defs
public import Silmaril.Logic.Consequence.Refutation.Defs
import Silmaril.Logic.Consequence.Resolution.Thms
import Silmaril.Logic.Smt.Euf.Thms

public section

namespace Silmaril.Proofs.Logic.Consequence.Resolution.RigidEquality

open Silmaril.Consequence
open Silmaril.Consequence.Resolution hiding Holds Rule
open Silmaril.Consequence.Resolution.RigidEquality
open Silmaril.Logic.Smt

theorem holds_eq {decls : Declarations} (model : Model decls) {x y sort : String}
    (hx : decls.lookup x = some sort) (hy : decls.lookup y = some sort) :
    Holds model (eq x y) ↔ model.Holds (atom hx hy).toSmt := by
  change (∃ (s : String) (hx' : decls.lookup x = some s) (hy' : decls.lookup y = some s),
    model.Holds (atom hx' hy').toSmt) ↔ _
  constructor
  · rintro ⟨s, hx', hy', h⟩
    cases Option.some.inj (hx.symm.trans hx')
    exact h
  · exact fun h => ⟨sort, hx, hy, h⟩

private theorem notSymm_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {c : Clause} (checked : checkNotSymm decls ps c = true)
    (premises : ∀ p ∈ ps, ClauseHolds (valuation model) p) :
    ClauseHolds (valuation model) c := by
  unfold checkNotSymm at checked
  split at checked
  · rename_i x y
    obtain ⟨sorted, reversed⟩ := Bool.and_eq_true_iff.mp checked
    have conclusion := of_decide_eq_true reversed
    subst c
    cases hx : decls.lookup x with
    | none => simp [compatible, hx] at sorted
    | some sort =>
      have hy : decls.lookup y = some sort := by simpa [compatible, hx] using sorted
      obtain ⟨literal, mem, diseq⟩ := premises _ (List.mem_singleton_self _)
      obtain rfl := List.mem_singleton.mp mem
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      change ¬ Holds model (eq x y) at diseq
      change ¬ Holds model (eq y x)
      rw [holds_eq model hx hy, Euf.Atom.holds_iff] at diseq
      rw [holds_eq model hy hx, Euf.Atom.holds_iff]
      exact fun h => diseq h.symm
  · contradiction

theorem checkTrans_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {c : Clause} (checked : checkTrans decls ps c = true)
    (premises : ∀ p ∈ ps, ClauseHolds (valuation model) p) :
    ClauseHolds (valuation model) c := by
  unfold checkTrans at checked
  split at checked
  · rename_i x y middle z
    split at checked
    · rename_i sort hy
      obtain ⟨join, hx, hz, rfl⟩ := of_decide_eq_true checked
      subst middle
      obtain ⟨_, hxy, xy⟩ := premises [eq x y] (by simp [eq])
      obtain ⟨_, hyz, yz⟩ := premises [eq y z] (by simp [eq])
      obtain rfl := List.mem_singleton.mp hxy
      obtain rfl := List.mem_singleton.mp hyz
      change Holds model (eq x y) at xy
      change Holds model (eq y z) at yz
      rw [holds_eq model hx hy, Euf.Atom.holds_iff] at xy
      rw [holds_eq model hy hz, Euf.Atom.holds_iff] at yz
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      change Holds model (eq x z)
      rw [holds_eq model hx hz, Euf.Atom.holds_iff]
      exact xy.trans yz
    · contradiction
  · contradiction

theorem locallySound (decls : Declarations) :
    (system decls).LocallySound (fun model : Model decls => ClauseHolds (valuation model)) := by
  intro model rule ps c checked premises
  cases rule with
  | propositional r => exact Resolution.locallySound (valuation model) r ps c checked premises
  | notSymm => exact notSymm_sound model checked premises
  | trans => exact checkTrans_sound model checked premises

theorem finish_unsat {decls : Declarations} {assertions : List SE}
    {lines : List (Line Rule Clause)} (checked : finish decls assertions lines = true) :
    Refutation.Unsat (Holds (decls := decls)) assertions := by
  obtain ⟨h, last⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨_, valid⟩ := Bool.and_eq_true_iff.mp h
  have derived : (system decls).linearDerives (assertions.map ([·])) [] :=
    ⟨lines, DerivationSystem.checkLines_iff.1 valid, of_decide_eq_true last⟩
  rw [DerivationSystem.linearDerives_eq] at derived
  intro model satisfies
  have premises : ∀ c ∈ assertions.map ([·]), ClauseHolds (valuation model) c := by
    intro c hc
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hc
    exact ⟨φ, List.mem_singleton_self _, satisfies φ hφ⟩
  obtain ⟨_, impossible, _⟩ :=
    DerivationSystem.derives_soundFor (locallySound decls) _ [] derived model premises
  exact List.not_mem_nil impossible

end Silmaril.Proofs.Logic.Consequence.Resolution.RigidEquality
