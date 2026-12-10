module

public import Silmaril.Calculi.ForspTyped.Defs
public import Silmaril.Calculi.ForspTyped.Partial.Thms
import Silmaril.Proofs.Calculi.ForspTyped.Fundamental
import Silmaril.Proofs.Calculi.ForspTyped.Representation

/-! # Deterministic adequacy, safety and ground observations -/

public section
namespace Silmaril.Calculi.ForspTyped.Proofs

open Forsp.Reference
open Forsp (graph)

variable {Γ Δ : Ctx} {s t : Shape} {body : Value} {st : State}
variable {x : Env Γ × s.Meaning}

theorem adequacy (p : Code Γ s Δ t) (hb : Relabel p.erase body)
    (h : Related Γ s x st) :
    ∃ out, Silent st.world out.world ∧ Related Δ t (p.denote x) out ∧
      ∀ r, (∃ n, Forsp.run rules handler n ⟨.code body, st, []⟩ = Partial.result r) ↔
        r = .ok out := by
  obtain ⟨out, hd, hw, ho⟩ := fundamental p hb h
  refine ⟨out, hw, ho, fun r => ?_⟩
  rw [← Partial.executable]
  exact ⟨fun g => Partial.unique g hd, fun eq => eq.symm ▸ hd⟩

theorem type_safety (typed : WellTyped Γ s body Δ t) (hs : HasShape Γ s st) :
    ∃ out N, HasShape Δ t out ∧ Silent st.world out.world ∧
      Forsp.run rules handler N ⟨.code body, st, []⟩ = .done out ∧
      ∀ n, Forsp.run rules handler n ⟨.code body, st, []⟩ = .done out ∨
        ∃ c, Forsp.run rules handler n ⟨.code body, st, []⟩ = .more c ∧
          Forsp.run rules handler N c = .done out := by
  obtain ⟨p, hb⟩ := typed
  obtain ⟨x, h⟩ := hs
  obtain ⟨out, hd, hw, ho⟩ := fundamental p hb h
  obtain ⟨N, hN⟩ := Partial.executable.mp hd
  change Forsp.run _ _ _ _ = .done out at hN
  refine ⟨out, N, ⟨_, ho⟩, hw, hN, fun n => ?_⟩
  have hn : Forsp.run rules handler (n + N) ⟨.code body, st, []⟩ = .done out := by
    rw [Nat.add_comm, Forsp.run_add, hN]
  rw [Forsp.run_add] at hn
  cases eq : Forsp.run rules handler n ⟨.code body, st, []⟩ <;> rw [eq] at hn
  · exact .inr ⟨_, rfl, hn⟩
  · exact .inl hn
  · cases hn

private theorem ground_value {a : Ty} (hg : a.Ground) {x y : a.Meaning} {v : Value}
    (hx : a.Rel x v) (hy : a.Rel y v) : x = y := by
  cases a with
  | fn => exact hg.elim
  | nil => rfl
  | num | atom => subst v; cases hy; rfl
  | bool => subst v; cases x <;> cases y <;> first | rfl | cases hy
  | pair a b =>
    obtain ⟨_, _, _, rfl, hxl, hxr⟩ := hx
    obtain ⟨_, _, _, eq, hyl, hyr⟩ := hy
    cases eq
    exact Prod.ext (ground_value hg.1 hxl hyl) (ground_value hg.2 hxr hyr)
termination_by structural a

theorem ground_unique {s : Shape} (hg : s.Ground) {x y : s.Meaning} {stack : List Value}
    (hx : s.Rel x stack) (hy : s.Rel y stack) : x = y := by
  cases s with
  | nil => rfl
  | cons a s =>
    obtain ⟨_, _, rfl, hv, ht⟩ := hx
    obtain ⟨_, _, eq, hv', ht'⟩ := hy
    cases eq
    exact Prod.ext (ground_value hg.1 hv hv') (ground_unique hg.2 ht ht')
termination_by structural s

theorem ground_iff (p : Code Γ s Δ t) (hb : Relabel p.erase body)
    (h : Related Γ s x st) (hg : t.Ground) (y : t.Meaning) :
    (p.denote x).2 = y ↔ ∃ n out, Forsp.run rules handler n ⟨.code body, st, []⟩ = .done out ∧
      t.Rel y out.stack := by
  obtain ⟨out, _, ho, run⟩ := adequacy p hb h
  constructor
  · intro eq
    obtain ⟨n, hn⟩ := (run _).mpr rfl
    exact ⟨n, out, hn, eq ▸ ho.2⟩
  · rintro ⟨n, out', hn, hy⟩
    cases (run (.ok out')).mp ⟨n, hn⟩
    exact ground_unique hg ho.2 hy

end Silmaril.Calculi.ForspTyped.Proofs
