module

public import Silmaril.Calculi.Forsp.Thms
public import Silmaril.Calculi.ForspTyped.Partial.Defs
import Silmaril.Proofs.Calculi.ForspTyped.Realization
import Silmaril.Proofs.Calculi.ForspTyped.Completeness

/-! # Executable adequacy and divergence -/

public section
namespace Silmaril.Calculi.ForspTyped.Partial.Proofs

open Forsp

variable {S D P W : Type} [DecidableEq S] {rules : Rules S W} {h : ListHandler S D P W}
variable {body : Obj S D P} {st : ListStore S D P W} {r r' : Outcome S D P W}

theorem executable :
    denote rules (graph h) body st r ↔
      ∃ n, run rules h n ⟨.code body, st, []⟩ = result r := by
  have terminal : (result r).terminal := by cases r <;> exact trivial
  constructor
  · intro hd
    obtain ⟨n, hn⟩ := realizes hd
    exact ⟨n, (run_terminal_iff terminal).mp ⟨n, Nat.le_refl n, hn⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨_, _, hr⟩ := (run_terminal_iff terminal).mpr hn
    exact complete hr

theorem unique (a : denote rules (graph h) body st r)
    (b : denote rules (graph h) body st r') : r = r' := by
  obtain ⟨n, hn⟩ := realizes a
  obtain ⟨m, hm⟩ := realizes b
  have eq := (hn.terminal_unique (by cases r <;> exact trivial) hm
    (by cases r' <;> exact trivial)).2
  cases r <;> cases r' <;> simp_all [result, Prod.ext_iff]

theorem empty_iff_diverges :
    (∀ r, ¬ denote rules (graph h) body st r) ↔
      Diverges rules (graph h) ⟨.code body, st, []⟩ := by
  rw [diverges_iff]
  constructor
  · intro empty n
    cases eq : run rules h n ⟨.code body, st, []⟩ with
    | more c => exact ⟨c, rfl⟩
    | done out => exact (empty (.ok out) (executable.mpr ⟨n, eq⟩)).elim
    | error e out => exact (empty (.error (e, out)) (executable.mpr ⟨n, eq⟩)).elim
  · intro inf r hd
    obtain ⟨n, hn⟩ := executable.mp hd
    obtain ⟨c, hc⟩ := inf n
    rw [hc] at hn
    cases r <;> cases hn

end Silmaril.Calculi.ForspTyped.Partial.Proofs
