module

public import Silmaril.Dwarf.Frame.Leaf.Defs
import Silmaril.Dwarf.Frame.Range.Thms

public section
namespace Silmaril.Proofs.Dwarf.Frame.Leaf

open Silmaril.Dwarf.Frame Silmaril.Dwarf.Frame.Leaf

variable {σ : Type} {m : Model σ}

private theorem execution {site : CallSite} {fuel : Nat} {s : σ} {states : List Interval}
    (h : walk m site fuel s = .ok states) : Execution m site s states := by
  induction fuel generalizing s states with
  | zero => cases h
  | succ fuel ih =>
    rw [walk] at h
    split at h
    · rename_i n final step
      split at h
      · cases Except.ok.inj h; exact .ret step (by assumption)
      · contradiction
    · rename_i n t step
      cases tail : walk m site fuel t with
      | error e => simp [tail, Except.map] at h
      | ok xs =>
        simp [tail, Except.map] at h
        subst states
        exact .advance step (ih tail)
    · contradiction

theorem sound {src : Eh.Source} {caller : σ} {start stop fuel : Nat}
    (h : Leaf.validate m src caller start stop fuel = .ok ()) :
    Leaf.Correct m src caller start stop := by
  unfold Leaf.validate at h
  split at h
  · rename_i n entry step
    split at h
    · rename_i target
      cases hw : walk m (m.site caller n entry) fuel entry with
      | error e => simp [hw, Except.bind] at h
      | ok xs =>
        simp only [hw, Except.bind] at h
        split at h
        · contradiction
        · contradiction
        · rename_i hv
          obtain ⟨s, desc, good⟩ := Eh.validateRange_sound hv
          exact ⟨n, entry, xs, s, step, target, execution hw, desc, good⟩
    · contradiction
  · contradiction

end Silmaril.Proofs.Dwarf.Frame.Leaf
