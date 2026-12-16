module

public import Silmaril.Machine.CallingConvention.Hoare.Functions

/-! # Eliminating the quantifier over encodings with the entry snapshot -/

public section

namespace Silmaril.Proofs.Machine.CallingConvention.Hoare

open Silmaril.Machine.CallingConvention.Hoare
open Silmaril.Logic.Hoare

universe u
variable {S E : Type u} {R W B : Type*}
  (cc : Silmaril.Machine.CallingConvention R) (v : View S R W B) (p : Policy S R E)

theorem snapshot_iff (run : S → Fragment.Behavior (S ⊕ E)) (fault nonprogress : Prop)
    (g : Input cc S W) (q : Result cc W B ⊕ E → Prop) :
    ((representation cc v p).encodable g ∧ ∀ x, Entry cc v p g x →
      (run x).all fault nonprogress (fun z => Entry cc v p g x ∧ (representation cc v p).accepts g q x z)) ↔
      Entry cc v p g g.before ∧ (run g.before).all fault nonprogress (checkExit cc v p g.before q) := by
  constructor
  · rintro ⟨enc, all⟩
    have e := encodable_iff.mp enc
    rw [← accepts_eq cc v p g]
    exact ⟨e, (run _).all_mono _ _ (fun _ ok => ok.2) (all _ e)⟩
  · rintro ⟨e, all⟩
    refine ⟨⟨_, e⟩, fun x ex => ?_⟩
    rw [← accepts_eq cc v p g, ex.before_eq] at all
    exact (run _).all_mono _ _ (fun _ ok => ⟨ex, ok⟩) all

end Silmaril.Proofs.Machine.CallingConvention.Hoare
