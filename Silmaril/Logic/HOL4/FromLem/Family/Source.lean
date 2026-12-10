module

public import Silmaril.Logic.HOL4.FromLem.Family.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms

@[expose] public section

/-! # Linked source assertions in the HOL4 family -/

namespace Silmaril.Logic.HOL4.FromLem.Family

open Lem Elaboration

variable (V : Supply) {w : World} (q : Claim w)

def claim : family.Assertion w.frag := sentence V q.term.close

/-- In the linked definition model there is just one empty assignment
and one empty environment. No source label is assumed true. -/
theorem claim_iff (T : Core.TypeModel) :
    family.holds ⟨T, @w.model T⟩ (claim V q) ↔ @Claim.value _ T q = true := by
  rw [claim, sat_iff]
  exact ⟨fun h => h _ _, fun h δ ρ => by
    have e : δ = Fin.elim0 := funext fun i => i.elim0
    subst δ; have e' : ρ = (fun i => i.elim0) := funext fun i => i.elim0; subst ρ; exact h⟩

theorem certificate {ps : List (Claim w)} (p : Certificate ps q) :
    (family.plain.room w.frag).Entails
      (sentence V '' {s | s ∈ (ps.map Claim.term).map Core.Term.close}) (claim V q) :=
  (entails_iff V _ _).1 (Certificate.entails p)

end Silmaril.Logic.HOL4.FromLem.Family
