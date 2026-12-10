module

public import Silmaril.Logic.HOL4.FromLem.Family.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms

@[expose] public section

/-! # Linked source assertions in the HOL4 family -/

namespace Silmaril.Logic.HOL4.FromLem.Family

open Lem Elaboration

variable (V : Supply) {w : World} (q : Claim w)

def claim : family.Assertion w.frag := sentence V q.term.close

/-- There is one empty assignment and one empty environment. -/
private theorem claim_in {T : Core.TypeModel} (M : Core.Model w.frag) :
    family.holds ⟨T, M⟩ (claim V q) ↔ q.term.value M Fin.elim0 = true := by
  rw [claim, sat_iff]
  exact ⟨fun h => h _ _, fun h δ ρ => by
    have e : δ = Fin.elim0 := funext fun i => i.elim0; subst δ
    have e : ρ = (fun i => i.elim0) := funext fun i => i.elim0; subst ρ; exact h⟩

theorem claim_iff (T : Core.TypeModel) :
    family.holds ⟨T, @w.model T⟩ (claim V q) ↔ @Claim.value _ T q = true :=
  claim_in V q (@w.model T)

/-- Adapter interpretations live in the designated runtime. -/
theorem claim_run_iff :
    family.holds ⟨w.types, w.runtime⟩ (claim V q) ↔ q.run = true :=
  claim_in V q w.runtime

theorem certificate {ps : List (Claim w)} (p : Certificate ps q) :
    (family.plain.room w.frag).Entails
      (sentence V '' {s | s ∈ (ps.map Claim.term).map Core.Term.close}) (claim V q) :=
  (entails_iff V _ _).1 (Certificate.entails p)

end Silmaril.Logic.HOL4.FromLem.Family
