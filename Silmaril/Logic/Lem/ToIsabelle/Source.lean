module

public import Silmaril.Logic.Lem.ToIsabelle.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms

@[expose] public section

/-! # Assertions and definitions of a linked Lem development -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core Elaboration Isabelle

variable (T : TypeModel) {w : World} (p : Claim w)

/-- Adding one linked definition commutes with evaluating its checked
Isabelle/HOL body. No claim is installed as a primitive. -/
theorem world_extend (k : Key) (s : Scheme) (t : Body w.frag s) :
    encodeTable (@(w.extend k s t).model T) = extend (define t) (encodeTable (@w.model T)) :=
  (extend_encode (define t) (@w.model T)).symm

theorem claim_valid_iff :
    (translate p.term.close).holds (expand ⟨T, @w.model T⟩) ↔ @Claim.value _ T p = true := by
  rw [satisfaction, restrict_expand]
  exact ⟨fun h => h Fin.elim0 (fun i => i.elim0), fun h δ xs => by
    cases (show δ = Fin.elim0 from funext fun i => i.elim0)
    cases (show xs = (fun i => i.elim0) from funext fun i => i.elim0); exact h⟩

/-- Extra premises must be justified in the linked definition model.
A lemma or theorem label carries no proof. -/
theorem claim_of_derives {L : Frame w.frag 0} {k : Nat} (h : L.Fits k p.term)
    {E : Set (Pure.Sentence L.sig)}
    (proof : Pure.Derives (Isabelle.HOL.axioms.obj L.sig ∪ E) [] [] h.sentence.val)
    (premises : ∀ δ q, q ∈ E → Pure.Valid (Isabelle.HOL.expand (L.model (@w.model T) δ)) q) :
    @Claim.value _ T p = true :=
  holds_of_derives h proof ⟨T, @w.model T⟩ premises Fin.elim0 (fun i => i.elim0)

end Silmaril.Logic.Lem.ToIsabelle
