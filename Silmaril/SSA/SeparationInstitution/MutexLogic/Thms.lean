module

public import Silmaril.SSA.SeparationInstitution.MutexLogic.Defs
import Silmaril.Proofs.SSA.SeparationInstitution.MutexLogic

/-! # Soundness and translation of interleaving derivations -/

public section

namespace Silmaril.SSA.SeparationInstitution.MutexLogic

open CategoryTheory Silmaril.Logic

variable {A B : Signature vocabulary} {H : Set (Sentence A)} {s : Sentence A}

theorem bank_denote (M : Model semantics A) (l : Formula A) :
    (fun b => (bank l b).denote M.base) = Mutex.bank M.base.resource (l.denote M.base) :=
  Proofs.SSA.SeparationInstitution.MutexLogic.bank_denote M l

theorem exclusive_iff (M : Model semantics A) (l : Formula A) :
    (exclusive l).Satisfies M ↔ M.base.resource.sep (l.denote M.base) (l.denote M.base) = ∅ :=
  Proofs.SSA.SeparationInstitution.MutexLogic.exclusive_iff M l

theorem Derives.sound (h : Derives H s) : ((institution semantics).obj A).Entails H s :=
  Proofs.SSA.SeparationInstitution.MutexLogic.sound h

/-- Every finite prefix of every schedule in every model of the assumptions
is fault-free. At an exit the frame and shared invariant are restored. -/
theorem Derives.sound_run {i : Bool → Formula A} {p q : Formula A} {t : Term A}
    (h : Derives H (judgment i p t q)) (M : Model semantics A)
    (hM : ∀ a ∈ H, a.Satisfies M) {b : Bool} {F : Set M.base.resource.carrier}
    {w : M.base.resource.carrier}
    (hw : w ∈ M.base.resource.sep (M.base.resource.sep (p.denote M.base) F) ((i b).denote M.base))
    {z : Process.Config (t.eval M)} (run : Process.Reaches (t.eval M) ((t.eval M).start, b, w) z) :
    ¬ (t.eval M).fault z.1 z.2.1 z.2.2 ∧
      ∀ x, (t.eval M).exits z.1 x →
        z.2.2 ∈ M.base.resource.sep (M.base.resource.sep (q.denote M.base) F)
          ((i z.2.1).denote M.base) :=
  Process.Triple.sound (h.sound M hM) hw run

/-- A critical section uses two applications of framing and sequencing. -/
theorem Derives.critical {l p q : Formula A} {t : Term A}
    (he : Derives H (exclusive l))
    (hb : Derives H (judgment (bank l) (.sep l p) t (.sep l q))) :
    Derives H (judgment (bank l) p (critical t) q) :=
  Proofs.SSA.SeparationInstitution.MutexLogic.critical he hb

/-- Derivations themselves survive implementation of names by compound terms. -/
theorem Derives.map (h : Derives H s) (f : A ⟶ B) :
    Derives (Sentence.map f '' H) (s.map f) :=
  Proofs.SSA.SeparationInstitution.MutexLogic.map h f

theorem conservative (A : Separation.Signature) (H : Set (Separation.BaseSentence A))
    (p : Separation.BaseSentence A) :
    (Separation.baseInstitution.obj A).Entails H p ↔
      ((institution semantics).obj ((liftSign vocabulary).obj A)).Entails
        (Sentence.entails '' H) (.entails p) :=
  fromBase_entails_iff semantics (fun R => ⟨R, rfl⟩) A H p

end Silmaril.SSA.SeparationInstitution.MutexLogic
