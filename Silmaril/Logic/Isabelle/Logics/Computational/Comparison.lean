module

public import Silmaril.Logic.Isabelle.Logics.CCL.Thms
public import Silmaril.Logic.Isabelle.Logics.LCF.Thms

/-! # Why CCL tagged pairs and LCF strict sums cannot be identified -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.Computational

/-- An injection on behaviors cannot preserve bottom and the left injection
simultaneously, even when the two translations of the payload and sum differ. -/
theorem no_strict_embedding (A B : DomainCat.{0})
    (payload : CCL.Program → A) (sum : CCL.Program ↪ LCF.StrictSum A B)
    (hp : payload (CCL.cls .bot) = ⊥) (hs : sum (CCL.cls .bot) = ⊥) :
    ¬ (∀ t, sum (CCL.cls (.inl t)) = LCF.inl (payload (CCL.cls t))) := by
  intro h
  have e : sum (CCL.cls (.inl .bot)) = ⊥ := by rw [h, hp]; rfl
  exact (CCL.Value.pair .tt .bot).not_bot (CCL.cls_eq.mp (sum.injective (e.trans hs.symm)))

end Silmaril.Logic.Isabelle.Logics.Computational
