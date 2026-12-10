module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Defs

public section

namespace Silmaril.Logic.Isabelle.Logics.HOLCF.Proofs

open Institution.Metatheory (HolSig)

private theorem chain_injective (p q : HOLLight.Tm) (xs ys : List HOLLight.Tm)
    (h : HOL.chain xs p = HOL.chain ys q) : xs = ys ∧ p = q := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, Pure.Formula.trueprop.inj h⟩
    | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨hxy, ht⟩ := Pure.Formula.imp.inj h
      obtain ⟨he, hp⟩ := ih ys ht
      exact ⟨congrArg₂ List.cons (Pure.Formula.trueprop.inj hxy) he, hp⟩

theorem translate_injective {S : HolSig} : Function.Injective (HOL.translate (S := S)) := by
  intro a b h
  obtain ⟨hs, hc⟩ := chain_injective a.concl b.concl a.hyps.toList b.hyps.toList
    (congrArg Subtype.val h)
  refine Institution.Metatheory.HOL.Seq.ext ?_ hc
  ext x
  rw [← Finset.mem_toList, ← Finset.mem_toList, hs]

end Silmaril.Logic.Isabelle.Logics.HOLCF.Proofs
