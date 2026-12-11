module

public import Silmaril.Calculi.ForspITree.Observe

/-! # Tree observations are independent of the Forsp machine -/

public section
namespace Silmaril.Calculi.ForspITree.Proofs
open Forsp Elgot

variable {S D P W A B : Type} {spec : PrimSpec S D P W}
variable {p q : P} {s d : ListStore S D P W}
variable {k l : Reply S D P W → ITree.Tree (Event S D P W) A}
variable {u t : ITree.Tree (Event S D P W) A} {a b : A}

theorem sameRequest (h : ITree.vis (.prim p s) k = ITree.vis (.prim q d) l) :
    p = q ∧ s = d ∧ k = l := by
  have he := congrArg ITree.out h
  simp only [ITree.out_vis, Part.some_inj] at he
  obtain ⟨_, he, hk⟩ := ITree.Visible.vis.inj he
  obtain ⟨hp, hs⟩ := Event.prim.inj (eq_of_heq he)
  exact ⟨hp, hs, eq_of_heq hk⟩

theorem respondsVis : Responds spec (ITree.vis (.prim p s) k) u ↔
    ∃ r, spec p s r ∧ k r = u := by
  constructor
  · rintro ⟨q, d, l, r, he, hr, hu⟩
    obtain ⟨rfl, rfl, rfl⟩ := sameRequest he
    exact ⟨r, hr, hu⟩
  · rintro ⟨r, hr, hu⟩
    exact ⟨p, s, k, r, rfl, hr, hu⟩

theorem noRespondRet (h : Responds spec (ITree.ret a) u) : False :=
  let ⟨_, _, _, _, he, _⟩ := h
  ITree.ret_ne_vis _ _ _ he

theorem returnsRet : Returns spec (ITree.ret a) b ↔ a = b := by
  constructor
  · intro h
    rcases h.cases_head with he | ⟨_, hs, _⟩
    · exact ITree.ret_inj.mp he
    · exact (noRespondRet hs).elim
  · rintro rfl
    exact .refl

theorem returnsVis : Returns spec (ITree.vis (.prim p s) k) a ↔
    ∃ r, spec p s r ∧ Returns spec (k r) a := by
  constructor
  · intro h
    rcases h.cases_head with he | ⟨_, hs, ht⟩
    · exact (ITree.ret_ne_vis _ _ _ he.symm).elim
    · obtain ⟨r, hr, rfl⟩ := respondsVis.mp hs
      exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ht.head (respondsVis.mpr ⟨r, hr, rfl⟩)

theorem noReturnsBottom (h : Returns spec ITree.diverge a) : False := by
  rcases h.cases_head with he | ⟨_, ⟨_, _, _, _, he, _⟩, _⟩
  · exact ITree.ret_ne_diverge _ he.symm
  · exact ITree.vis_ne_diverge _ _ he.symm

theorem returnsBind (f : A → ITree.Tree (Event S D P W) B) (v : B) :
    Returns spec (t >>= f) v ↔ ∃ x, Returns spec t x ∧ Returns spec (f x) v := by
  constructor
  · intro h
    generalize he : (t >>= f) = tree at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing t with
    | refl =>
      rcases ITree.cases_visible t with rfl | ⟨x, rfl⟩ | ⟨_, e, k, rfl⟩
      · rw [ITree.diverge_bind] at he
        exact (ITree.ret_ne_diverge _ he.symm).elim
      · rw [show ITree.ret x = pure x from rfl, pure_bind] at he
        exact ⟨x, .refl, he ▸ .refl⟩
      · rw [ITree.vis_bind] at he
        exact (ITree.ret_ne_vis _ _ _ he.symm).elim
    | head hs ht ih =>
      rcases ITree.cases_visible t with rfl | ⟨x, rfl⟩ | ⟨_, e, k, rfl⟩
      · rw [ITree.diverge_bind] at he
        exact (noReturnsBottom (he ▸ ht.head hs)).elim
      · rw [show ITree.ret x = pure x from rfl, pure_bind] at he
        exact ⟨x, .refl, he ▸ ht.head hs⟩
      · cases e with
        | prim p s =>
          rw [← he, ITree.vis_bind] at hs
          obtain ⟨r, hr, heq⟩ := respondsVis.mp hs
          obtain ⟨x, hx, hv⟩ := ih heq
          exact ⟨x, returnsVis.mpr ⟨r, hr, hx⟩, hv⟩
  · rintro ⟨x, hx, hv⟩
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl => exact (pure_bind x f).symm ▸ hv
    | head hs _ ih =>
      obtain ⟨p, s, k, r, rfl, hr, rfl⟩ := hs
      rw [ITree.vis_bind, returnsVis]
      exact ⟨r, hr, ih⟩

end Silmaril.Calculi.ForspITree.Proofs
