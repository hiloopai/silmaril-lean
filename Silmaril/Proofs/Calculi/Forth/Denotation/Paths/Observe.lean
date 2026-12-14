module

public import Silmaril.Calculi.Forth.Denotation.Paths.Defs

/-! # Relational observations of return, request and bind -/

public section
namespace Silmaril.Calculi.Forth.Denotation.Proofs
open Effects Elgot

variable {A P W B C : Type} {spec : PrimSpec A P W}
variable {p q : P} {s t : Store A W}
variable {k l : Reply A W → ITree.Tree (Event A P W) B}
variable {u : ITree.Tree (Event A P W) B} {x y : B}

theorem sameRequest (h : ITree.vis (.prim p s) k = ITree.vis (.prim q t) l) :
    p = q ∧ s = t ∧ k = l := by
  have he := congrArg ITree.out h
  simp only [ITree.out_vis, Part.some_inj] at he
  obtain ⟨_, he, hk⟩ := ITree.Visible.vis.inj he
  obtain ⟨hp, hs⟩ := Event.prim.inj (eq_of_heq he)
  exact ⟨hp, hs, eq_of_heq hk⟩

theorem respondsVis : Responds spec (ITree.vis (.prim p s) k) u ↔
    ∃ a, spec p s a ∧ k a = u := by
  constructor
  · rintro ⟨q, t, l, a, he, ha, hu⟩
    obtain ⟨rfl, rfl, rfl⟩ := sameRequest he
    exact ⟨a, ha, hu⟩
  · rintro ⟨a, ha, hu⟩
    exact ⟨p, s, k, a, rfl, ha, hu⟩

theorem noResponse (h : Responds spec (ITree.ret x) u) : False :=
  let ⟨_, _, _, _, he, _⟩ := h
  ITree.ret_ne_vis _ _ _ he

theorem returnsRet : Returns spec (ITree.ret x) y ↔ x = y := by
  constructor
  · intro h
    rcases h.cases_head with he | ⟨_, hr, _⟩
    · exact ITree.ret_inj.mp he
    · exact (noResponse hr).elim
  · rintro rfl
    exact .refl

theorem returnsVis : Returns spec (ITree.vis (.prim p s) k) x ↔
    ∃ a, spec p s a ∧ Returns spec (k a) x := by
  constructor
  · intro h
    rcases h.cases_head with he | ⟨_, hr, ht⟩
    · exact (ITree.ret_ne_vis _ _ _ he.symm).elim
    · obtain ⟨a, ha, rfl⟩ := respondsVis.mp hr
      exact ⟨a, ha, ht⟩
  · rintro ⟨a, ha, ht⟩
    exact ht.head (respondsVis.mpr ⟨a, ha, rfl⟩)

theorem noReturnsBottom (h : Returns spec ITree.diverge x) : False := by
  rcases h.cases_head with he | ⟨_, ⟨_, _, _, _, he, _⟩, _⟩
  · exact ITree.ret_ne_diverge _ he.symm
  · exact ITree.vis_ne_diverge _ _ he.symm

theorem blockedVis : Blocked spec (ITree.vis (.prim p s) k) ↔ ¬ ∃ a, spec p s a := by
  constructor
  · rintro ⟨q, t, l, he, hn⟩
    obtain ⟨rfl, rfl, _⟩ := sameRequest he
    exact hn
  · exact fun hn => ⟨p, s, k, rfl, hn⟩

theorem blockedNoReturns (h : Blocked spec u) : ¬ Returns spec u x := by
  obtain ⟨p, s, k, rfl, hn⟩ := h
  rw [returnsVis]
  exact fun ⟨a, ha, _⟩ => hn ⟨a, ha⟩

theorem blockedNoDivergence (h : Blocked spec u) : ¬ MayDiverge spec u := by
  obtain ⟨p, s, k, rfl, hn⟩ := h
  rintro ⟨path, he, hp⟩
  rcases hp 0 with hr | ⟨hb, _⟩
  · obtain ⟨a, ha, _⟩ := respondsVis.mp (he ▸ hr)
    exact hn ⟨a, ha⟩
  · exact ITree.vis_ne_diverge _ _ (he.symm.trans hb)

theorem returnsBind (f : B → ITree.Tree (Event A P W) C) (v : C) :
    Returns spec (u >>= f) v ↔ ∃ b, Returns spec u b ∧ Returns spec (f b) v := by
  constructor
  · intro h
    generalize he : (u >>= f) = t at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing u with
    | refl =>
      rcases ITree.cases_visible u with rfl | ⟨b, rfl⟩ | ⟨_, e, k, rfl⟩
      · rw [ITree.diverge_bind] at he
        exact (ITree.ret_ne_diverge _ he.symm).elim
      · exact ⟨b, .refl, ((pure_bind b f).symm.trans he) ▸ .refl⟩
      · rw [ITree.vis_bind] at he
        exact (ITree.ret_ne_vis _ _ _ he.symm).elim
    | head hr ht ih =>
      rcases ITree.cases_visible u with rfl | ⟨b, rfl⟩ | ⟨_, e, k, rfl⟩
      · rw [ITree.diverge_bind] at he
        exact (noReturnsBottom (he ▸ ht.head hr)).elim
      · exact ⟨b, .refl, ((pure_bind b f).symm.trans he) ▸ ht.head hr⟩
      · cases e
        rw [← he, ITree.vis_bind, respondsVis] at hr
        obtain ⟨a, ha, hk⟩ := hr
        obtain ⟨b, hb, hv⟩ := ih hk
        exact ⟨b, returnsVis.mpr ⟨a, ha, hb⟩, hv⟩
  · rintro ⟨b, hb, hv⟩
    induction hb using Relation.ReflTransGen.head_induction_on with
    | refl => exact (pure_bind b f).symm ▸ hv
    | head hr _ ih =>
      obtain ⟨p, s, k, a, rfl, ha, rfl⟩ := hr
      rw [ITree.vis_bind, returnsVis]
      exact ⟨a, ha, ih⟩

end Silmaril.Calculi.Forth.Denotation.Proofs
