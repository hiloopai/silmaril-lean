module

public import Silmaril.SSA.FeedbackMeet.Limits.Defs

/-! # One common return has the same feedback port on both inputs

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Limits.Proofs

open Ref BaseRuleRepair RecordSaturation
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}
open Nom SepAlg
variable {γ : I.env Γ}
variable {K : LTyR I Γ j} {U T M V B D : LTyR I Γ k}
    {r : RTm I Γ (.prod j k) (.lab k)} {c d : Parts I k}

variable {f g w w' : W} {X : LTyR I Γ l} {t : RTm I Γ l (.lab k)}
    {y : I.lab l} {H : Finset N}

private theorem keep (h : TypLab (close X) t (close (D.set .none)))
    (starts : c.accepts γ D) (step : I.M.Exits (t.den γ c.arg) w H y w')
    (fresh : Disjoint H (supp f ∪ supp g ∪ supp γ))
    (a : Join c.p f w) (b : Join c.q g w) (a' : Join d.p f w') (b' : Join d.q g w') :
    d.p ∈ (close X).at γ y ∧ d.q ∈ (close X).at γ y := by
  have aux {p u p' : W} (hp : p ∈ (close D).at γ c.arg) (j : Join p u w) (j' : Join p' u w')
      (sub : supp (𝔸 := N) u ⊆ supp f ∪ supp g) : p' ∈ (close X).at γ y := by
    have hg : p ∈ (close (D.set .none)).at γ c.arg := by
      simpa only [close, LTyR.at_star, LTyR.at_set] using hp
    obtain ⟨o, e, ok⟩ := (h γ c.arg).exits ((close X).supports_post γ) hg j step
      (fresh.mono_right (Finset.union_subset_union sub (Finset.Subset.refl _)))
    rwa [join_cancel e j'] at ok
  exact ⟨aux starts.1 a a' Finset.subset_union_left, aux starts.2 b b' Finset.subset_union_right⟩

theorem next (em : I.M.Equivariant)
    (typed : TypLab (close (K.prod (U.set .none))) r (close (D.set .none)))
    (ret : ReturnsTo r γ c d) (p : c.accepts γ D) : d.accepts γ U := by
  obtain ⟨f, g, w, u, a, b, a', b', _, _, _, run, out⟩ := ret
  obtain ⟨_, y, z, step, eq, fresh⟩ := run.exists_rep_disjoint em (supp f ∪ supp g ∪ supp γ)
  obtain ⟨ey, ez⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty (out.trans eq).symm).1
  subst y
  subst z
  have q := keep typed p step fresh a b a' b'
  change d.p ∈ (close (U.set .none)).at γ d.arg ∧ d.q ∈ (close (U.set .none)).at γ d.arg at q
  simpa only [Parts.accepts, close, LTyR.at_star, LTyR.at_set] using q

/-- Split the actual run before the two recursive ports are folded.
Both frames must choose the same port. The representative argument
extends Silmaril's RecordBasis.dispatch_overlap to a moving pair. -/
theorem calls (em : I.M.Equivariant) {v : RTm I Γ (.prod j (.prod k k)) (.lab k)}
    (typed : TypLab (close (K.prod ((U.set .none).prod (T.set .none)))) v (close (D.set .none)))
    (ret : ReturnsTo (split v) γ c d) (p : c.accepts γ D) :
    d.accepts γ U ∨ d.accepts γ T := by
  obtain ⟨f, g, w, u, a, b, a', b', _, _, _, run, out⟩ := ret
  let fold : RTm I Γ (.prod j k) (.lab (.prod j (.prod k k))) :=
    .pair (.fst .stoup) (.pair (.snd .stoup) (.snd .stoup))
  change I.M.Exits (Tree.bind (v.den γ c.arg) (fold.den γ)) _ _ _ _ at run
  obtain ⟨F, y, w', H, z, u', step, last, fresh, eq⟩ :=
    run.of_bind em ((v.funSupports_den γ).apply c.arg) (supp f ∪ supp g ∪ supp γ)
  obtain ⟨ez, eu⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty (out.trans eq).symm).1
  subst z
  subst u'
  let erase : I.lab (.prod j (.prod k k)) → I.lab (.prod j k) :=
    Sum.elim Sum.inl (Sum.elim Sum.inr Sum.inr)
  have send : fold.den γ y = Tree.ret (erase y) := by rcases y with s | (x | x) <;> rfl
  rw [send, Machine.exits_ret_iff] at last
  obtain ⟨_, arg, heap⟩ := last
  subst w'
  have q := keep typed p step (fresh.mono_left Finset.subset_union_left) a b a' b'
  rcases y with val | (x | x)
  · cases arg
  · have same : d.arg = x := Sum.inr.inj arg
    subst x
    change d.p ∈ (close (U.set .none)).at γ d.arg ∧ d.q ∈ (close (U.set .none)).at γ d.arg at q
    left
    simpa only [Parts.accepts, close, LTyR.at_star, LTyR.at_set] using q
  · have same : d.arg = x := Sum.inr.inj arg
    subst x
    change d.p ∈ (close (T.set .none)).at γ d.arg ∧ d.q ∈ (close (T.set .none)).at γ d.arg at q
    right
    simpa only [Parts.accepts, close, LTyR.at_star, LTyR.at_set] using q

end SSA.FeedbackMeet.Limits.Proofs
