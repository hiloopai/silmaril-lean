module

public import Silmaril.SSA.BasePreservation.JointExits.Defs

/-! Couple real actions and inhales from the larger heap. Choose exhale and
observation witnesses from the smaller heap, away from the frame. -/

public section

namespace SSA.BasePreservation.JointExits.Proofs
open Nom Ref SepAlg
variable {N : Type} [DecidableEq N] [Infinite N] {W : Type} [NomSepAlg N W]
  {X : Type} [Nominal N X] {S : Sig} {I : Model N S W}

private def Matched (u v : Set (Res N (X × W))) (g : W) (D : Finset N) : Prop :=
  ∃ (B : Finset N) (x : X) (h w : W), Join h g w ∧ Disjoint B D ∧ B ⊆ supp (x, h) ∧
    Res.mk B (x, h) ∈ u ∧ Res.mk B (x, w) ∈ v

private theorem pers {a : I.sig.Act} (hW : NomSepAlg.W1 N W) (ha : I.M.PersAct a)
    {h g w : W} (j : Join h g w) {u v : Set (Res N (I.sig.Ret a.kind × W))}
    (hu : I.M.step a h = some u) (hv : I.M.step a w = some v)
    (hn : v.Nonempty) (D : Finset N) : Matched u v g D := by
  obtain ⟨o, ho⟩ := hn
  obtain ⟨B, ⟨x, t⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (D ∪ (supp a ∪ supp w))
  let C := B ∩ supp (x, t)
  have hs : C ⊆ supp (x, t) := Finset.inter_subset_right
  have hc : Disjoint C (D ∪ (supp a ∪ supp w)) := hd.mono_left Finset.inter_subset_left
  rw [Finset.disjoint_union_right, Finset.disjoint_union_right] at hc
  have mem : Res.mk C (x, t) ∈ v := by rwa [Res.mk_inter_supp]
  have ok : I.M.step a h ≠ none := by rw [hu]; exact Option.some_ne_none _
  obtain ⟨p, hp⟩ := ha.frame ok j hv mem hs hc.2.1 hc.2.2
  obtain ⟨u', e, k⟩ := ha.move ok j hv mem hs hc.2.1 hc.2.2 hp (join_emp h) (join_emp p)
    (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
  rw [hu, Option.some.injEq] at e
  refine ⟨C, x, p, t, hp, hc.1, ?_, e ▸ k, mem⟩
  rw [supp_prod, hW _ _ _ hp, ← Finset.union_assoc, ← supp_prod] at hs
  rw [hW _ _ _ j] at hc
  intro b hb
  exact (Finset.mem_union.mp (hs hb)).resolve_right
    (fun k => Finset.disjoint_left.mp hc.2.2 hb (Finset.mem_union_right _ k))

private theorem choose {U : Fam N X W} {p r h : W} (hW : NomSepAlg.W1 N W)
    (j : Join r p h) (x : X) (hx : p ∈ U.sat x) (D : Finset N) :
    ∃ y, p ∈ U.sat y ∧ Disjoint (supp y \ (supp U ∪ supp h)) D := by
  let F := supp (𝔸 := N) U ∪ supp h
  obtain ⟨π, hf, hb⟩ := exists_fresh_perm (supp x \ F) F D Finset.sdiff_disjoint
  have fp : π • p = p := supp_supports _ _ fun i hi =>
    hf i (Finset.mem_union_right _ (by rw [hW _ _ _ j]; exact Finset.mem_union_right _ hi))
  have inU := Fam.smul_mem (π := π) (fun i hi => hf i (Finset.mem_union_left _ hi)) hx
  rw [fp] at inU
  refine ⟨_, inU, hb.mono_left ?_⟩
  intro i hi
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hi
  rw [supp_smul] at h₁
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h₁
  exact Finset.mem_map.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, fun k => h₂ (by change π u ∈ F; rwa [hf u k])⟩, rfl⟩

private theorem binders {h g w : W} (hW : NomSepAlg.W1 N W) (j : Join h g w) (U : Fam N X W)
    (y : X) (k : Disjoint (supp (𝔸 := N) y \ (supp U ∪ supp h)) (supp g)) :
    supp (𝔸 := N) y \ (supp U ∪ supp w) = supp y \ (supp U ∪ supp h) := by
  rw [hW _ _ _ j, ← Finset.union_assoc]
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  exact ⟨fun u => ⟨u.1, u.2.1⟩, fun u => ⟨u.1, u.2, Finset.disjoint_left.mp k
    (Finset.mem_sdiff.mpr ⟨u.1, fun t => (Finset.mem_union.mp t).elim u.2.1 u.2.2⟩)⟩⟩

private theorem exhale {U : Fam N X W} {h g w : W} (hW : NomSepAlg.W1 N W) (j : Join h g w)
    (hn : (exhaleSet U h).Nonempty) (D : Finset N) :
    Matched (exhaleSet U h) (exhaleSet U w) g D := by
  obtain ⟨_, x, r, p, j', hp, _⟩ := hn
  obtain ⟨y, hy, hd⟩ := choose hW j' x hp (D ∪ supp g)
  rw [Finset.disjoint_union_right] at hd
  obtain ⟨t, rt, pt⟩ := join_assoc (join_comm j') j
  refine ⟨supp y \ (supp U ∪ supp h), y, r, t, rt, hd.1, ?_, ⟨y, r, p, j', hy, rfl⟩,
    y, t, p, join_comm pt, hy, ?_⟩
  · rw [supp_prod]
    exact Finset.sdiff_subset.trans Finset.subset_union_left
  rw [binders hW j U y hd.2]

private theorem observe {U : Fam N X W} {h g w : W} (hW : NomSepAlg.W1 N W) (j : Join h g w)
    (hn : (observeSet U h).Nonempty) (D : Finset N) :
    Matched (observeSet U h) (observeSet U w) g D := by
  obtain ⟨_, x, r, p, j', hp, _⟩ := hn
  obtain ⟨y, hy, hd⟩ := choose hW j' x hp (D ∪ supp g)
  rw [Finset.disjoint_union_right] at hd
  obtain ⟨t, _, pt⟩ := join_assoc (join_comm j') j
  refine ⟨supp y \ (supp U ∪ supp h), y, h, w, j, hd.1, ?_, ⟨y, r, p, j', hy, rfl⟩,
    y, t, p, join_comm pt, hy, ?_⟩
  · rw [supp_prod]
    exact Finset.sdiff_subset.trans Finset.subset_union_left
  rw [binders hW j U y hd.2]

private theorem step {a : I.sig.Act} (hW : NomSepAlg.W1 N W)
    (loc : ∀ a, I.mach.LocalAct a) {h g w : W} (j : Join h g w)
    {u v : Set (Res N (I.sig.Ret a.kind × W))}
    (hu : I.M.step a h = some u) (hv : I.M.step a w = some v)
    (nu : u.Nonempty) (nv : v.Nonempty) (D : Finset N) : Matched u v g D := by
  have good (k : I.TAct a) := pers hW (I.tAct_persAct hW a k) j hu hv nv D
  obtain ⟨a, x⟩ := a
  cases a with
  | inl a => exact good (.inl (.loc (.base ⟨a, x⟩ (loc _))))
  | inr a =>
    cases a with
    | inhale => exact good (.inl (.inhale x))
    | new => exact good (.inl (.loc .new))
    | exhale t =>
      obtain rfl := (orFault_eq_some (O := exhaleSet (A := I.ty t) x h) hu).symm
      obtain rfl := (orFault_eq_some (O := exhaleSet (A := I.ty t) x w) hv).symm
      exact exhale hW j nu D
    | observe t =>
      obtain rfl := (orFault_eq_some (O := observeSet (A := I.ty t) x h) hu).symm
      obtain rfl := (orFault_eq_some (O := observeSet (A := I.ty t) x w) hv).symm
      exact observe hW j nu D

private theorem Running.next {c c' : I.T X} {B : Finset N} {h h' : W}
    (r : Running I c h) (s : I.M.Step c h B c' h') : Running I c' h' :=
  ⟨fun ⟨_, _, _, _,k,p,q⟩ => r.1 ⟨_, _, _, _,.step s k,p,q⟩,
   fun ⟨_, _, _, _,k,p,q⟩ => r.2 ⟨_, _, _, _,.step s k,p,q⟩⟩

private theorem Running.action {a : I.sig.Act} {f : I.sig.R a → I.T X} {h : W}
    (r : Running I (Tree.node a f) h) :
    ∃ u, I.M.step a h = some u ∧ u.Nonempty := by
  cases eq : I.M.step a h with
  | none => exact (r.1 ⟨_, h, a, f, .refl _ _, rfl, eq⟩).elim
  | some u =>
    exact ⟨u, rfl, Set.nonempty_iff_ne_empty.mpr
      (fun k => r.2 ⟨_, h, a, f, .refl _ _, rfl, eq.trans (congrArg some k)⟩)⟩

/-- Some run matches across extension, even if arbitrary observations or exhales
prevent any universal matching. We need only one-sided termination. -/
theorem exits (hW : NomSepAlg.W1 N W) (loc : ∀ a, I.mach.LocalAct a)
    {c : I.T X} {K : Finset N} (hc : Supports (↑K : Set N) c)
    {h g w : W} (j : Join h g w) (p : Running I c h) (q : Running I c w)
    (nd : ¬ I.M.Diverges c h) (D : Finset N) :
    ∃ B x u v, I.M.Exits c h B x u ∧ I.M.Exits c w B x v ∧ Join u g v ∧ Disjoint B D := by
  let goal := fun (c : I.T X) h w =>
    ∃ B x u v, I.M.Exits c h B x u ∧ I.M.Exits c w B x v ∧ Join u g v ∧ Disjoint B D
  by_contra fail
  apply nd
  refine ⟨fun c h => ∃ w, (∃ K : Finset N, Supports (↑K : Set N) c) ∧
    Join h g w ∧ Running I c h ∧ Running I c w ∧ ¬ goal c h w, ⟨w, ⟨K, hc⟩, j, p, q, fail⟩, ?_⟩
  rintro c h ⟨w, ⟨K, hc⟩, j, p, q, fail⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, f, rfl⟩
  · exact .inl rfl
  · exact (fail ⟨∅, x, h, w, .ret _ _, .ret _ _, j, Finset.disjoint_empty_left _⟩).elim
  obtain ⟨u, hu, nu⟩ := Running.action p
  obtain ⟨v, hv, nv⟩ := Running.action q
  obtain ⟨B, x, h', w', t, hd, hs, mu, mv⟩ := step hW loc j hu hv nu nv (D ∪ (K ∪ supp w))
  rw [Finset.disjoint_union_right, Finset.disjoint_union_right] at hd
  have small : Disjoint B (supp (𝔸 := N) h) := hd.2.2.mono_right (by
    rw [hW _ _ _ j]; exact Finset.subset_union_left)
  have big : B ⊆ supp (𝔸 := N) (x, w') := by
    rw [supp_prod, hW _ _ _ t, ← Finset.union_assoc, ← supp_prod]
    exact hs.trans Finset.subset_union_left
  have a₁ : I.M.Step (Tree.node a f) h B (f x) h' :=
    ⟨a, f, u, x, rfl, hu, mu, hs, ⟨K, hc, hd.2.1⟩, small, rfl⟩
  have a₂ : I.M.Step (Tree.node a f) w B (f x) w' :=
    ⟨a, f, v, x, rfl, hv, mv, big, ⟨K, hc, hd.2.1⟩, hd.2.2, rfl⟩
  refine .inr ⟨_, _, _, a₁, _, a₁.fs hc, t, Running.next p a₁, Running.next q a₂, ?_⟩
  rintro ⟨C, y, u, v, e, k, j, ha⟩
  exact fail ⟨_, y, u, v, .step a₁ e, .step a₂ k, j, Finset.disjoint_union_left.mpr ⟨hd.1, ha⟩⟩

end SSA.BasePreservation.JointExits.Proofs
