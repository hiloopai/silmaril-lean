module

public import Silmaril.Proofs.SSA.PoolBisim.Stay
public import Silmaril.Proofs.SSA.PoolBisim.Local

/-!
# Matching the first thread action and reconnecting the remainder of the run

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs
open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {K : Finset 𝔸}

variable {D B N A : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {q : E.Q} {n : Nat} {p : Part 𝔸 W Fml}
  {c d : Tree (thrSigF 𝔸 Fml S).R X} {e : Tree.End 𝔸 Fml S X}
  {s : (side M sem E F K t).Q} {x y : RPos S E}

private theorem supports_treeOf (he : supp e ⊆ D) : Supports (↑D : Set 𝔸) (treeOf e) := by
  intro π hπ
  have hh := supports_iff_supp.2 he π hπ
  cases e with
  | inl x => exact (Tree.smul_ret π x).trans (congrArg Tree.ret (Sum.inl.inj hh))
  | inr f => exact (FsTree.smul_val π f).symm.trans (congrArg Subtype.val (Sum.inr.inj hh))

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- The token in the hole stays throughout the focused segment. -/
private theorem keeps_hole {u v : APos M sem E F K t}
    (hr : (M.asys (side M sem E F K t)).Reach u v) (ht : t ∈ u.1) :
    t ∈ v.1 ∧ v.2.2.2.pool.pool.val t = u.2.2.2.pool.pool.val t := by
  induction hr with
  | refl => exact ⟨ht, rfl⟩
  | tail _ tr ih =>
    rcases tr with ⟨w, B, w', _, _, _, _, hD, he⟩ | ⟨a, B, w, hm, _, hd, _, hD, _⟩
    · rw [hD, he]
      exact ⟨Finset.mem_union_left _ ih.1, ih.2⟩
    · rw [hD]
      refine ⟨Finset.mem_union_left _ ih.1, ?_⟩
      rcases hm.2.2 with ⟨s, hs, turn, _⟩ | ⟨N, l, _, move, _⟩
      · exact (turn.other hs (Finset.disjoint_right.1 hd ih.1)).trans ih.2
      · rw [move.pool_eq, ih.2]

/-- Old names missing on the replacement side can be made by the next edit.
    They are fresh for the passive pool and the entire environment state. -/
private theorem reserve (law : Laws M sem E F K) (ht : t ∈ K)
    (hpass : Supports (↑(K ∪ N) : Set 𝔸) (σ.hole t p.2))
    (hstate : Supports (↑(K ∪ N) : Set 𝔸) q) (hpriv : Disjoint B (K ∪ N))
    (hc : Supports (↑(K ∪ B) : Set 𝔸) c)
    (he : Tree.cut d = Tree.ret e) (he' : d = treeOf e)
    (hd : Disjoint A ((K ∪ N) ∪ (supp e ∪ supp p))) :
    ∃ J, Fresh E K (σ.setThr t d p) q (A ∪ J) ∧ Bound K J d c p := by
  let L : Finset 𝔸 := supp e ∪ supp p
  let D := (K ∪ N) ∪ L
  have hKD : K ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have hk : Known E D (σ.setThr t d p) q := by
    rw [← Cfg.setThr_setThr σ t ⊥ d (emp, p.2) p]
    refine ⟨law.env.mono hKD, Cfg.supports_setThr (hpass.mono (Finset.coe_subset.2
      Finset.subset_union_left)) (hKD ht) ?_ ?_, hstate.mono (Finset.coe_subset.2
      Finset.subset_union_left)⟩
    · rw [he']
      exact supports_treeOf (Finset.subset_union_left.trans Finset.subset_union_right)
    · exact supports_iff_supp.2 (Finset.subset_union_right.trans Finset.subset_union_right)
  have hdis : Disjoint (B \ L) D := Finset.disjoint_union_right.2
    ⟨hpriv.mono_left Finset.sdiff_subset, Finset.sdiff_disjoint⟩
  refine ⟨B \ L, ⟨D, hKD, hk, Finset.disjoint_union_left.2 ⟨hd, hdis⟩⟩, ?_⟩
  intro G hg hs hp
  have heG := Tree.supports_cut hs
  rw [he] at heG
  have hL : L ⊆ G := Finset.union_subset (supp_subset (Tree.supports_ret_iff.1 heG)) hp
  apply hc.mono
  apply Finset.coe_subset.2
  intro a ha
  rcases Finset.mem_union.1 ha with ha | ha
  · exact Finset.mem_union_left _ (hg ha)
  · by_cases h : a ∈ L
    · exact Finset.mem_union_left _ (hL h)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨ha, h⟩)

private theorem read_end {h : W} {k : Tok 𝔸 Fml}
    (hr : Focus M sem E F K t x (D, Tree.ret e, h, s))
    (ht : s.pool.pool.val t = some (⊥, (emp, k))) :
    x = (D, s.pool.setThr t (treeOf e) (h, k), s.state, s.budget) ∧
      Tree.cut (treeOf e) = Tree.ret e := by
  obtain ⟨D', σ, q, n⟩ := x
  obtain ⟨hk, eD, c, k', z, hv, he, eq, _⟩ := hr
  change s = Desk.mk (σ.hole t k') q n z at eq
  change σ.pool.val t = some (c, (h, k')) at hv
  subst s
  obtain rfl : D' = D := eD.symm
  obtain rfl : k' = k := congrArg (fun x => x.2.2)
    (Option.some.inj ((Cfg.hole_val σ t k').symm.trans ht))
  obtain rfl : c = treeOf e := Tree.cut_eq_ret (Cfg.supports_thr hk.2.pool hv).2.1 he.symm
  refine ⟨?_, he.symm⟩
  change (D', σ, q, n) = (D', (σ.hole t k').setThr t (treeOf e) (h, k'), q, n)
  rw [Cfg.fill_hole hv]

/-- At an end of the segment, restore the old action by one extra edit.
    No edit can interfere with the names allocated at this turn. -/
private theorem Pairing.match_end (j : Pairing M sem E F K t p c d s x y)
    {a : Tree (thrSigF 𝔸 Fml S).R X} {p₁ : Part 𝔸 W Fml}
    (hr : (small M sem E F K t).Reach x (D, σ, q, n))
    (hv : σ.pool.val t = some (a, p₁)) (he : Tree.cut a = Tree.ret e)
    (hd : Disjoint A D) :
    ∃ (w : RPos S E) (a' : Tree (thrSigF 𝔸 Fml S).R X) (J : Finset 𝔸),
      (small M sem E F K t).Reach y w ∧ w.2 = (σ.setThr t a' p₁, q, n) ∧
      (σ.setThr t a' p₁).AtEnd t ∧ Fresh E K (σ.setThr t a' p₁) q (A ∪ J) ∧ Bound K J a' a p₁ ∧
      ∀ R ⊆ A, Relation.ReflTransGen (Edit M sem p₁ R) a' a := by
  obtain ⟨⟨Da, r, h, s₁⟩, reach, hfoc⟩ := (project j.law).reach j.src hr
  obtain ⟨hknown, eD, a₀, k, z, hv₀, er, es, _⟩ := show Focus M sem E F K t _ _ from hfoc
  obtain rfl : Da = D := eD
  obtain ⟨rfl, rfl⟩ : a = a₀ ∧ p₁ = (h, k) := Prod.mk.inj (Option.some.inj (hv.symm.trans hv₀))
  have keep := (keeps_hole reach j.id).2.trans j.tok
  change s₁ = Desk.mk (σ.hole t k) q n z at es
  subst s₁
  obtain rfl : k = p.2 := congrArg (fun x => x.2.2)
    (Option.some.inj ((Cfg.hole_val σ t k).symm.trans keep))
  obtain ⟨B, N, run, eD⟩ := Machine.ARuns.of_reach reach
  have old := run.exits (er.trans he)
  have kn := j.src.known j.law j.id
  obtain ⟨B', e', new, off, link⟩ := j.half.exits _ K s subset_rfl kn.env kn.state j.fits
    B N e h _ old A
  obtain ⟨w, hw, focus, _⟩ := (embed j.law).reach j.dst new.runs.reach
  obtain ⟨ew, he'⟩ := read_end focus keep
  change w = (K ∪ B' ∪ N, (σ.hole t p.2).setThr t (treeOf e') (h, p.2), q, n) at ew
  rw [Cfg.hole, Cfg.setThr_setThr] at ew
  have pass := old.state_supports kn.env kn.state
  have loc := own_support j.law.world j.law.pers j.law.equiv j.law.invent old kn j.ok
  have ea : a = treeOf e := Tree.cut_eq_ret (Cfg.supports_thr hknown.2.pool hv).2.1 he
  have ha : Supports (↑(K ∪ B) : Set 𝔸) a := ea.symm ▸ supports_treeOf loc
  have hnew := focus.known j.law j.id
  have heN : supp e' ⊆ K ∪ B' ∪ N := supp_subset (Tree.supports_ret_iff.1 hnew.tree)
  have hpN := (Cfg.supports_thr hknown.2.pool hv).2.2
  have hdis : Disjoint A (K ∪ N ∪ (B ∪ B')) := by
    rw [eD] at hd
    apply Finset.disjoint_left.2
    intro u hu hv
    have h₁ := Finset.disjoint_left.1 hd hu
    have h₂ := Finset.disjoint_right.1 off hu
    simp only [Finset.mem_union, Finset.mem_sdiff] at h₁ h₂ hv
    tauto
  have hde : Disjoint A ((K ∪ N) ∪ (supp e' ∪ supp ((h, p.2) : Part 𝔸 W Fml))) := by
    apply Finset.disjoint_union_right.2
    refine ⟨hdis.mono_right Finset.subset_union_left,
      Finset.disjoint_union_right.2 ⟨?_, hd.mono_right hpN⟩⟩
    exact hdis.mono_right (heN.trans (Machine.ends_sub_right (B := B)))
  obtain ⟨J, fresh, bound⟩ := reserve j.law j.id
    (σ := σ) (q := q) (p := (h, p.2))
    (fun π hπ => congrArg Desk.pool (pass π hπ)) (fun π hπ => congrArg Desk.state (pass π hπ))
    old.disjoint ha he' rfl hde
  exact ⟨w, treeOf e', J, hw, congrArg Prod.snd ew,
    ⟨_, _, _, FMap.val_insert_self _ _ _, he'⟩, fresh, bound,
    fun R hR => ea.symm ▸ link R (hdis.mono_left hR)⟩

private theorem Bound.comp {c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hc : Bound K B c' c p) (hd : Bound K A c d p) : Bound K (A ∪ B) c' d p := by
  intro H hK hs hp
  have h := hd (H ∪ B) (hK.trans Finset.subset_union_left) (hc H hK hs hp)
    (hp.trans Finset.subset_union_left)
  rwa [Finset.union_assoc, Finset.union_comm B A] at h

theorem project_rigid (law : Laws M sem E F K) (hk : RKnown E K x) (hr : (rigid M sem E F K).Reach x y) :
    (game M sem E F K).Reach x.2 y.2 := by
  obtain ⟨_, hr', _, rfl⟩ := (rigid_game law).reach ⟨hk, rfl⟩ hr
  exact hr'

/-- Consume the same thread action after editing its continuations. The resulting
    auxiliary position is identical, including its progress budget. -/
theorem Pairing.cross (j : Pairing M sem E F K t p c d s x y) {v w : RPos S E}
    (hr : (small M sem E F K t).Reach x v) (he : v.2.1.AtEnd t) (hs : By M sem E F K v w t) :
    (game M sem E F K).Reach y.2 w.2 ∧ RKnown E K w := by
  refine ⟨?_, (j.src.1.reach j.law (small_reach hr)).step j.law ⟨t, hs⟩⟩
  obtain ⟨D, σ, q, n⟩ := v
  obtain ⟨D', τ, q', m⟩ := w
  obtain ⟨A, ⟨z, hf⟩, hd, turn, eq, _⟩ := hs
  obtain rfl : q = q' := eq.symm
  change Turn M sem E F K σ q n t A τ m at turn
  cases turn with
  | base hn => exact (hn he).elim
  | @head _ _ _ _ _ a b u R A N ha _ cost edits bd step =>
    obtain ⟨a₀, u₀, e, hv, he⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hv))
    obtain ⟨w, a', J, hw, ew, hend, fresh, bound, link⟩ := j.match_end hr ha he hd
    have run := project_rigid j.law j.dst.1.1 (small_reach hw)
    rw [ew] at run
    refine run.trans (Sys.Reach.step ⟨t, R ∪ (A ∪ J), ⟨z, fitsAt_set ha hf a'⟩, ?_, ?_, rfl⟩)
    · rwa [← Finset.union_assoc]
    · refine Turn.head (N := N) (FMap.val_insert_self _ _ _) hend cost
        ((link R Finset.subset_union_left).trans edits) (bound.comp bd) ?_
      change Step M sem ((σ.setThr t a' u).setThr t b u) (E.part q) t R N τ
      rw [Cfg.setThr_setThr]
      exact step

end SSA.PoolBisim.Proofs
