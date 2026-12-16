module

public import Silmaril.SSA.ClosedPoolSafety.Segments.Thms

/-!
# Strengthening a thread predicate with an action invariant

The segment induction and the node cases adapt Neel Krishnaswami's
`SegEnd.thr_of_cut` and `SafeDF.mono` in *ssa-v2*. The invariant
travels to every subtree, including both continuations of a fork.
-/

public section

universe u

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml X : Type u} [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {A : (thrSigF 𝔸 Fml S).Act → Prop}

omit [Infinite 𝔸] in
private theorem cutActions {c : Tree (thrSigF 𝔸 Fml S).R X} (ha : Acts A c) :
    Acts (fun a : S.Act => A ⟨.inl a.kind, a.arg⟩) (Tree.cut c) := by
  refine ⟨fun t => ∃ c, Acts A c ∧ t = Tree.cut c, ⟨c, ha, rfl⟩, ?_⟩
  rintro _ a κ ⟨t, ht, rfl⟩ he
  rcases Tree.thr_cases t with rfl | ⟨x, rfl⟩ | ⟨k, v, l, rfl⟩ | ⟨k, v, l, rfl⟩
  · rw [Tree.cut_bot] at he
    exact (Tree.bot_ne_node _ _ he).elim
  · rw [Tree.cut_ret] at he
    exact (Tree.ret_ne_node _ _ _ he).elim
  · rw [Tree.cut_node] at he
    obtain rfl := Tree.node_act_inj he
    obtain rfl := Tree.node_inj he
    exact ⟨ht.node.1, fun b => ⟨_, ht.node.2 b, rfl⟩⟩
  · rw [Tree.cut_thr] at he
    exact (Tree.ret_ne_node _ _ _ he).elim

private theorem endActions {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {h h' : W} (hs : Supports (↑D : Set 𝔸) c)
    (hact : Acts A c) (hx : M.SegEnd D (Tree.cut c) h D' (Sum.inr t) h') :
    Acts A t.1 := by
  generalize hT : Tree.cut c = T at hx
  generalize he : (Sum.inr t : Tree.End 𝔸 Fml S X) = e at hx
  induction hx generalizing c with
  | ret D z h =>
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_ret _ hT).elim
    · rw [Tree.cut_ret] at hT
      subst he
      cases Tree.ret_inj hT
    · rw [Tree.cut_node] at hT
      exact (Tree.ret_ne_node _ _ _ hT.symm).elim
    · rw [Tree.cut_thr] at hT
      subst he
      obtain rfl := Sum.inr.inj (Tree.ret_inj hT)
      rwa [Tree.fs_val hs]
  | @step D D' k₀ v₀ κ₀ h g w w' h₀ h₁ B b z hw ha hd hw' hrest ih =>
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_node _ _ hT).elim
    · rw [Tree.cut_ret] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim
    · rw [Tree.cut_node] at hT
      cases (Tree.node_act_inj hT : (⟨k, v⟩ : S.Act) = ⟨k₀, v₀⟩)
      obtain rfl := Tree.node_inj hT
      have hb : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set 𝔸) b := by
        refine supports_mono ?_ (supp_supports b)
        rw [supp_prod]
        exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right)
      exact ih (c := κ b) (Tree.supports_sub_of_supports (S := thrSigF 𝔸 Fml S) (k := .inl k₀)
        (κ := κ) hs (Finset.subset_union_left.trans Finset.subset_union_left) (r := b) hb)
        (hact.node.2 b) rfl he
    · rw [Tree.cut_thr] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

private theorem nodeActions {R : SafeRelD 𝔸 S W Fml X} (ha : Acts A c)
    (hF : M.SafeDF sem R Q Sp D c p) :
    M.SafeDF sem (fun Q Sp D c p => R Q Sp D c p ∧ Acts A c) Q Sp D c p where
  sup := hF.sup
  ret := hF.ret
  stop := hF.stop
  base k v κ e g w hj := by
    have hs := (e ▸ ha).node.2
    obtain ⟨hnf, hst⟩ := hF.base k v κ e g w hj
    refine ⟨hnf, fun B b w' ht hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' ht hd
    exact ⟨h', hj', hr, hs b⟩
  fork P Qf κ e := by
    have hs := (e ▸ ha).node.2
    obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
    exact ⟨hP, pc, pp, hpc, hj, fun a ha =>
      ⟨⟨(h a ha).1, hs _⟩, fun pp' hpp => ⟨(h a ha).2 pp' hpp, hs _⟩⟩⟩
  join a κ e := by
    have hs := (e ▸ ha).node.2
    obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
    exact ⟨Qf, p₀, hj, fun pq hpq p' hp' => ⟨h pq hpq p' hp', hs _⟩⟩
  detach a κ e := by
    have hs := (e ▸ ha).node.2
    obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
    exact ⟨Qf, p₀, hj, he, h, hs _⟩
  newlock Rf κ e := by
    have hs := (e ▸ ha).node.2
    obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
    exact ⟨hP, pR, p₀, hm, hj, fun ℓ hl p' hp' => ⟨h ℓ hl p' hp', hs _⟩⟩
  acquire ℓ κ e := by
    have hs := (e ▸ ha).node.2
    obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
    exact ⟨cl, p₀, hh, hj, fun pR hpR p₁ p' h1 h2 => ⟨h pR hpR p₁ p' h1 h2, hs _⟩⟩
  release ℓ κ e := by
    have hs := (e ▸ ha).node.2
    obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', h⟩ := hF.release ℓ κ e
    exact ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', fun p' hp' => ⟨h p' hp', hs _⟩⟩
  destroy ℓ κ e := by
    have hs := (e ▸ ha).node.2
    obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
    exact ⟨Rf, p₀, hj, fun pR hpR p' hp' => ⟨h pR hpR p' hp', hs _⟩⟩

private theorem segment_of_actions {Z : Type u} [Nominal 𝔸 Z] {t : Tree S.R Z} {h : W}
    (ha : Acts (fun a => ∀ w, M.step a w ≠ some ∅) t) (hf : ¬ M.Faults t h) :
    mustNb M Z D t h := by
  rintro ⟨c, k, a, κ, hr, rfl, he | ⟨_, w, _, he⟩⟩
  · exact hf ⟨_, _, _, _, hr, rfl, he⟩
  · exact (acts_of_reaches ha hr).node.1 w he

theorem strengthen {Ψ : M.SegPred} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}
    (hl : M.SegLaws Ψ) (hok : ∀ a : S.Act, A ⟨.inl a.kind, a.arg⟩ → ∀ w, M.step a w ≠ some ∅)
    (hs : M.PiSafe sem Ψ gen Q Sp D c p) (ha : Acts A c) :
    M.PiSafe sem (mustNb M) gen Q Sp D c p := by
  refine ⟨fun Q Sp D c p => M.PiSafe sem Ψ gen Q Sp D c p ∧ Acts A c, ⟨hs, ha⟩, ?_⟩
  rintro Q Sp D c p ⟨hs, ha⟩
  have hF := hs.unfold
  refine ⟨hF.sup, segment_of_actions ((cutActions ha).mono hok) (hl.safe hF.seg), hF.exit, ?_⟩
  intro D' t h' hx
  obtain ⟨hg, ht⟩ := hF.node D' t h' hx
  exact ⟨hg, nodeActions (endActions hF.sup ha hx) ht⟩

end SSA.ClosedPoolSafety.Proofs
