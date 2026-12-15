module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

section Seg

variable {Z : Type u} [Nominal 𝔸 Z]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
theorem SegEnd.proof_supp_sub (hW1 : NomSepAlg.W1 𝔸 W) {D D' : Finset 𝔸} {c : Tree S.R Z} {z : Z}
    {h h' : W} (hx : M.SegEnd D c h D' z h') (hh : supp h ⊆ D) : supp h' ⊆ D' := by
  induction hx with
  | ret => exact hh
  | @step D D' k v κ h g w w' h' h'' B b z hj hs hd hj' _ ih =>
    refine ih fun a ha => Finset.mem_union_right _ ?_
    rw [supp_prod, hW1 _ _ _ hj']
    exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)

end Seg

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

theorem SafeDF.proof_names_step (hW1 : NomSepAlg.W1 𝔸 W) {R : SafeRelD 𝔸 S W Fml X}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hp : supp p ⊆ D)
    (hF : M.SafeDF sem R Q Sp D c p) :
    M.SafeDF sem (fun Q Sp D c p => R Q Sp D c p ∧ supp p ⊆ D) Q Sp D c p := by
  have hW : NomSepAlg.W1 𝔸 (Part 𝔸 W Fml) := part_W1 hW1
  have hc := hF.sup
  have hl : ∀ {a b z : Part 𝔸 W Fml}, Join a b z → supp a ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_left
  have hr : ∀ {a b z : Part 𝔸 W Fml}, Join a b z → supp b ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_right
  have hz : ∀ {a b z : Part 𝔸 W Fml} {E : Finset 𝔸}, Join a b z → supp a ⊆ E → supp b ⊆ E →
      supp z ⊆ E := fun {a b z E} h ha hb => by
    rw [hW _ _ _ h]
    exact Finset.union_subset ha hb
  exact
    { sup := hc
      ret := hF.ret
      stop := hF.stop
      base := fun k v κ e g w hj => by
        obtain ⟨hnf, hst⟩ := hF.base k v κ e g w hj
        refine ⟨hnf, fun B b w' hstep hd => ?_⟩
        obtain ⟨h', hj', hR⟩ := hst B b w' hstep hd
        refine ⟨h', hj', hR, ?_⟩
        rw [supp_prod]
        refine Finset.union_subset (fun a ha => Finset.mem_union_right _ ?_) fun a ha =>
          Finset.mem_union_left _ (Finset.mem_union_left _ (hp (by
            rw [show p = (p.1, p.2) from rfl, supp_prod]
            exact Finset.mem_union_right _ ha)))
        rw [supp_prod, hW1 _ _ _ hj']
        exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
      fork := fun P Qf κ e => by
        subst e
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ rfl
        have harg : supp (𝔸 := 𝔸) ((P, Qf) : Fml × Fml) ⊆ D :=
          supp_subset (supports_arg (Tree.supports_node_act hc))
        have hQf : supp Qf ⊆ D := fun a ha => harg (by
          rw [supp_prod]
          exact Finset.mem_union_right _ ha)
        have hsub : ∀ a, D ⊆ insert a D := fun a => Finset.subset_insert a D
        exact ⟨hP, pc, pp, hpc, hj, fun a ha =>
          ⟨⟨(h a ha).1, (hl hj).trans (hp.trans (hsub a))⟩, fun pp' hpp' =>
            ⟨(h a ha).2 pp' hpp', hz hpp' ((hr hj).trans (hp.trans (hsub a))) (by
              rw [supp_hdl]
              exact Finset.insert_subset_insert a hQf)⟩⟩⟩
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
        exact ⟨Qf, p₀, hj, fun pq hpq p' hp' => ⟨h pq hpq p' hp',
          hz hp' ((hl hj).trans (hp.trans Finset.subset_union_left)) Finset.subset_union_right⟩⟩
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        exact ⟨Qf, p₀, hj, he, h, (hl hj).trans hp⟩
      newlock := fun Rf κ e => by
        subst e
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ rfl
        have hRf : supp (𝔸 := 𝔸) (Rf : Fml) ⊆ D :=
          supp_subset (supports_arg (Tree.supports_node_act hc))
        exact ⟨hP, pR, p₀, hm, hj, fun ℓ hℓ p' hp' => ⟨h ℓ hℓ p' hp',
          hz hp' ((hr hj).trans (hp.trans (Finset.subset_insert ℓ D))) (by
            rw [supp_cell]
            exact Finset.insert_subset_insert ℓ hRf)⟩⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
        have hcl : supp (cell W ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, hh, hj, fun pR hpR p₁ p' h1 h2 => ⟨h pR hpR p₁ p' h1 h2, ?_⟩⟩
        refine hz h2 (hz h1 ((hl hj).trans (hp.trans Finset.subset_union_left)) ?_)
          Finset.subset_union_right
        rw [supp_cell] at hcl ⊢
        exact hcl.trans Finset.subset_union_left
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', h⟩ := hF.release ℓ κ e
        have hcl : supp (cell W ℓ cl) ⊆ D := (hr hj).trans hp
        refine ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', fun p' hp' => ⟨h p' hp', ?_⟩⟩
        refine hz hp' ((hr hj').trans ((hl hj).trans hp)) ?_
        rw [supp_cell] at hcl ⊢
        exact hcl
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        exact ⟨Rf, p₀, hj, fun pR hpR p' hp' => ⟨h pR hpR p' hp',
          hz hp' ((hl hj).trans (hp.trans Finset.subset_union_left))
            Finset.subset_union_right⟩⟩ }

theorem SafeD.proof_segEnd {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {h h' : W} {τ : Tok 𝔸 Fml} {e : Tree.End 𝔸 Fml S X}
    (hs : M.SafeD sem Q Sp D c (h, τ)) (hx : M.SegEnd D (Tree.cut c) h D' e h') :
    (∀ x, e = Sum.inl x → (x, ((h', τ) : Part 𝔸 W Fml)) ∈ Q D') ∧
      ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e = Sum.inr t → M.SafeD sem Q Sp D' t.1 (h', τ) := by
  generalize hT : Tree.cut c = T at hx
  induction hx generalizing c with
  | ret D z h =>
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_ret _ hT).elim
    · rw [Tree.cut_ret] at hT
      obtain rfl := Tree.ret_inj hT
      exact ⟨fun x' e => (by cases e; exact hs.unfold.ret x rfl), fun t e => (by cases e)⟩
    · rw [Tree.cut_node] at hT
      exact (Tree.ret_ne_node _ _ _ hT.symm).elim
    · rw [Tree.cut_thr] at hT
      obtain rfl := Tree.ret_inj hT
      refine ⟨fun x' e => (by cases e), fun t e => ?_⟩
      obtain rfl := Sum.inr.inj e
      rw [Tree.fs_val hs.supports]
      exact hs
  | @step D D' k₀ v₀ κ₀ h g w w' h₀ h₁ B b z hw ha hd hw' hrest ih =>
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_node _ _ hT).elim
    · rw [Tree.cut_ret] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim
    · rw [Tree.cut_node] at hT
      cases (Tree.node_act_inj hT : (⟨k, v⟩ : S.Act) = ⟨k₀, v₀⟩)
      obtain rfl := Tree.node_inj hT
      obtain ⟨h'', hj'', hR⟩ := (hs.unfold.base k₀ v₀ κ rfl g w hw).2 B b w' ha hd
      obtain rfl : h'' = h₀ := join_cancel hj'' hw'
      exact ih hR rfl
    · rw [Tree.cut_thr] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim

variable {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

theorem PiSafe.proof_names (hW1 : NomSepAlg.W1 𝔸 W) {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hp : supp p ⊆ D) (hs : M.PiSafe sem Ψ gen Q Sp D c p) :
    M.PiSafe sem Ψ gen (fun D => {y | y ∈ Q D ∧ supp y.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y ⊆ D}) D c p := by
  refine PiSafe.coind (fun Q' Sp' D c p => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)),
      (∀ D y, y ∈ Q D → supp y.2 ⊆ D → y ∈ Q' D) ∧ (∀ D y, y ∈ Sp D → supp y ⊆ D → y ∈ Sp' D) ∧
      supp p ⊆ D ∧ M.PiSafe sem Ψ gen Q Sp D c p) ?_
    ⟨Q, Sp, fun _ _ h1 h2 => ⟨h1, h2⟩, fun _ _ h1 h2 => ⟨h1, h2⟩, hp, hs⟩
  clear hp hs
  rintro Q' Sp' D c p ⟨Q, Sp, hQ, hSp, hp, hs⟩
  have hF := hs.unfold
  have hp1 : supp p.1 ⊆ D := fun a ha => hp (by
    rw [show p = (p.1, p.2) from rfl, supp_prod]
    exact Finset.mem_union_left _ ha)
  have hp2 : supp p.2 ⊆ D := fun a ha => hp (by
    rw [show p = (p.1, p.2) from rfl, supp_prod]
    exact Finset.mem_union_right _ ha)
  -- at an end the names of the part are known
  have hend : ∀ {D' : Finset 𝔸} {e : Tree.End 𝔸 Fml S X} {h' : W},
      M.SegEnd D (Tree.cut c) p.1 D' e h' → supp ((h', p.2) : Part 𝔸 W Fml) ⊆ D' :=
    fun {D' e h'} hx => by
      rw [supp_prod]
      exact Finset.union_subset (hx.proof_supp_sub hW1 hp1) (hp2.trans hx.subset)
  refine ⟨hF.sup, hF.seg, fun D' x h' hx => hQ D' _ (hF.exit D' x h' hx) (hend hx),
    fun D' t h' hx => ?_⟩
  obtain ⟨hg, hn⟩ := hF.node D' t h' hx
  refine ⟨hg, ?_⟩
  obtain ⟨k, v, κ, ht⟩ := hx.thr_of_cut hF.sup
  have hn' := hn.proof_names_step hW1 (hend hx)
  rw [ht] at hn' ⊢
  exact hn'.node_map hn'.sup (fun h => hSp D' _ h (hend hx))
    (fun D'' r p' _ h => Or.inl ⟨Q, Sp, hQ, hSp, h.2, h.1⟩)
    (fun D'' r p' Qf _ h => Or.inl ⟨fun _ => ∅, fun _ => sem Qf, fun _ _ h1 _ => h1,
      fun _ _ h1 _ => h1, h.2, h.1⟩)

end Machine

end SSA
