module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridge.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

section Hole

variable {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {k : Tok 𝔸 Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {h : W} {g z z₀ : Part 𝔸 W Fml}

theorem FitsAt.proof_hole_frame (hF : FitsAt sem (σ.hole t k) g z₀) (ht : t ∈ σ.pool.dom) :
    ∃ e, BigJoin (σ.part g) (σ.slots.erase (.thr t)) e ∧ z₀.1 = e.1 ∧ Join k e.2 z₀.2 := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 ht
  have hsl : (σ.hole t k).slots = σ.slots := by
    rw [Cfg.hole, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
  have hts' : Slot.thr t ∈ (σ.hole t k).slots := hsl ▸ hts
  obtain ⟨e, he, hpe⟩ := hF.prod.take hts'
  rw [Cfg.part_thr_of (Cfg.hole_val σ t k)] at hpe
  rw [hsl, Cfg.hole, Cfg.part_setThr] at he
  exact ⟨e, he.congr fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _,
    join_func hpe.1 (join_comm (join_emp _)), hpe.2⟩

theorem FitsAt.proof_fill {w : W} (hF : FitsAt sem (σ.hole t k) g z₀)
    (ht : σ.pool.val t = some (c, (h, k))) (hj : Join h z₀.1 w) :
    FitsAt sem σ g ((w, z₀.2) : Part 𝔸 W Fml) := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  obtain ⟨e, he, e1, hk⟩ := hF.proof_hole_frame htm
  refine ⟨?_, ⟨hF.agree.hdls, hF.agree.cells, hF.agree.runs, hF.agree.stopped⟩, hF.good, ?_⟩
  · have h1 := BigJoin.replace hts he
      (show Join ((h, k) : Part 𝔸 W Fml) e (w, z₀.2) from ⟨e1 ▸ hj, hk⟩)
    have hp : σ.part g (.thr t) = (h, k) := Cfg.part_thr_of ht
    have hu : Function.update (σ.part g) (.thr t) ((h, k) : Part 𝔸 W Fml) = σ.part g := by
      rw [← hp, Function.update_eq_self]
    rwa [hu] at h1
  · have h1 := hF.out
    rwa [Cfg.hole_dom htm] at h1

theorem FitsAt.proof_hole (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, (h, k))) :
    ∃ z₀, FitsAt sem (σ.hole t k) g z₀ ∧ Join h z₀.1 z.1 ∧ z₀.2 = z.2 := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  obtain ⟨e, he, hpe⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpe
  refine ⟨(e.1, z.2), ⟨?_, ⟨hF.agree.hdls, hF.agree.cells, hF.agree.runs, hF.agree.stopped⟩, hF.good, ?_⟩, hpe.1, rfl⟩
  · rw [Cfg.hole, Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
    exact BigJoin.replace hts he ⟨join_comm (join_emp _), hpe.2⟩
  · rw [Cfg.hole_dom htm]
    exact hF.out

end Hole

section Moves

variable {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} {t : 𝔸}

theorem Move.proof_pool_eq (hm : Move sem σ g l σ' g') : σ'.pool = σ.pool := by
  cases hm <;> rfl

theorem Move.proof_setThr (hm : Move sem σ g l σ' g') (ht : t ∈ σ.pool.dom)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Move sem (σ.setThr t c p) g l (σ'.setThr t c p) g' := by
  have hd : (σ.setThr t c p).pool.dom = σ.pool.dom := by
    show (σ.pool.insert t (c, p)).dom = σ.pool.dom
    rw [FMap.dom_insert, Finset.insert_eq_of_mem ht]
  cases hm with
  | quiet h => exact Move.quiet h
  | node hact hn => exact Move.node (σ := σ.setThr t c p) hact (by rw [hd]; exact hn)
  | cont ho hr hj => exact Move.cont (σ := σ.setThr t c p) ho hr hj

end Moves

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem Known.proof_made {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D B N : Finset 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (hK : Known E D σ q) (hm : E.move q B N l acc q')
    (hmv : Move sem σ (E.part q) l σ' (E.part q')) : Known E (D ∪ B) σ' q' := by
  obtain ⟨hq', hl⟩ := hK.env.made D q B N l acc q' subset_rfl hK.state hm
  have hsub : D ∪ B ∪ l.given ⊆ D ∪ B :=
    Finset.union_subset subset_rfl ((hmv.given_subset hK.pool).trans Finset.subset_union_left)
  exact ⟨hK.env.mono Finset.subset_union_left,
    hmv.supports (hK.pool.mono (Finset.coe_subset.2 Finset.subset_union_left))
      ((MvLbl.supports_iff.1 hl).trans hsub),
    hq'.mono (Finset.coe_subset.2 hsub)⟩

theorem Known.proof_supp_whole {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} (hK : Known E D σ q)
    (hF : FitsAt sem σ (E.part q) z) : supp z.1 ⊆ D := by
  have h1 : supp z ⊆ D := supp_subset (Cfg.supports_prod hK.pool
    (supports_iff_supp.2 (hK.env.supp_part subset_rfl hK.state)) hF.prod)
  have h2 : supp (𝔸 := 𝔸) z = supp z.1 ∪ supp z.2 := supp_prod (𝔸 := 𝔸) z.1 z.2
  exact (h2 ▸ Finset.subset_union_left).trans h1

theorem Env.Named.proof_seg
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    (E.seg S sem).Named G where
  frame _ _ _ := rfl
  move := by
    rintro π hπ ⟨σ, q, z⟩ B acc ⟨σ', q', z'⟩ ⟨N, l, hm, hmv, hF⟩
    refine ⟨N.map π.toEmbedding, π • l, hN.move π hπ q B N l acc q' hm, ?_, ?_⟩
    · have h1 := hmv.smul hsem π
      rwa [← hN.part π hπ, ← hN.part π hπ] at h1
    · have h1 := hF.smul hsem π
      rwa [← hN.part π hπ] at h1
  made := by
    rintro s ⟨σ, q, z⟩ B acc ⟨σ', q', z'⟩ hGs hs ⟨N, l, hm, hmv, hF⟩
    have hK : Known E s σ q := ⟨hN.mono hGs, fun π hπ => congrArg Prod.fst (hs π hπ),
      fun π hπ => congrArg (fun x => x.2.1) (hs π hπ)⟩
    have hK' := hK.proof_made hm hmv
    exact supports_pair hK'.pool (supports_pair hK'.state (Cfg.supports_prod hK'.pool
      (supports_iff_supp.2 (hK'.env.supp_part subset_rfl hK'.state)) hF.prod))

section Seg

variable {M : Machine 𝔸 S W}

/-- The thread is at another node, or at a result: this is not its step. -/
local macro "not_at " ht:ident hs:ident : tactic =>
  `(tactic| first
    | exact (Tree.ret_ne_node _ _ _
        (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1).elim
    | cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_base_inv {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Step M sem σ g t B N σ') (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p)) :
    ∃ (e z : Part 𝔸 W Fml) (b : S.Ret k) (w' h' : W),
      BigJoin (σ.part g) (σ.slots.erase (.thr t)) e ∧ Join p e z ∧
        M.ActStep ⟨k, v⟩ z.1 B b w' ∧ Join h' e.1 w' ∧ N = supp z.1 ∪ supp (b, w') ∧
        σ' = σ.setThr t (κ b) (h', p.2) := by
  cases h with
  | base hs he hj hact hj' =>
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    cases Tree.node_act_inj e₁
    obtain rfl := Tree.node_inj e₁
    exact ⟨_, _, _, _, _, he, hj, hact, hj', rfl, rfl⟩
  | ret hs => not_at hs ht
  | fork hs => not_at hs ht
  | stop hs => not_at hs ht
  | stopRest hs => not_at hs ht
  | join hs => not_at hs ht
  | detach hs => not_at hs ht
  | newlock hs => not_at hs ht
  | acquire hs => not_at hs ht
  | release hs => not_at hs ht
  | destroy hs => not_at hs ht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_not_bot {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g t B N σ')
    (ht : σ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p)) : False := by
  cases h <;> first
    | exact Tree.bot_ne_node _ _
        (Prod.mk.inj (Option.some.inj (ht.symm.trans (by assumption)))).1
    | exact Tree.bot_ne_ret _
        (Prod.mk.inj (Option.some.inj (ht.symm.trans (by assumption)))).1

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FitsAt.proof_thr_join {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {g z p e : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p))
    (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) : Join p e z := by
  obtain ⟨e', he', hj⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  obtain rfl := he.func he'
  exact hj

omit [Infinite 𝔸] in
theorem _root_.SSA.Tree.proof_cut_eq_bot {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : Tree.cut c = (⊥ : Tree S.R (Tree.End 𝔸 Fml S X))) : c = ⊥ := by
  rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
  · rfl
  · rw [Tree.cut_ret] at h
    exact (Tree.bot_ne_ret _ h.symm).elim
  · rw [Tree.cut_node] at h
    exact (Tree.bot_ne_node _ _ h.symm).elim
  · rw [Tree.cut_thr] at h
    exact (Tree.bot_ne_ret _ h.symm).elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_segSys_le (E : Env 𝔸 W Fml X) (t : 𝔸) : Sys.Sim (segSys M sem E t) (sys M sem E) Eq :=
  Sys.Sim.of_le
    (by
      rintro ⟨D, σ, q⟩ ⟨D', σ', q'⟩ ⟨k, v, κ, p, z, B, N, -, hF, hs, hd, hD', hq'⟩
      obtain rfl : D' = D ∪ N ∪ supp z.1 := hD'
      obtain rfl : q = q' := hq'.symm
      exact EStep.mk hF hs hd)
    (fun _ b _ hm => ⟨b, hm, id⟩)
    (fun _ ⟨p, hp⟩ => ⟨t, p, hp⟩)

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}

theorem proof_seg_along (hW : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (segSys M sem E t) (M.asys (X := Tree.End 𝔸 Fml S X) (E.seg S sem))
      (fun u v => v.1 ⊆ u.1 ∧ Known E u.1 u.2.1 u.2.2 ∧
        SegAt sem E t u.2.1 u.2.2 v.2.1 v.2.2.1 v.2.2.2) where
  step u v u' hR hs := by
    obtain ⟨D, σ, q⟩ := u
    obtain ⟨Da, c₀, h, s⟩ := v
    obtain ⟨D', σ', q'⟩ := u'
    obtain ⟨hsub, hK, c, k, z₀, ht, rfl, rfl, hF₀⟩ := hR
    obtain ⟨k₀, v₀, κ, p, z, B, N, ht', hF, hst, hd, hD', hq'⟩ := hs
    obtain rfl : D' = D ∪ N ∪ supp z.1 := hD'
    obtain rfl : q = q' := hq'.symm
    replace hsub : Da ⊆ D := hsub
    replace ht : σ.pool.val t = some (c, (h, k)) := ht
    replace hF : FitsAt sem σ (E.part q) z := hF
    replace hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀ := hF₀
    replace hst : Step M sem σ (E.part q) t B N σ' := hst
    replace hd : Disjoint B (D ∪ supp z.1) := hd
    replace hK : Known E D σ q := hK
    have hK' := hK.step hW (s := (D, σ, q)) (s' := (D ∪ N ∪ supp z.1, σ', q)) (EStep.mk hF hst hd)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨e, z', b, w', h', he, hj, hact, hj', rfl, rfl⟩ := hst.proof_base_inv ht'
    obtain rfl := join_func hj (hF.proof_thr_join ht' he)
    obtain ⟨e', he', e1, -⟩ := hF₀.proof_hole_frame (FMap.mem_dom_of_eq_some ht')
    obtain rfl := he'.func he
    have hc : Supports (↑D : Set 𝔸)
        (Tree.cut (Tree.node (⟨.inl k₀, v₀⟩ : (thrSigF 𝔸 Fml S).Act) κ)) :=
      Tree.supports_cut (Cfg.supports_thr hK.pool ht').2.1
    have hB : B ⊆ supp (b, w') := by
      obtain ⟨O, -, -, hB, -⟩ := hact
      exact hB
    rw [Tree.cut_node] at hc
    refine ⟨(Da ∪ B, Tree.cut (κ b), h', (σ.hole t k, q, z₀)), ?_, ?_, hK', κ b, k, z₀,
      FMap.val_insert_self _ _ _, rfl, ?_, ?_⟩
    · have hj1 : Join h z₀.1 z'.1 := e1 ▸ hj.1
      have hj2 : Join h' z₀.1 w' := e1 ▸ hj'
      rw [Tree.cut_node]
      exact ⟨z'.1, B, w', hj1,
        step_node_iff.2 ⟨b, hact, ⟨D, hc, hd.mono_right Finset.subset_union_left⟩, rfl⟩,
        hj2, hd.mono_right (hsub.trans Finset.subset_union_left), rfl, rfl⟩
    · exact Finset.union_subset (hsub.trans (Finset.subset_union_left.trans
        Finset.subset_union_left)) (hB.trans (Finset.subset_union_right.trans
          (Finset.subset_union_right.trans Finset.subset_union_left)))
    · rw [Cfg.hole_setThr]
    · rw [Cfg.hole_setThr]
      exact hF₀
  move u v acc u' hR hm := by
    obtain ⟨Da, c₀, h, s⟩ := v
    obtain ⟨hsub, hK, c, k, z₀, ht, rfl, rfl, hF₀⟩ := hR
    have hK' := Known.move (M := M) hK hm
    cases hm with
    | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
      have ht' : σ'.pool.val t = some (c, (h, k)) := by rw [hmv.proof_pool_eq]; exact ht
      obtain ⟨z', hF'⟩ := hfit
      obtain ⟨z₀', hF₀', hj', -⟩ := hF'.proof_hole ht'
      have hh : supp h ⊆ D :=
        (show supp h ⊆ supp ((h, k) : Part 𝔸 W Fml) from
          supp_prod (𝔸 := 𝔸) h k ▸ Finset.subset_union_left).trans
          (Cfg.supports_thr hK.pool ht).2.2
      refine ⟨acc, (Da ∪ B, Tree.cut c, h, (σ'.hole t k, q', z₀')), ?_, id, ?_, hK', c, k, z₀',
        ht', rfl, rfl, hF₀'⟩
      · exact ⟨B, z'.1, ⟨N, l, hm, hmv.proof_setThr (FMap.mem_dom_of_eq_some ht) _ _, hF₀'⟩, hj',
          hd.mono_right (hsub.trans Finset.subset_union_left),
          hd.mono_right (hh.trans Finset.subset_union_left), rfl, rfl, rfl⟩
      · exact Finset.union_subset (hsub.trans (Finset.subset_union_left.trans
          Finset.subset_union_left)) ((hK.env.known q B N l acc q' hm).trans
            (Finset.subset_union_right.trans Finset.subset_union_left))
  bot u v hR hb := by
    obtain ⟨-, -, c, k, z₀, ht, hc, -, -⟩ := hR
    obtain ⟨p, hp⟩ := hb
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hp))
    exact hc.trans Tree.cut_bot

theorem proof_along_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) :
    Sys.Sim (M.asys (X := Tree.End 𝔸 Fml S X) (E.seg S sem)) (sys M sem E)
      (AlongRel sem E t D₀) where
  step v u v' hR hs := by
    obtain ⟨Da, c₀, h, s⟩ := v
    obtain ⟨Dp, σu, qu⟩ := u
    obtain ⟨Da', c₁, h', s'⟩ := v'
    obtain ⟨σ, q, π, hD₀, hK, ⟨c, k, z₀, ht, rfl, rfl, hF₀⟩, -, hπ, hu⟩ := hR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    obtain ⟨w, B, w', hj, hst, hj', hdB, rfl, rfl⟩ := (asys_step_iff (M := M)).1 hs
    have hF : FitsAt sem σ (E.part q) ((w, z₀.2) : Part 𝔸 W Fml) := hF₀.proof_fill ht hj
    have hz : supp w ⊆ Da := hK.proof_supp_whole hF
    obtain ⟨e, he, e1, hk⟩ := hF₀.proof_hole_frame (FMap.mem_dom_of_eq_some ht)
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k₀, v₀, κ, rfl⟩ | ⟨k₀, v₀, κ, rfl⟩
    · rw [Tree.cut_bot] at hst
      exact (M.not_step_bot hst).elim
    · rw [Tree.cut_ret] at hst
      exact (M.not_step_ret hst).elim
    · have hc : Supports (↑Da : Set 𝔸)
          (Tree.cut (Tree.node (⟨.inl k₀, v₀⟩ : (thrSigF 𝔸 Fml S).Act) κ)) :=
        Tree.supports_cut (Cfg.supports_thr hK.pool ht).2.1
      rw [Tree.cut_node] at hst hc
      obtain ⟨b, hact, -, rfl⟩ := step_node_iff.1 hst
      have hstep : Step M sem σ (E.part q) t B (supp w ∪ supp (b, w'))
          (σ.setThr t (κ b) (h', k)) :=
        Step.base (z := (w, z₀.2)) (p := (h, k)) ht he ⟨e1 ▸ hj, hk⟩ hact (e1 ▸ hj')
      -- the names that the thread learns are known, or made by the step
      have hNs : supp w ∪ supp (b, w') ⊆ Da ∪ B := by
        obtain ⟨O, hO, hmem, -, -⟩ := hact
        have h1 := hI _ w O hO _ hmem
        rw [Res.supp_mk] at h1
        have ha : supp (⟨k₀, v₀⟩ : S.Act) ⊆ Da := supp_subset (Tree.supports_node_act hc)
        intro a ha'
        rcases Finset.mem_union.1 ha' with h2 | h2
        · exact Finset.mem_union_left _ (hz h2)
        · by_cases haB : a ∈ B
          · exact Finset.mem_union_right _ haB
          · rcases Finset.mem_union.1 (h1 (Finset.mem_sdiff.2 ⟨h2, haB⟩)) with h3 | h3
            · exact Finset.mem_union_left _ (ha h3)
            · exact Finset.mem_union_left _ (hz h3)
      have hd : Disjoint B (Da ∪ supp ((w, z₀.2) : Part 𝔸 W Fml).1) := by
        rw [Finset.union_eq_left.2 hz]
        exact hdB
      obtain ⟨π', hπ', eσ, eq, -, hd'⟩ := exists_more (s := Dp) hD₀ hK hπ hd
      have hF' := hF.smul hsem π'
      have hs' := hstep.smul hE hsem π'
      rw [← hN.part π' hπ', eσ, eq] at hF' hs'
      have h1 := EStep.mk (D := Dp) hF' hs' (hd'.mono_right
        (Finset.union_subset_union_left Finset.subset_union_right))
      refine ⟨(_, π' • σ.setThr t (κ b) (h', k), π • q), h1, σ.setThr t (κ b) (h', k), q, π',
        hD₀.trans Finset.subset_union_left,
        ⟨hK.env.mono Finset.subset_union_left,
          (hstep.supports hW hK.pool).mono (Finset.coe_subset.2
            (Finset.union_subset Finset.subset_union_left hNs)),
          hK.state.mono (Finset.coe_subset.2 Finset.subset_union_left)⟩,
        ⟨κ b, k, z₀, FMap.val_insert_self _ _ _, rfl, by rw [Cfg.hole_setThr],
          by rw [Cfg.hole_setThr]; exact hF₀⟩, ⟨w', hj'⟩, hπ', by rw [eq]⟩
    · rw [Tree.cut_thr] at hst
      exact (M.not_step_ret hst).elim
  move v u acc v' hR hm := by
    obtain ⟨Da, c₀, h₀, s⟩ := v
    obtain ⟨Dp, σu, qu⟩ := u
    obtain ⟨Da', c₁, h, σ₀', q', z₀'⟩ := v'
    obtain ⟨σ, q, π, hD₀, hK, ⟨c, k, z₀, ht, rfl, rfl, hF₀⟩, ⟨w, hj⟩, hπ, hu⟩ := hR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    obtain ⟨Na, w', ⟨N, l, hmE, hmv, hF₀'⟩, hj', hdN, -, rfl, rfl, rfl⟩ :=
      (asys_move_iff (M := M)).1 hm
    replace hmv : Move sem (σ.hole t k) (E.part q) l σ₀' (E.part q') := hmv
    replace hF₀' : FitsAt sem σ₀' (E.part q') z₀' := hF₀'
    replace hj : Join h z₀.1 w := hj
    replace hj' : Join h z₀'.1 w' := hj'
    have hF : FitsAt sem σ (E.part q) ((w, z₀.2) : Part 𝔸 W Fml) := hF₀.proof_fill ht hj
    have hz : supp w ⊆ Da := hK.proof_supp_whole hF
    -- the pool after the move: the hole is filled as before
    have hval : σ₀'.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), ((emp : W), k)) := by
      rw [hmv.proof_pool_eq]
      exact Cfg.hole_val σ t k
    have hhole : (σ₀'.setThr t c (h, k)).hole t k = σ₀' := by
      rw [Cfg.hole_setThr, Cfg.hole, Cfg.setThr_self hval]
    have ht' : (σ₀'.setThr t c (h, k)).pool.val t = some (c, (h, k)) :=
      FMap.val_insert_self _ _ _
    have hmv' : Move sem σ (E.part q) l (σ₀'.setThr t c (h, k)) (E.part q') := by
      have h1 := hmv.proof_setThr (FMap.mem_dom_of_eq_some (Cfg.hole_val σ t k)) c (h, k)
      rwa [Cfg.fill_hole ht] at h1
    have hF' : FitsAt sem (σ₀'.setThr t c (h, k)) (E.part q') ((w', z₀'.2) : Part 𝔸 W Fml) :=
      FitsAt.proof_fill (hhole.symm ▸ hF₀') ht' hj'
    have hd : Disjoint Na (Da ∪ supp ((w, z₀.2) : Part 𝔸 W Fml).1) := by
      rw [Finset.union_eq_left.2 hz]
      exact hdN
    obtain ⟨π', hπ', eσ, eq, -, hd'⟩ := exists_more (s := Dp) hD₀ hK hπ hd
    have hFr := hF.smul hsem π'
    have hm' := hN.move π' hπ' q Na N l acc q' hmE
    have hmvr := hmv'.smul hsem π'
    have hfit := (Fits.smul hsem π' ⟨_, hF'⟩ : Fits sem _ _)
    rw [← hN.part π' hπ' q, eσ, eq] at hFr
    rw [eq] at hm'
    rw [← hN.part π' hπ' q, ← hN.part π' hπ' q', eσ, eq] at hmvr
    rw [← hN.part π' hπ' q'] at hfit
    have h1 := EMove.mk (mv := fun q B N l q' => E.move q B N l acc q') (D := Dp) hFr hm' hmvr
      hfit (hd'.mono_right (Finset.union_subset_union_left Finset.subset_union_right))
    exact ⟨acc, (_, π' • σ₀'.setThr t c (h, k), π' • q'), h1, id, σ₀'.setThr t c (h, k), q', π',
      hD₀.trans Finset.subset_union_left, hK.proof_made hmE hmv',
      ⟨c, k, z₀', ht', rfl, by rw [hhole], hhole.symm ▸ hF₀'⟩, ⟨w', hj'⟩, hπ', rfl⟩
  bot v u hR hb := by
    obtain ⟨Dp, σu, qu⟩ := u
    obtain ⟨σ, q, π, -, -, ⟨c, k, z₀, ht, hc, -, -⟩, -, -, hu⟩ := hR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    obtain rfl := Tree.proof_cut_eq_bot (hc.symm.trans hb)
    exact ⟨π t, π • (v.2.2.1, k), (FMap.smul_val_of_some π ht).trans
      (congrArg (fun c => some (c, π • ((v.2.2.1, k) : Part 𝔸 W Fml))) (Tree.smul_bot π))⟩

end Seg

end Pool

end SSA
