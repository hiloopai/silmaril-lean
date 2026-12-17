module

public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyPreKeep.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyPreKeep.lean
   Revision c314fd3e43d75001809225c02af0b151f555c373. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vc314fd3e.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem pk_step_doms {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') :
    σ'.pool.dom ⊆ σ.pool.dom ∪ B ∧ σ'.tok.dom ⊆ σ.tok.dom ∪ B ∧
      (Disjoint σ.pool.dom σ.out.dom → Disjoint σ'.pool.dom σ'.out.dom) := by
  have nd : ∀ {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml},
      σ.pool.val t = some (c, p) →
      ((σ.withTbl T').setThr t c' p').pool.dom ⊆ σ.pool.dom ∪ B ∧
      ((σ.withTbl T').setThr t c' p').tok.dom ⊆ σ.tok.dom ∪ B ∧
      (Disjoint σ.pool.dom σ.out.dom → Disjoint ((σ.withTbl T').setThr t c' p').pool.dom
        ((σ.withTbl T').setThr t c' p').out.dom) := by
    intro c c' p p' T' ht
    have hsm := FMap.mem_dom_of_eq_some ht
    refine ⟨fun a ha => ?_, fun a ha => Finset.mem_union_left _ ha, fun hd => ?_⟩
    · simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_union, Finset.mem_insert]
        at ha ⊢
      rcases ha with rfl | ha <;> tauto
    · simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.insert_eq_of_mem hsm]; exact hd
  cases h with
  | base ht _ _ _ _ =>
    have hsm := FMap.mem_dom_of_eq_some ht
    refine ⟨fun a ha => ?_, fun a ha => Finset.mem_union_left _ ha, fun hd => ?_⟩
    · simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at ha ⊢
      rcases ha with rfl | ha <;> tauto
    · simp only [Cfg.setThr, FMap.dom_insert, Finset.insert_eq_of_mem hsm]; exact hd
  | fork ht _ _ _ hap hao _ _ _ =>
    have hsm := FMap.mem_dom_of_eq_some ht
    refine ⟨fun b hb => ?_, fun b hb => ?_, fun hd => ?_⟩
    · simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hb ⊢
      rcases hb with rfl | rfl | hb <;> tauto
    · simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hb ⊢
      rcases hb with rfl | hb <;> tauto
    · simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.dom_insert]
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hsm)]
      exact Finset.disjoint_insert_left.2 ⟨hao, hd⟩
  | stop ht _ _ _ =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun hd => ?_⟩
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, FMap.dom_erase]
      exact hd.mono_left (Finset.erase_subset _ _)
  | stopRest ht _ _ _ _ =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun hd => ?_⟩
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase]
      exact hd.mono_left (Finset.erase_subset _ _)
  | ret ht =>
    refine ⟨fun a ha => ?_, fun a ha => Finset.mem_union_left _ ha, fun hd => ?_⟩
    · simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase, FMap.dom_insert]
      refine Finset.disjoint_left.2 fun b hb hb' => ?_
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      · exact Finset.notMem_erase _ _ hb
      · exact Finset.disjoint_left.1 hd (Finset.mem_of_mem_erase hb) hb'
  | join ht _ => exact nd ht
  | detach ht _ => exact nd ht
  | newlock ht _ => exact nd ht
  | acquire ht _ => exact nd ht
  | release ht _ => exact nd ht
  | destroy ht _ => exact nd ht

omit [Nominal 𝔸 X] in
private theorem pk_bstep_doms {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ s B N l σ₂') :
    σ₂'.pool.dom ⊆ σ₂.pool.dom ∪ B ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ B ∧
      σ₂'.lk = σ₂.lk ∧ σ₂'.th = σ₂.th ∧
      (Disjoint σ₂.pool.dom σ₂.out.dom → Disjoint σ₂'.pool.dom σ₂'.out.dom) := by
  have nd : ∀ {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml},
      σ₂.pool.val s = some (c, p) →
      (σ₂.setThr s c' p').pool.dom ⊆ σ₂.pool.dom ∪ B ∧
      (σ₂.setThr s c' p').pool.dom ∪ (σ₂.setThr s c' p').out.dom ⊆
        σ₂.pool.dom ∪ σ₂.out.dom ∪ B ∧
      (σ₂.setThr s c' p').lk = σ₂.lk ∧ (σ₂.setThr s c' p').th = σ₂.th ∧
      (Disjoint σ₂.pool.dom σ₂.out.dom → Disjoint (σ₂.setThr s c' p').pool.dom
        (σ₂.setThr s c' p').out.dom) := by
    intro c c' p p' ht
    have hsm := FMap.mem_dom_of_eq_some ht
    refine ⟨fun a ha => ?_, fun a ha => ?_, rfl, rfl, fun hd => ?_⟩
    · simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at ha ⊢
      rcases ha with rfl | ha <;> tauto
    · simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at ha ⊢
      rcases ha with (rfl | ha) | ha <;> tauto
    · simp only [Cfg.setThr, FMap.dom_insert, Finset.insert_eq_of_mem hsm]; exact hd
  cases h with
  | base ht _ _ _ _ _ _ => exact nd ht
  | node ht _ _ => exact nd ht
  | fork ht _ _ _ hap hao _ =>
    have hsm := FMap.mem_dom_of_eq_some ht
    refine ⟨fun b hb => ?_, fun b hb => ?_, rfl, rfl, fun hd => ?_⟩
    · simp only [Cfg.setThr, Cfg.setTok, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hb ⊢
      rcases hb with rfl | rfl | hb <;> tauto
    · simp only [Cfg.setThr, Cfg.setTok, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hb ⊢
      rcases hb with (rfl | rfl | hb) | hb <;> tauto
    · simp only [Cfg.setThr, Cfg.setTok, FMap.dom_insert]
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hsm)]
      exact Finset.disjoint_insert_left.2 ⟨hao, hd⟩
  | stop ht _ _ =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, rfl, rfl, fun hd => ?_⟩
    · simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase]
      exact hd.mono_left (Finset.erase_subset _ _)
  | stopRest ht _ _ _ =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, rfl, rfl, fun hd => ?_⟩
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase]
      exact hd.mono_left (Finset.erase_subset _ _)
  | ret ht =>
    have hsm := FMap.mem_dom_of_eq_some ht
    refine ⟨fun a ha => ?_, fun a ha => ?_, rfl, rfl, fun hd => ?_⟩
    · simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase, FMap.dom_insert, Finset.mem_union,
        Finset.mem_erase, Finset.mem_insert] at ha ⊢
      rcases ha with ha | rfl | ha <;> tauto
    · simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase, FMap.dom_insert]
      refine Finset.disjoint_left.2 fun b hb hb' => ?_
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      · exact Finset.notMem_erase _ _ hb
      · exact Finset.disjoint_left.1 hd (Finset.mem_of_mem_erase hb) hb'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem pk_step_runs {σ σ' : Cfg 𝔸 S W Fml X} {g z z' : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z) (hF' : FitsAt sem σ' g z') :
    z'.2.2.2.dom ⊆ z.2.2.2.dom ∪ B := by
  obtain ⟨z₁, hF₁, -, hr⟩ := h.fitsAt hF
  obtain rfl := FitsAt.unique hF' hF₁
  cases h with
  | @base k v κ p e zb B b w' h' ht he hpe hact hj' =>
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
    have hzb : BigJoin (σ.part g) σ.slots zb := by
      have h1 := BigJoin.put (Finset.notMem_erase _ _) he
        (show Join (σ.part g (.thr t)) e zb by rw [Cfg.part_thr_of ht]; exact hpe)
      rwa [Finset.insert_erase hts, Function.update_eq_self] at h1
    obtain rfl := hzb.func hF.prod
    have h2 : BigJoin ((σ.setThr t (κ b) (h', p.2)).part g) (σ.setThr t (κ b) (h', p.2)).slots
        ((w', zb.2) : Part 𝔸 W Fml) := by
      rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
      exact BigJoin.replace hts he ⟨hj', hpe.2⟩
    obtain rfl := hF'.prod.func h2
    exact Finset.subset_union_left
  | join ht hact =>
    obtain ⟨z₂, hz₂, -, hzr⟩ := hact.fitsAt_thr_fst trivial hF ht _
    rw [FitsAt.unique hF' hz₂, hzr]; exact Finset.subset_union_left
  | acquire ht hact =>
    obtain ⟨z₂, hz₂, -, hzr⟩ := hact.fitsAt_thr_fst trivial hF ht _
    rw [FitsAt.unique hF' hz₂, hzr]; exact Finset.subset_union_left
  | destroy ht hact =>
    obtain ⟨z₂, hz₂, -, hzr⟩ := hact.fitsAt_thr_fst trivial hF ht _
    rw [FitsAt.unique hF' hz₂, hzr]; exact Finset.subset_union_left
  | fork => exact hr
  | newlock => exact hr
  | stop => exact hr.trans (by simp)
  | stopRest => exact hr.trans (by simp)
  | ret => exact hr.trans (by simp)
  | detach => exact hr.trans (by simp)
  | release => exact hr.trans (by simp)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem pk_tkn_fits {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    tkn z = σ.th.dom ∪ σ.lk.dom ∪ z.2.2.2.dom := by
  have h1 : z.2.1.dom = σ.th.dom := by
    ext a
    rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hF.agree.hdls a]
    cases σ.th.val a <;> simp
  have h2 : z.2.2.1.dom = σ.lk.dom := by
    ext a
    rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hF.agree.cells a]
    cases σ.lk.val a <;> simp
  rw [tkn, h1, h2]

private theorem pk_cfg_doms {σ : Cfg 𝔸 S W Fml X} {s : Finset 𝔸} (h : Supports (↑s : Set 𝔸) σ) :
    σ.pool.dom ⊆ s ∧ σ.out.dom ⊆ s ∧ σ.tok.dom ⊆ s ∧ σ.lk.dom ⊆ s ∧ σ.th.dom ⊆ s := by
  obtain ⟨hT, hp, ho, -, hk⟩ := Cfg.supports_iff.1 h
  exact ⟨FMap.dom_subset_of_supports hp, FMap.dom_subset_of_supports ho,
    FMap.dom_subset_of_supports hk,
    FMap.dom_subset_of_supports fun π hπ => congrArg Tbl.lk (hT π hπ),
    FMap.dom_subset_of_supports fun π hπ => congrArg Tbl.th (hT π hπ)⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem pk_tkn_strip (P : Finset 𝔸) (x : Part 𝔸 W Fml) :
    tkn (stripTok P x) ⊆ tkn x ∧ Disjoint (tkn (stripTok P x)) P := by
  refine ⟨fun a ha => ?_, Finset.disjoint_left.2 fun a ha haP => ?_⟩
  · simp only [tkn, stripTok, FMap.without, Finset.mem_union, Finset.mem_sdiff] at ha ⊢
    tauto
  · simp only [tkn, stripTok, FMap.without, Finset.mem_union, Finset.mem_sdiff] at ha
    tauto

private theorem pk_tkn_whole {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {s : Finset 𝔸}
    (hz : BigJoin (σ.part g) σ.slots z) (hs : Supports (↑s : Set 𝔸) σ) : tkn z ⊆ tkn g ∪ s := by
  obtain ⟨R₁, t, h1, h2, h3⟩ := Cfg.bj_decomp hz
  have ht : BigJoin (σ.part emp) σ.slots t := Cfg.bj_comp h1 h2 (join_comm (join_emp t))
  have hts : Supports (↑s : Set 𝔸) t := Cfg.supports_prod hs (fun π _ => NomSepAlg.smul_emp π) ht
  rw [tkn_join h3]
  exact Finset.union_subset_union subset_rfl
    ((tkn_subset_supp t).trans (supports_iff_supp.1 hts))

private theorem pk_eact_dom {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') : T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ l.made := by
  cases h with
  | fork _ _ ha _ => exact TAct.dom_sub ha
  | stop _ _ _ _ _ ha => exact TAct.dom_sub ha
  | gone => exact Finset.subset_union_left
  | node _ ha => exact TAct.dom_sub ha

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem pk_adj_dom (l : SSA.Pool.Lbl 𝔸 W Fml) (z : Part 𝔸 W Fml) :
    (l.adj z).2.2.2.dom ⊆ z.2.2.2.dom ∪ l.made := by
  cases l <;> intro a ha <;>
    simp_all [Lbl.adj, Lbl.made, FMap.dom_insert, FMap.dom_erase]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem pk_bigJoin_empty {p g' : Part 𝔸 W Fml}
    (h : BigJoin ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X).part p)
      (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X).slots g') : g' = p := by
  have hsl : (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
      Cfg 𝔸 S W Fml X).slots = insert .rest (insert .env ∅) := by
    simp [Cfg.slots, Tbl.nil]
  have hp : BigJoin ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
      Cfg 𝔸 S W Fml X).part p) (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
      Cfg 𝔸 S W Fml X).slots p := by
    rw [hsl]
    exact BigJoin.insert (by simp) (BigJoin.insert (Finset.notMem_empty _) BigJoin.empty
      (join_emp _)) (join_comm (join_emp _))
  exact h.func hp

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

private theorem pk_part_start {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸} :
    (Env.lazyOf M sem E G Rs F).part (Sum.inl (LzSt.start S Y g o sn)) = g := by
  show markHeld (_ \ ∅) (stripTok ∅ g) = g
  rw [stripTok_empty, Finset.sdiff_empty]
  exact markHeld_empty _

private theorem PreStart.names {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸} (hP : PreStart M sem E G Rs F D σ g o sn) :
    o.free ⊆ sn ∧ o.priv ⊆ sn ∧ o.pool.pool.dom ⊆ sn ∧ o.pool.out.dom ⊆ sn ∧ sn ⊆ D ∧
      σ.pool.dom ⊆ D ∧ σ.tok.dom ⊆ D := by
  obtain ⟨hop, -, -, hof, hopr⟩ := LibSt.supports_iff.1 hP.seen.2.2.1
  obtain ⟨h1, h2, -⟩ := pk_cfg_doms hop
  obtain ⟨h3, -, h4, -⟩ := pk_cfg_doms hP.known.pool
  exact ⟨hof, hopr, h1, h2, hP.seen.1, h3, h4⟩

theorem PreStart.proof_step_of_free (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {sn : Finset 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hgF : Disjoint (supp (𝔸 := 𝔸) g.1) o.free)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).step (D, σ, Sum.inl (LzSt.start S Y g o sn)) v) :
    v.2.2 = Sum.inl (LzSt.start S Y g o sn) ∧ PreStart M sem E G Rs F v.1 v.2.1 g o sn := by
  have hK' := Known.step hW hP.known h
  obtain ⟨hfs, hps, hops, hoos, hsD, hσD, hσkD⟩ := (PreStart.names hP)
  cases h with
  | @mk _ _ σ' _ t B N z hF hs hd =>
  rw [pk_part_start] at hF hs
  refine ⟨rfl, ?_⟩
  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  have hBsn : Disjoint B sn := hBD.mono_right hsD
  obtain ⟨hpool, htok, -⟩ := pk_step_doms hs
  obtain ⟨z', hz', -⟩ := hs.fitsAt hF
  refine
    { known := hK'
      seen := ⟨hsD.trans (Finset.subset_union_left.trans Finset.subset_union_left), hP.seen.2⟩
      libProd := hP.libProd
      conf := ?_
      libConf := hP.libConf
      outThr := hz'.out.symm
      libThr := ?_
      libTok := ?_
      libPrivThr := ?_
      libOld := hP.libOld
      tkFree := hP.tkFree
      gFree := hP.gFree
      oldTok := ?_ }
  · obtain ⟨s₀, hs₀σ, hs₀f⟩ := hP.conf
    have hzs : Supports (↑(s₀ ∪ supp (𝔸 := 𝔸) g.1) : Set 𝔸) z.1 := fun π hπ => by
      have h1 := Cfg.prod_smul π hF.prod
      rw [← Cfg.slots_smul, hs₀σ π fun a ha => hπ a (Finset.mem_coe.2
        (Finset.mem_union_left _ (Finset.mem_coe.1 ha)))] at h1
      have hg1 : g.1 = (π • g).1 := ((supp_supports (𝔸 := 𝔸) g.1) π fun a ha => hπ a
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 ha)))).symm
      exact (whole_fst hg1 hF.prod h1).symm
    have hN : N ⊆ s₀ ∪ supp (𝔸 := 𝔸) g.1 ∪ B := by
      intro a ha
      have h1 := Step.learnt hI hs hs₀σ hF.prod ha
      simp only [Finset.mem_union] at h1 ⊢
      rcases h1 with (h1 | h1) | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (by simpa using supp_subset hzs h1)
      · exact Or.inr h1
    refine ⟨s₀ ∪ N, hs.supports hW hs₀σ, Finset.disjoint_union_left.2 ⟨hs₀f, ?_⟩⟩
    exact Finset.disjoint_of_subset_left hN (Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨hs₀f, hgF⟩, hBsn.mono_right hfs⟩)
  · refine Finset.disjoint_left.2 fun a ha ha' => ?_
    rcases Finset.mem_union.1 (hpool ha') with h1 | h1
    · exact Finset.disjoint_left.1 hP.libThr ha h1
    · exact Finset.disjoint_left.1 hBsn h1 (hops ha)
  · refine Finset.disjoint_left.2 fun a ha ha' => ?_
    rcases Finset.mem_union.1 (htok ha) with h1 | h1
    · exact Finset.disjoint_left.1 hP.libTok h1 ha'
    · rcases Finset.mem_union.1 ha' with h2 | h2
      · exact Finset.disjoint_left.1 hBsn h1 (hops h2)
      · exact Finset.disjoint_left.1 hBsn h1 (hoos h2)
  · refine Finset.disjoint_left.2 fun a ha ha' => ?_
    rcases Finset.mem_union.1 (hpool ha') with h1 | h1
    · exact Finset.disjoint_left.1 hP.libPrivThr ha h1
    · exact Finset.disjoint_left.1 hBsn h1 (hps ha)
  · intro z₁ hz₁
    have hr := pk_step_runs hs hF hz₁
    obtain ⟨-, htbl⟩ := Step.doms hs
    rw [pk_tkn_fits hz₁]
    have hold := hP.oldTok z hF
    rw [pk_tkn_fits hF] at hold
    refine Finset.disjoint_left.2 fun a ha hap => ?_
    have hB : a ∉ B := fun hB => Finset.disjoint_left.1 hBsn hB (hps hap)
    simp only [Finset.mem_union] at ha
    rcases ha with (ha | ha) | ha
    · have := htbl (Finset.mem_union_right _ ha)
      simp only [Finset.mem_union] at this
      rcases this with (h1 | h1) | h1
      · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
      · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
      · exact hB h1
    · have := htbl (Finset.mem_union_left _ ha)
      simp only [Finset.mem_union] at this
      rcases this with (h1 | h1) | h1
      · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
      · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
      · exact hB h1
    · rcases Finset.mem_union.1 (hr ha) with h1 | h1
      · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
      · exact hB h1

omit [Nominal 𝔸 Y] in
private theorem pk_bstep_empty {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    {σ₂' : Cfg 𝔸 S W Fml Y}
    (h : BStep M sem (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y) s B N l
      σ₂') : False := by
  cases h <;> simp_all

omit [Nominal 𝔸 Y] in
omit [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem pk_step_empty {s : 𝔸} {B N : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {g : Part 𝔸 W Fml} {σ₂' : Cfg 𝔸 S W Fml Y}
    (h : Step M sem ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
      Cfg 𝔸 S W Fml Y).withTbl T) g s B N σ₂') : False := by
  cases h <;> simp_all [Cfg.withTbl]

private theorem pk_lzThr_start {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {sn B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (h : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G Rs (LzSt.start S Y g o sn) B N l x₁) :
    ∃ a, x₁.pool.pool.val a ≠ none := by
  generalize hx : LzSt.start S Y g o sn = x₀ at h
  cases h with
  | out _ hb =>
    simp only [LzSt.start] at hx
    obtain ⟨rfl, -⟩ := hx
    exact (pk_bstep_empty hb).elim
  | own _ hs =>
    simp only [LzSt.start] at hx
    obtain ⟨rfl, -⟩ := hx
    exact (pk_step_empty hs).elim
  | @resume σ₂ _ _ _ _ s _ r tk u =>
    refine ⟨s, ?_⟩
    cases tk <;> simp [Cfg.putTok, Cfg.setThr]

private theorem pk_lzPub_start {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (h : LzPub sem (SSA.SC.Pool.Env.liberal M sem E F) (LzSt.start S Y g o sn) l x₁) : False := by
  generalize hx : LzSt.start S Y g o sn = x₀ at h
  cases h with
  | rel hℓ =>
    simp only [LzSt.start] at hx
    obtain ⟨rfl, -⟩ := hx
    simp [Tbl.nil] at hℓ
  | stop ha =>
    simp only [LzSt.start] at hx
    obtain ⟨rfl, -⟩ := hx
    simp [Tbl.nil] at ha

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
omit [Nominal 𝔸 Z] in
private theorem pk_bsEnv_empty {E₁ : SSA.Pool.Env 𝔸 W Fml Y} {x y : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₁.Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y} {acc : Bool} (h : BsEnv sem E₁ x B N l acc y)
    (hx : x.1 = ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩)
    (hy : y.1 = ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩) :
    E₁.move x.2.2 B N l acc y.2.2 ∧
      BigJoin ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).part
        (E₁.part y.2.2))
        (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).slots y.2.1 := by
  cases h with
  | env hmE _ _ hprod =>
    simp only at hx hy ⊢
    subst hx
    exact ⟨hmE, hprod⟩
  | take _ ho =>
    simp only at hx
    subst hx
    simp at ho

private theorem pk_move_inv {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml}
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {sn sn' : Finset 𝔸} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v)
    (hv : v.2.2 = Sum.inl (LzSt.start S Y g' o' sn')) :
    ∃ (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml),
      FitsAt sem σ g z ∧ Move sem σ g l v.2.1 g' ∧ Fits sem v.2.1 g' ∧
      Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) ∧ v.1 = D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ LRel NoRes l l₀ ∧
      sn' = sn ∪ B ∪ l.names ∧
      BigJoin ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).part
        ((SSA.SC.Pool.Env.liberal M sem E F).part o'))
        (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).slots g' ∧
      (SSA.SC.Pool.Env.liberal M sem E F).move o B N l₀ acc o' := by
  cases h with
  | mk hF hm hmv hfit hd =>
    rename_i q' B N l z
    simp only at hv
    subst hv
    rw [pk_part_start] at hF
    rw [pk_part_start] at hmv
    erw [pk_part_start] at hmv
    erw [pk_part_start] at hfit
    obtain ⟨hm, -, -, -, -⟩ := hm
    rcases hm with ⟨hthr, -, -⟩ | ⟨hpub, -⟩ |
      ⟨l₀, hrel, hbs, -, -, -, -, hseen, -⟩
    · obtain ⟨a, ha⟩ := pk_lzThr_start hthr
      exact (ha rfl).elim
    · exact (pk_lzPub_start hpub).elim
    · have hseen' : sn' = sn ∪ B ∪ l.names := hseen
      have hbs' : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F)
          ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) B N l₀ acc
          ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g', o') := hbs
      obtain ⟨hmE, hprod⟩ := pk_bsEnv_empty hbs' rfl rfl
      exact ⟨B, N, l, l₀, z, hF, hmv, hfit, hd, rfl, hrel, hseen', hprod, hmE⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
private theorem pk_bsEnv_doms {x y : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Y} {acc : Bool} (h : BsEnv sem E x B N l acc y) :
    y.1.pool.dom = x.1.pool.dom ∧ y.1.out.dom ⊆ x.1.out.dom ∧ y.1.lk = x.1.lk ∧ y.1.th = x.1.th ∧
      BigJoin (y.1.part (E.part y.2.2)) y.1.slots y.2.1 := by
  cases h with
  | env _ _ _ hprod => exact ⟨rfl, subset_rfl, rfl, rfl, hprod⟩
  | take _ _ _ _ hprod =>
    refine ⟨rfl, ?_, rfl, rfl, hprod⟩
    show (_ : FMap _ _).dom ⊆ _
    simp only [Cfg.dropTok, Cfg.dropOut, FMap.dom_erase]
    exact Finset.erase_subset _ _

private theorem pk_lib_doms {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y}
    {acc : Bool} (h : (SSA.SC.Pool.Env.liberal M sem E F).move o B N l₀ acc o') :
    o'.pool.pool.dom ∪ o'.pool.out.dom ⊆ o.pool.pool.dom ∪ o.pool.out.dom ∪ B ∪ o.free := by
  rcases h with ⟨hb, -⟩ | ⟨hbs, -, -⟩
  · cases hb with
    | @out σ₂ σ₂' g₁ g₁' q t Bb N V P l hbs _ _ _ =>
      obtain ⟨-, hdoms, -⟩ := pk_bstep_doms hbs
      intro a ha
      rcases Finset.mem_union.1 (hdoms ha) with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases haV : a ∈ V
        · exact Finset.mem_union_right _ haV
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h1, haV⟩))
    | @own σ₂ σ₂' g₁ g₁' q t Bb N V P hst _ _ _ =>
      obtain ⟨hdoms, -⟩ := Step.doms hst
      intro a ha
      rcases Finset.mem_union.1 (hdoms ha) with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases haV : a ∈ V
        · exact Finset.mem_union_right _ haV
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h1, haV⟩))
  · obtain ⟨hdpool, hdout, -⟩ := pk_bsEnv_doms hbs
    simp only at hdpool hdout
    rw [hdpool]
    intro a ha
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.union_subset_union
      (Finset.Subset.refl _) hdout ha))

private theorem pk_lib_move (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hN : E.Named G) {o o' : LibSt 𝔸 S W Fml Y E.Q} {sn s₁ B N : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y}
    {acc : Bool} (hGs : G ⊆ sn) (hsn : Supports (↑sn : Set 𝔸) o)
    (hs₁p : Supports (↑s₁ : Set 𝔸) o.pool) (hs₁e : Supports (↑s₁ : Set 𝔸) o.env)
    (hs₁f : Disjoint s₁ o.free) (hGf : Disjoint G o.free)
    (hprod : BigJoin (o.pool.part (E.part o.env)) o.pool.slots o.prod)
    (hold : o.pool.lk.dom ∪ o.pool.th.dom ⊆ o.priv ∧ Disjoint o.pool.pool.dom o.pool.out.dom)
    (hBf : Disjoint B o.free) (hgv : Disjoint l₀.given o.free)
    (h : (SSA.SC.Pool.Env.liberal M sem E F).move o B N l₀ acc o') :
    o'.free ⊆ o.free ∧
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o'.pool ∧ Supports (↑s : Set 𝔸) o'.env ∧
        Disjoint s o'.free) ∧
      Disjoint l₀.names o'.free ∧
      o'.pool.pool.dom ⊆ o.pool.pool.dom ∪ B ∪ o.free ∧
      o'.pool.pool.dom ∪ o'.pool.out.dom ⊆ o.pool.pool.dom ∪ o.pool.out.dom ∪ B ∪ o.free ∧
      o'.priv ⊆ o.priv ∪ B ∪ o.free ∧ (l₀ = .quiet ∨ o'.priv = o.priv) ∧ l₀.made ⊆ B ∧
      (o'.pool.lk.dom ∪ o'.pool.th.dom ⊆ o'.priv ∧ Disjoint o'.pool.pool.dom o'.pool.out.dom) ∧
      BigJoin (o'.pool.part (E.part o'.env)) o'.pool.slots o'.prod ∧
      Supports (↑(sn ∪ B ∪ l₀.given) : Set 𝔸) o' := by
  rcases h with ⟨hb, -⟩ | ⟨hbs, hfree, hpriv⟩
  · have hmade := (hb.made hW hM hI hN hGs hsn).1
    cases hb with
    | @out σ₂ σ₂' g₁ g₁' q t Bb N V P l hbs hmd _ hprod' =>
      simp only at hs₁p hs₁e hs₁f hBf hgv hold hGf
      obtain ⟨hσ', hl⟩ := hbs.supports hW hM hI hs₁p
      obtain ⟨hpool, hdoms, hlk, hth, hdisj⟩ := pk_bstep_doms hbs
      have hX : Disjoint (s₁ ∪ Bb ∪ l₀.given) (V \ Bb) := by
        refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
          ⟨hs₁f.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩,
          hgv.mono_right Finset.sdiff_subset⟩
      have hBb : Bb ⊆ Bb \ V ∪ V := fun a ha => by
        by_cases haV : a ∈ V
        · exact Finset.mem_union_right _ haV
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨ha, haV⟩)
      refine ⟨Finset.sdiff_subset, ⟨s₁ ∪ Bb ∪ l₀.given, hσ',
        hs₁e.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left)),
        hX⟩, hX.mono_left (MvLbl.supports_iff.1 hl), ?_, ?_, ?_, Or.inr rfl, (by rw [hmd]; exact Finset.empty_subset _), ⟨by rw [hlk, hth]; exact hold.1, hdisj hold.2⟩, hprod',
        hmade⟩
      · intro a ha
        rcases Finset.mem_union.1 (hpool ha) with h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · rcases Finset.mem_union.1 (hBb h1) with h2 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
          · exact Finset.mem_union_right _ h2
      · intro a ha
        rcases Finset.mem_union.1 (hdoms ha) with h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · rcases Finset.mem_union.1 (hBb h1) with h2 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
          · exact Finset.mem_union_right _ h2
      · exact Finset.subset_union_left.trans Finset.subset_union_left
    | @own σ₂ σ₂' g₁ g₁' q t Bb N V P hst hna _ hprod' =>
      simp only at hs₁p hs₁e hs₁f hBf hgv hold hGf
      have hσ' := hst.supports_made hW hI hM hs₁p fun k v κ p hp => absurd hp (hna k v κ p)
      obtain ⟨hpool, -, hdisj⟩ := pk_step_doms hst
      obtain ⟨hdoms, htbl⟩ := Step.doms hst
      have hX : Disjoint (s₁ ∪ Bb) (V \ Bb) :=
        Finset.disjoint_union_left.2 ⟨hs₁f.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
      have hBb : Bb ⊆ Bb \ V ∪ V := fun a ha => by
        by_cases haV : a ∈ V
        · exact Finset.mem_union_right _ haV
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨ha, haV⟩)
      refine ⟨Finset.sdiff_subset, ⟨s₁ ∪ Bb, hσ',
        hs₁e.mono (Finset.coe_subset.2 Finset.subset_union_left), hX⟩,
        by simp [MvLbl.names], ?_, ?_, ?_, Or.inl rfl, by simp [MvLbl.made],
        ⟨?_, hdisj hold.2⟩, hprod', hmade⟩
      · intro a ha
        rcases Finset.mem_union.1 (hpool ha) with h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · rcases Finset.mem_union.1 (hBb h1) with h2 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
          · exact Finset.mem_union_right _ h2
      · intro a ha
        rcases Finset.mem_union.1 (hdoms ha) with h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · rcases Finset.mem_union.1 (hBb h1) with h2 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
          · exact Finset.mem_union_right _ h2
      · intro a ha
        rcases Finset.mem_union.1 ha with h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · rcases Finset.mem_union.1 (hBb h1) with h2 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
          · exact Finset.mem_union_right _ h2
      · intro a ha
        rcases Finset.mem_union.1 (htbl ha) with h1 | h1
        · exact Finset.mem_union_left _ (hold.1 h1)
        · exact Finset.mem_union_right _ h1
  · obtain ⟨hdpool, hdout, hlk, hth, hprod'⟩ := pk_bsEnv_doms hbs
    simp only at hdpool hdout hlk hth hprod'
    have hGs₁ : G ⊆ s₁ ∪ G := Finset.subset_union_right
    have hpr : Supports (↑(s₁ ∪ G) : Set 𝔸) o.prod :=
      Cfg.supports_prod (hs₁p.mono (Finset.coe_subset.2 Finset.subset_union_left))
        (supports_iff_supp.2 (hN.supp_part hGs₁
          (hs₁e.mono (Finset.coe_subset.2 Finset.subset_union_left)))) hprod
    obtain ⟨h1, h2⟩ := hbs.made hN hGs₁ (supports_pair
      (hs₁p.mono (Finset.coe_subset.2 Finset.subset_union_left))
      (supports_pair hpr (hs₁e.mono (Finset.coe_subset.2 Finset.subset_union_left))))
    have hX : Disjoint (s₁ ∪ G ∪ B ∪ l₀.given) o'.free := by
      rw [hfree]
      exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_left.2 ⟨hs₁f, hGf⟩, hBf⟩, hgv⟩
    obtain ⟨hσo, hgo, heo, hfo, hpo⟩ := LibSt.supports_iff.1 hsn
    obtain ⟨h3, -⟩ := hbs.made hN hGs (supports_pair hσo (supports_pair hgo heo))
    refine ⟨by rw [hfree], ⟨s₁ ∪ G ∪ B ∪ l₀.given,
      fun π hπ => congrArg Prod.fst (h1 π hπ), fun π hπ => congrArg (fun y => y.2.2) (h1 π hπ),
      hX⟩, hX.mono_left (MvLbl.supports_iff.1 h2), ?_, ?_, ?_, Or.inr hpriv, hbs.fresh hN,
      ⟨by rw [hlk, hth, hpriv]; exact hold.1, ?_⟩, hprod', ?_⟩
    · rw [hdpool]
      intro a ha
      exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
    · rw [hdpool]
      exact Finset.union_subset_union subset_rfl hdout |>.trans
        (Finset.subset_union_left.trans Finset.subset_union_left)
    · rw [hpriv]
      exact Finset.subset_union_left.trans Finset.subset_union_left
    · rw [hdpool]
      exact hold.2.mono_right hdout
    · have hss : sn ⊆ sn ∪ B ∪ l₀.given :=
        Finset.subset_union_left.trans Finset.subset_union_left
      refine LibSt.supports_iff.2 ⟨fun π hπ => congrArg Prod.fst (h3 π hπ),
        fun π hπ => congrArg (fun y => y.2.1) (h3 π hπ),
        fun π hπ => congrArg (fun y => y.2.2) (h3 π hπ), ?_, ?_⟩
      · rw [hfree]; exact hfo.trans hss
      · rw [hpriv]; exact hpo.trans hss

theorem PreStart.proof_move (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hN : E.Named G)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml} {o o' : LibSt 𝔸 S W Fml Y E.Q}
    {sn sn' : Finset 𝔸} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v)
    (hv : v.2.2 = Sum.inl (LzSt.start S Y g' o' sn')) :
    PreStart M sem E G Rs F v.1 v.2.1 g' o' sn' := by
  have hK' := Known.move hP.known h
  obtain ⟨B, N, l, l₀, z, hF, hmv, hfit, hd, -, hrel, hsn', hprodg, hlib⟩ := pk_move_inv h hv
  obtain ⟨D', σ', q'⟩ := v
  simp only at hv hK' hmv hfit ⊢
  subst hv
  obtain ⟨hfs, hps, hops, hoos, hsD, hσD, hσkD⟩ := (PreStart.names hP)
  obtain ⟨s₀, hs₀σ, hs₀f⟩ := hP.conf
  obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hP.libConf
  obtain ⟨hσs₀, -, hσks₀, -⟩ := pk_cfg_doms hs₀σ
  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  have hBf : Disjoint B o.free := hBD.mono_right (hfs.trans hsD)
  obtain ⟨hgeq, hneq⟩ := hrel.names_noRes
  have hgv : Disjoint l₀.given o.free := by
    rw [← hgeq]; exact hs₀f.mono_left (hmv.given_subset hs₀σ)
  obtain ⟨hff, ⟨s₂, hs₂p, hs₂e, hs₂f⟩, hlf, hpool', hdoms', hpriv', hqp, hmade, hold', hprod',
    hsup⟩ := pk_lib_move hW hI hM hN hP.seen.2.1 hP.seen.2.2.1 hs₁p hs₁e hs₁f hP.gFree
      hP.libProd hP.libOld hBf hgv hlib
  have hg' : g' = stripTok o'.priv o'.prod := pk_bigJoin_empty hprodg
  have hσpool : σ'.pool = σ.pool := hmv.pool_eq
  -- a thread of the pool, or its run token, is no name made and no stand-in
  have hσn : ∀ a, a ∈ σ.pool.dom ∪ σ.tok.dom → a ∉ B ∧ a ∉ o.free := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact ⟨fun hB => Finset.disjoint_left.1 hBD hB (hσD ha),
        fun hf => Finset.disjoint_left.1 hs₀f (hσs₀ ha) hf⟩
    · exact ⟨fun hB => Finset.disjoint_left.1 hBD hB (hσkD ha),
        fun hf => Finset.disjoint_left.1 hs₀f (hσks₀ ha) hf⟩
  have hsn's : sn ∪ B ∪ l₀.given ⊆ sn' := by
    rw [hsn', hneq]
    exact Finset.union_subset_union subset_rfl (MvLbl.given_subset_names l₀)
  have hsupo : Supports (↑sn' : Set 𝔸) o' := hsup.mono (Finset.coe_subset.2 hsn's)
  obtain ⟨-, hprs, -, -, hpvs⟩ := LibSt.supports_iff.1 hsupo
  have hGf' : Disjoint G o'.free := hP.gFree.mono_right hff
  have hsnsn' : sn ⊆ sn' := by
    rw [hsn']; exact Finset.subset_union_left.trans Finset.subset_union_left
  refine
    { known := hK'
      seen := ⟨LzSt.seen_subset (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
          hK'.state), hP.seen.2.1.trans hsnsn', hsupo, ?_⟩
      libProd := hprod'
      conf := ⟨s₀ ∪ l.names, hmv.supports (hs₀σ.mono (Finset.coe_subset.2
          Finset.subset_union_left)) Finset.subset_union_right,
        Finset.disjoint_union_left.2 ⟨hs₀f.mono_right hff, by rw [hneq]; exact hlf⟩⟩
      libConf := ⟨s₂, hs₂p, hs₂e, hs₂f⟩
      outThr := by obtain ⟨z', hz'⟩ := hfit; exact hz'.out.symm
      libThr := ?_
      libTok := ?_
      libPrivThr := ?_
      libOld := hold'
      tkFree := ?_
      gFree := hGf'
      oldTok := ?_ }
  · -- the part shown after the move has the names seen
    rw [hg']
    intro π hπ
    rw [stripTok_smul, hprs π hπ, FinPerm.map_eq_of_fixes fun a ha => hπ a (hpvs ha)]
  · rw [hσpool]
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨haB, haf⟩ := hσn a (Finset.mem_union_left _ ha')
    have hx := hpool' ha
    simp only [Finset.mem_union] at hx
    rcases hx with (h1 | h1) | h1
    · exact Finset.disjoint_left.1 hP.libThr h1 ha'
    · exact haB h1
    · exact haf h1
  · have htok : σ'.tok.dom ⊆ σ.tok.dom := by
      cases hmv with
      | quiet _ => exact Finset.Subset.refl _
      | node _ _ => exact Finset.Subset.refl _
      | cont _ _ _ => exact (LRel.not_cont hrel).elim
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨haB, haf⟩ := hσn a (Finset.mem_union_right _ (htok ha))
    have hx := hdoms' ha'
    simp only [Finset.mem_union] at hx
    rcases hx with ((h1 | h1) | h1) | h1
    · exact Finset.disjoint_left.1 hP.libTok (htok ha) (Finset.mem_union_left _ h1)
    · exact Finset.disjoint_left.1 hP.libTok (htok ha) (Finset.mem_union_right _ h1)
    · exact haB h1
    · exact haf h1
  · rw [hσpool]
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨haB, haf⟩ := hσn a (Finset.mem_union_left _ ha')
    have hx := hpriv' ha
    simp only [Finset.mem_union] at hx
    rcases hx with (h1 | h1) | h1
    · exact Finset.disjoint_left.1 hP.libPrivThr h1 ha'
    · exact haB h1
    · exact haf h1
  · -- the tokens of the part shown are tokens of the product, which has no stand-in
    rw [hg']
    have hGs₂ : G ⊆ s₂ ∪ G := Finset.subset_union_right
    have hpr : Supports (↑(s₂ ∪ G) : Set 𝔸) o'.prod :=
      Cfg.supports_prod (hs₂p.mono (Finset.coe_subset.2 Finset.subset_union_left))
        (supports_iff_supp.2 (hN.supp_part hGs₂
          (hs₂e.mono (Finset.coe_subset.2 Finset.subset_union_left)))) hprod'
    exact (Finset.disjoint_union_left.2 ⟨hs₂f, hGf'⟩).mono_left
      ((pk_tkn_strip _ _).1.trans ((tkn_subset_supp _).trans (supports_iff_supp.1 hpr)))
  · -- the whole after the move
    intro z₁ hz₁
    have hDg : Supports (↑D : Set 𝔸) g :=
      (LzSt.supports_iff.1 (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
        hP.known.state)).2.1
    have hzD : tkn z ⊆ D := (tkn_subset_supp z).trans
      (supports_iff_supp.1 (Cfg.supports_prod hP.known.pool hDg hF.prod))
    have hold := hP.oldTok z hF
    have hr := Move.whole_runs hmv hF hz₁.prod
    rw [pk_tkn_fits hz₁]
    cases hrel with
    | quiet =>
      cases hmv with
      | quiet _ =>
        simp only at hr
        rw [hr, ← pk_tkn_fits hF]
        refine Finset.disjoint_left.2 fun a ha hap => ?_
        have hx := hpriv' hap
        simp only [Finset.mem_union] at hx
        rcases hx with (h1 | h1) | h1
        · exact Finset.disjoint_left.1 hold ha h1
        · exact Finset.disjoint_left.1 hBD h1 (hzD ha)
        · rcases Finset.mem_union.1 (pk_tkn_whole hF.prod hs₀σ ha) with h2 | h2
          · exact Finset.disjoint_left.1 hP.tkFree h2 h1
          · exact Finset.disjoint_left.1 hs₀f h2 h1
    | node l₁ =>
      cases hmv with
      | node hact _ =>
        simp only at hr
        have hpv : o'.priv = o.priv := by
          rcases hqp with h1 | h1
          · cases h1
          · exact h1
        rw [hpv]
        have htb := pk_eact_dom hact
        have hra := pk_adj_dom l₁ z
        rw [← hr] at hra
        rw [pk_tkn_fits hF] at hold
        refine Finset.disjoint_left.2 fun a ha hap => ?_
        have hB : a ∉ B := fun hB => Finset.disjoint_left.1 hBD hB (hps.trans hsD hap)
        have hmB : a ∉ l₁.made := fun hm => hB (hmade hm)
        simp only [Cfg.withTbl, Finset.mem_union] at ha
        rcases ha with (ha | ha) | ha
        · have := htb (Finset.mem_union_right _ ha)
          simp only [Finset.mem_union] at this
          rcases this with (h1 | h1) | h1
          · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
          · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
          · exact hmB h1
        · have := htb (Finset.mem_union_left _ ha)
          simp only [Finset.mem_union] at this
          rcases this with (h1 | h1) | h1
          · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
          · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
          · exact hmB h1
        · rcases Finset.mem_union.1 (hra ha) with h1 | h1
          · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
          · exact hmB h1
    | cont _ _ _ hx => exact hx.elim

theorem PreStart.proof_move_part {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml}
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {sn sn' : Finset 𝔸} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v)
    (hv : v.2.2 = Sum.inl (LzSt.start S Y g' o' sn')) :
    g' = stripTok o'.priv o'.prod := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hprodg, -⟩ := pk_move_inv h hv
  exact pk_bigJoin_empty hprodg

theorem PreStart.proof_free_of_part (hN : E.Named G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hg : g = stripTok o.priv o.prod) :
    Disjoint (supp (𝔸 := 𝔸) g.1) o.free := by
  obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hP.libConf
  have hGs₁ : G ⊆ s₁ ∪ G := Finset.subset_union_right
  have hpr : Supports (↑(s₁ ∪ G) : Set 𝔸) o.prod :=
    Cfg.supports_prod (hs₁p.mono (Finset.coe_subset.2 Finset.subset_union_left))
      (supports_iff_supp.2 (hN.supp_part hGs₁
        (hs₁e.mono (Finset.coe_subset.2 Finset.subset_union_left)))) hP.libProd
  rw [hg]
  show Disjoint (supp (𝔸 := 𝔸) o.prod.1) o.free
  exact (Finset.disjoint_union_left.2 ⟨hs₁f, hP.gFree⟩).mono_left (part_fst_supp hpr)

theorem PreOut.proof_step
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {sn : Finset 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hO : PreOut σ o)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).step (D, σ, Sum.inl (LzSt.start S Y g o sn)) v) :
    PreOut v.2.1 o := by
  obtain ⟨-, -, -, hoos, hsD, -, -⟩ := (PreStart.names hP)
  cases h with
  | @mk _ _ σ' _ t B N z hF hs hd =>
  have hBsn : Disjoint B sn := (hd.mono_right Finset.subset_union_left).mono_right hsD
  obtain ⟨hpool, -, -⟩ := pk_step_doms hs
  refine Finset.disjoint_left.2 fun a ha ha' => ?_
  rcases Finset.mem_union.1 (hpool ha) with h1 | h1
  · exact Finset.disjoint_left.1 hO h1 ha'
  · exact Finset.disjoint_left.1 hBsn h1 (hoos ha')

theorem PreOut.proof_move
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml} {o o' : LibSt 𝔸 S W Fml Y E.Q}
    {sn sn' : Finset 𝔸} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hO : PreOut σ o)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v)
    (hv : v.2.2 = Sum.inl (LzSt.start S Y g' o' sn')) :
    PreOut v.2.1 o' := by
  obtain ⟨B, N, l, l₀, z, hF, hmv, -, hd, -, -, -, -, hlib⟩ := pk_move_inv h hv
  obtain ⟨-, -, -, -, -, hσD, -⟩ := (PreStart.names hP)
  obtain ⟨s₀, hs₀σ, hs₀f⟩ := hP.conf
  obtain ⟨hσs₀, -⟩ := pk_cfg_doms hs₀σ
  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  show Disjoint v.2.1.pool.dom o'.pool.out.dom
  rw [hmv.pool_eq]
  refine Finset.disjoint_left.2 fun a ha ha' => ?_
  have hx := pk_lib_doms hlib (Finset.mem_union_right _ ha')
  simp only [Finset.mem_union] at hx
  rcases hx with ((h1 | h1) | h1) | h1
  · exact Finset.disjoint_left.1 hP.libThr h1 ha
  · exact Finset.disjoint_left.1 hO ha h1
  · exact Finset.disjoint_left.1 hBD h1 (hσD ha)
  · exact Finset.disjoint_left.1 hs₀f (hσs₀ ha) h1

end

end SSA.Vc314fd3e.SC.Pool
