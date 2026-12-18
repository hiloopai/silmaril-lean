module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrDetach.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrDetachB.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrDetach.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdThrDetachOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdThrDetachOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hP hat hfit hl hb hacc hMv hF hB htk hstv hJ
    ho hkp ho'
  obtain ⟨a, rfl⟩ := hP
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  have hMv0 := hMv
  cases hb0 with
  | mk hbs hbj =>
  have hbs0 := hbs
  cases hbs with
  | node ht hn hT₀ =>
  cases hn
  cases hT₀ with
  | detach _ Q₀ e₀ hj₀ hsem₀ hth₀ hpart₀ =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hpl0 hT =>
  cases hT with
  | detach _ Q e hj hsemQ hth hpart =>
  rename_i s p p' T₀ κ
  have hW := H.back.w1
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some ht
    rw [h] at hm
    simp [FMap.empty] at hm
  obtain ⟨-, hI⟩ := hat.ftb_inv hpool
  -- the formula of the handle is that of the entry
  have hQ : Q₀ = Q := by
    obtain ⟨R, -, hpR⟩ := Cfg.take_thr hat.prodR ht
    have h1 : ga.2.1.val a = some ⟨Q₀⟩ := hdl_sub (Sub.trans ⟨_, hj₀⟩ ⟨R, join_comm hpR⟩)
    have h2 : ga.2.1.val a = some ⟨Q⟩ := hdl_sub ⟨_, hj⟩
    rw [h1] at h2
    cases h2
    rfl
  subst hQ
  -- the thread in the lazy rest
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  have hplx : bd • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by
    rw [hμ, mul_smul, ← hplx, inv_smul_smul]
  have htx : x.pool.pool.val (μ s) =
      some (Tree.node ⟨.inr .detach, μ a⟩ (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool]; exact Cfg.pool_smul_node μ ht
  have hjμ : Join (μ • p') (hdl W (μ a) (μ • Q₀)) (μ • p) := by
    have := NomSepAlg.join_smul μ hj₀
    rwa [smul_hdl] at this
  have hprodx : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  obtain ⟨Fr, -, hjFr⟩ := Cfg.take_thr hprodx htx
  have hmem : μ a ∈ tkn x.prod :=
    tkn_subset_of_join hjFr (tkn_subset_of_join (join_comm hjμ) (by rw [tkn_hdl]; simp))
  have hbda : bd (μ a) = μ a :=
    hat.proph.fix (tkn_subset_of_supports hI.seenProd hmem)
      (Finset.disjoint_left.1 hI.tkWait hmem)
  have hθa : θ a = μ a := by rw [← hbdμ, FinPerm.mul_apply, hbda]
  -- the names of the real state after
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hρ's, -⟩ := BStep.supports hW H.back.pers H.back.noInv hbs0 hs₀ρ
  have hgiv : s₀ ∪ ∅ ∪ (MvLbl.node (Lbl.detach a) : MvLbl 𝔸 W Fml Y).given = s₀ := by
    change s₀ ∪ ∅ ∪ ∅ = s₀
    simp
  rw [hgiv] at hρ's
  have has₀ : a ∈ s₀ := FMap.dom_subset_of_supports
    (Tbl.supports_iff.1 (Cfg.supports_tbl hs₀σ)).2 (FMap.mem_dom_of_eq_some hth)
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.thDel a)) :=
    hMv0.supports hs₀σ (by simp [MvLbl.names, Lbl.names, has₀])
  have hgas : Supports (↑s₀ : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hnames : ∃ s' : Finset 𝔸, s' ⊆ D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1 ∧
      Supports (↑s' : Set 𝔸) (σr.withTbl (σr.toTbl.thDel a)) ∧
      Supports (↑s' : Set 𝔸)
        ((ρ.setThr s (κ PUnit.unit) p', ga', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ b ∈ s', θ b ∈ Dl ∪ ∅ ∪ supp (𝔸 := 𝔸) zl.1 :=
    ⟨s₀, hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left), hσ's,
      fun π hπ => Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ)),
      fun b hb => Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))⟩
  have C : FtdCtx M sem E fz own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl σl zl s a κ p
      p' Q₀ e μ :=
    { H := H, hat := hat, hfit := hfit, hacc := hacc, hFl := hFl, hb := hb, hMv := hMv0, hF := hF,
      ht := ht, hj₀ := hj₀, hsemQ := hsemQ, hth := hth, hpart := hpart, hbj := hbj, ho := ho,
      hpool := hpool, hpool' := hkp hpool, hout' := ho' (hkp hpool), hI := hI, hbdμ := hbdμ,
      htx := htx, hjμ := hjμ, hbda := hbda, hθa := hθa, hmem := hmem, hnames := hnames }
  -- the entry in the real table, and what the relation says of it
  have hthθ : (θ • σr.toTbl).th.val (μ a) = some (θ • (Q₀, e)) := by
    rw [← hθa]; exact FMap.smul_val_of_some θ hth
  have hT : (θ • σr.toTbl).th.val (μ a) = _ := hat.tbl.th (μ a)
  rw [hthθ] at hT
  by_cases hA : μ a ∈ (bd • x.pool).th.dom
  · rw [ite_eq_left hA] at hT
    by_cases hc : μ a ∈ x.priv ∨ μ a ∈ σl.th.dom
    · rw [ite_eq_left hc] at hT
      have h1 : (bd • x.pool.th).val (μ a) = some (θ • (Q₀, e)) := hT.symm
      rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hbda] at h1
      obtain ⟨e₁, he₁, he₁'⟩ := Option.map_eq_some_iff.1 h1
      have hxth : x.pool.th.val (μ a) = some (μ • (Q₀, e)) := by
        rw [he₁, ← inv_smul_smul bd e₁, he₁', smul_smul, ← hμ]
      by_cases hP : μ a ∈ x.priv
      · exact ftd_own_priv C hxth hP
      · exact ftd_own_copy C hxth hP (hc.resolve_left hP)
    · rw [ite_eq_right hc] at hT
      cases hT
  · rw [ite_eq_right hA] at hT
    by_cases hpk : μ a ∈ (∅ : Finset 𝔸) ∨ μ a ∈ x.park.2.1.dom
    · rw [ite_eq_left hpk] at hT
      cases hT
    · rw [ite_eq_right hpk] at hT
      exact ftd_out C hA (fun h => hpk (Or.inr h)) hT.symm

end

end SSA.Vf590ad4c.SC.Pool
