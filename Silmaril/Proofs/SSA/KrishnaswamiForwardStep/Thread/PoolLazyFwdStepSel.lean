module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSel.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepSel.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_cell_of_join_cell {p₀ p : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) :
    ∃ c, p.2.2.1.val ℓ = some c ∧ c.fml = cl.fml ∧ (cl.held = true → c.held = true) := by
  have k := cells_at h ℓ
  have e : (cell W ℓ cl : Part 𝔸 W Fml).2.2.1.val ℓ = some cl := FMap.val_single_self ℓ cl
  rw [e] at k
  cases hp : p₀.2.2.1.val ℓ with
  | none =>
    rw [hp] at k
    exact ⟨cl, (OJoin.none_left_iff.1 k), rfl, id⟩
  | some b =>
    rw [hp] at k
    obtain ⟨c, hc, he⟩ := OJoin.some_some_iff.1 k
    obtain ⟨h1, h2, -, -, h5⟩ := LCell.cjoin_iff.1 hc
    exact ⟨c, he, h2.trans h1, fun hh => by rw [h5, hh, Bool.or_true]⟩

theorem proof_fwd_priv_apart {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    Disjoint x.priv (l.2.1.lk.dom ∪ l.2.1.th.dom) := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hI⟩
  · rw [hx]; exact Finset.disjoint_empty_left _
  · exact hI.privApart

end

theorem proof_th_of_part_hdl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {q q₀ : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (c, q)) {n : 𝔸} {Q : Fml} (hj : Join q₀ (hdl W n Q) q) :
    n ∈ σ.th.dom := by
  have hsub : Sub (σ.part g (.thr s)) z :=
    sub_of_slot hF.prod (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
  rw [Cfg.part_thr_of hs] at hsub
  have h1 : (hdl W n Q : Part 𝔸 W Fml).2.1.val n = some ⟨Q⟩ := FMap.val_single_self n _
  obtain ⟨e', he'⟩ := hdl_sub' ((Sub.of_join_right hj).trans hsub) h1
  have ha := hF.agree.hdls n
  rw [he'] at ha
  cases hn : σ.th.val n with
  | none => rw [hn] at ha; cases ha
  | some e => exact FMap.mem_dom_of_eq_some hn

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwd_priv_fixed {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    ∀ a ∈ x.priv, bdPerm pre a = a := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hI⟩
  · intro a ha
    rw [hx] at ha
    exact absurd ha (Finset.notMem_empty a)
  · intro a ha
    refine bdPerm_apply_of (fun b hb e => ?_) (fun b hb e => ?_)
    · exact Finset.disjoint_left.1 hI.privWait ha (e ▸ hat.proph.wait b hb)
    · exact hat.proph.seen b hb (e ▸ hI.seenPriv ha)

end

theorem proof_backTbl_th {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ τ' : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ x τ) (n : 𝔸) (hsel : SelTh ρ Pc x n)
    (hl : σ'.lk = σ.lk) (hl' : τ'.lk = τ.lk)
    (ht : ∀ a, a ≠ n → σ'.th.val a = σ.th.val a) (ht' : ∀ a, a ≠ n → τ'.th.val a = τ.th.val a)
    (hn : τ'.th.val n = σ'.th.val n) : BackTbl ρ Pc σ' x τ' := by
  refine ⟨fun ℓ => ?_, fun a => ?_⟩
  · rw [hl', h.lk ℓ, hl]
  · by_cases ha : a = n
    · subst ha
      rw [hn, ite_eq_right hsel.1, ite_eq_right hsel.2]
    · have hd : a ∈ σ'.th.dom ↔ a ∈ σ.th.dom := by
        rw [FMap.mem_dom_iff, FMap.mem_dom_iff, ht a ha]
      rw [ht' a ha, h.th a, ht a ha]
      simp only [hd]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwd_selTh' {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hck : CopyKept θ pre x σr σr') {n : 𝔸} (hnp : n ∉ x.priv)
    (hsome : (θ • σr).th.val n ≠ none) (hch : (θ • σr').th.val n ≠ (θ • σr).th.val n) :
    SelTh (bdPerm pre) ∅ x n := by
  have hown : n ∉ (bdPerm pre • x.pool).th.dom := by
    intro hd
    obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hd
    have he' : (bdPerm pre • x.pool.th).val n = some e := he
    rw [FMap.smul_val] at he'
    obtain ⟨e0, he0, -⟩ := Option.map_eq_some_iff.1 he'
    have hna : bdPerm pre ((bdPerm pre)⁻¹ n) = n := FinPerm.apply_inv_self _ n
    have ha : (bdPerm pre)⁻¹ n ∉ x.priv := fun h => by
      have := proof_fwd_priv_fixed hat _ h
      rw [hna] at this
      rw [← this] at h
      exact hnp h
    apply hch
    have := hck.2 _ (Finset.mem_sdiff.2 ⟨FMap.mem_dom_of_eq_some he0, ha⟩)
    rwa [hna] at this
  refine ⟨hown, fun hc => ?_⟩
  rcases hc with hc | hc
  · exact absurd hc (Finset.notMem_empty n)
  · have := hat.tbl.th n
    rw [ite_eq_right hown, ite_eq_left (Or.inr hc)] at this
    exact hsome this

theorem proof_fwd_selTh {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hck : CopyKept θ pre x σr σr') {n : 𝔸} (hn : n ∈ σl.th.dom)
    (hsome : (θ • σr).th.val n ≠ none) (hch : (θ • σr').th.val n ≠ (θ • σr).th.val n) :
    SelTh (bdPerm pre) ∅ x n :=
  proof_fwd_selTh' hat hck (fun h =>
    Finset.disjoint_left.1 (proof_fwd_priv_apart hat) h (Finset.mem_union_right _ hn)) hsome hch

theorem proof_fwd_selLk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hck : CopyKept θ pre x σr σr') {n : 𝔸} (hn : n ∈ σl.lk.dom)
    (hsome : (θ • σr).lk.val n ≠ none) (hch : (θ • σr').lk.val n ≠ (θ • σr).lk.val n) :
    SelLk (bdPerm pre) ∅ x n := by
  have hnp : n ∉ x.priv := fun h =>
    Finset.disjoint_left.1 (proof_fwd_priv_apart hat) h (Finset.mem_union_left _ hn)
  refine ⟨fun e he hc => ?_, fun hnone hc => ?_⟩
  · rcases hc with hc | hc
    · exact hnp hc
    have he' : (bdPerm pre • x.pool.lk).val n = some e := he
    rw [FMap.smul_val] at he'
    obtain ⟨e0, he0, he0e⟩ := Option.map_eq_some_iff.1 he'
    have hna : bdPerm pre ((bdPerm pre)⁻¹ n) = n := FinPerm.apply_inv_self _ n
    have ha : (bdPerm pre)⁻¹ n ∉ x.priv := fun h => by
      have := proof_fwd_priv_fixed hat _ h
      rw [hna] at this
      rw [← this] at h
      exact hnp h
    apply hch
    have := hck.1 _ (Finset.mem_sdiff.2 ⟨FMap.mem_dom_of_eq_some he0, ha⟩) (fun e' he' => by
      rw [he0] at he'
      obtain rfl := Option.some.inj he'
      rw [← he0e] at hc
      simpa using hc)
    rwa [hna] at this
  · rcases hc with hc | hc
    · exact absurd hc (Finset.notMem_empty n)
    · have := hat.tbl.lk n
      simp only [hnone, ite_eq_left (Or.inr hc)] at this
      exact hsome this

theorem proof_fwd_own_fixed {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    ∀ a ∈ x.pool.th.dom, bdPerm pre a = a := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hI⟩
  · intro a ha
    rw [hx] at ha
    exact absurd ha (by simp [LzSt.start, Tbl.nil])
  · intro a ha
    have hseen : x.pool.th.dom ⊆ x.seen :=
      FMap.dom_subset_of_supports fun π hπ => congrArg Tbl.th (Cfg.supports_tbl hI.seenPool π hπ)
    refine bdPerm_apply_of (fun b hb e => ?_) (fun b hb e => ?_)
    · exact Finset.disjoint_left.1 hI.ownWait (Finset.mem_union_right _ ha) (e ▸ hat.proph.wait b hb)
    · exact hat.proph.seen b hb (e ▸ hseen ha)

theorem proof_fwd_notMem_own_th {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) {Pc : Finset 𝔸} {n : 𝔸}
    (hsel : SelTh (bdPerm pre) Pc x n) : n ∉ x.pool.th.dom := fun hn => by
  apply hsel.1
  obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hn
  have h1 : (bdPerm pre • x.pool.th).val (bdPerm pre n) = some (bdPerm pre • e) := by
    rw [FMap.smul_val_apply, he]; rfl
  rw [proof_fwd_own_fixed hat n hn] at h1
  exact FMap.mem_dom_of_eq_some h1

end

theorem BackPool.proof_of_th_dom {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y}
    (h : BackPool ρ σ x τ) (hd : ∀ a ∈ x.pool.th.dom, (a ∈ σ'.th.dom ↔ a ∈ σ.th.dom)) :
    BackPool ρ σ' x τ := by
  refine ⟨h.pool, h.tok, h.out, ?_⟩
  have e : x.pool.th.dom.filter (fun a => a ∉ x.priv ∧ a ∉ σ'.th.dom) =
      x.pool.th.dom.filter (fun a => a ∉ x.priv ∧ a ∉ σ.th.dom) :=
    Finset.filter_congr (fun a ha => by rw [hd a ha])
  rw [e]
  exact h.rest

theorem proof_backTbl_lk_read {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ x τ) {m : 𝔸} (hsel : SelLk ρ Pc x m) : τ.lk.val m = σ.lk.val m := by
  rw [h.lk m]
  cases hx : (ρ • x.pool).lk.val m with
  | none => simp only [ite_eq_right (hsel.2 hx)]
  | some e₀ => simp only [ite_eq_right (hsel.1 e₀ hx)]

theorem proof_backTbl_th_read {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ x τ) {n : 𝔸} (hsel : SelTh ρ Pc x n) : τ.th.val n = σ.th.val n := by
  rw [h.th n, ite_eq_right hsel.1, ite_eq_right hsel.2]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
theorem proof_lkIns_smul_self (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (ℓ : 𝔸)
    (e : Fml × LockE (Part 𝔸 W Fml)) : (π • T.lkIns ℓ e).lk.val (π ℓ) = some (π • e) := by
  rw [Tbl.smul_lk, FMap.smul_val_apply]
  simp [Tbl.lkIns]

omit [Infinite 𝔸] in
theorem proof_lkDel_smul_self (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (ℓ : 𝔸) :
    (π • T.lkDel ℓ).lk.val (π ℓ) = none := by
  rw [Tbl.smul_lk, FMap.smul_val_apply]
  simp [Tbl.lkDel]

omit [Infinite 𝔸] in
theorem proof_thIns_smul_self (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (a : 𝔸)
    (e : Fml × ThrE (Part 𝔸 W Fml)) : (π • T.thIns a e).th.val (π a) = some (π • e) := by
  rw [Tbl.smul_th, FMap.smul_val_apply]
  simp [Tbl.thIns]

omit [Infinite 𝔸] in
theorem proof_thDel_smul_self (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (a : 𝔸) :
    (π • T.thDel a).th.val (π a) = none := by
  rw [Tbl.smul_th, FMap.smul_val_apply]
  simp [Tbl.thDel]

theorem proof_fwd_priv_pool {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) : Disjoint x.priv l.2.1.pool.dom := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hI⟩
  · rw [hx]; exact Finset.disjoint_empty_left _
  · exact hI.privThr

theorem proof_fwd_park_pool {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    Disjoint x.park.2.1.dom l.2.1.pool.dom := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hI⟩
  · rw [hx]
    show Disjoint (emp : Part 𝔸 W Fml).2.1.dom _
    rw [part_emp]
    simp
  · exact Finset.disjoint_left.2 fun a ha => (hI.deadThr a ha).1

theorem proof_fwd_th_none {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    {n : 𝔸} (hp : n ∈ σl.pool.dom) (hnone : (θ • σr).th.val n = none) : σl.th.val n = none := by
  have e : (θ • σr).th.val n = _ := hat.tbl.th n
  by_cases ho : n ∈ (bdPerm pre • x.pool).th.dom
  · rw [ite_eq_left ho] at e
    by_cases hc : n ∈ x.priv ∨ n ∈ σl.th.dom
    · rw [ite_eq_left hc] at e
      obtain ⟨b, hb⟩ := FMap.mem_dom_iff.1 ho
      rw [hb, hnone] at e
      cases e
    · cases h : σl.th.val n with
      | none => rfl
      | some b => exact absurd (Or.inr (FMap.mem_dom_of_eq_some h)) hc
  · rw [ite_eq_right ho] at e
    have hpk : n ∉ x.park.2.1.dom := fun h => Finset.disjoint_left.1 (proof_fwd_park_pool hat) h hp
    rw [ite_eq_right (by simp [hpk])] at e
    rw [← e, hnone]

end

end SSA.V15c66f83.SC.Pool
