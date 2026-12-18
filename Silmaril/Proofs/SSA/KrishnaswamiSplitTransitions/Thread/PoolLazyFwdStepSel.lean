module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdStepSel.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepTbl.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepSkel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepSel.lean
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

theorem proof_fwd_priv_apart {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    Disjoint x.priv (l.2.1.lk.dom ∪ l.2.1.th.dom) := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hI⟩
  · rw [hx]; exact Finset.disjoint_empty_left _
  · exact hI.privApart

theorem proof_fwd_priv_fixed {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    ∀ a ∈ x.priv, bdPerm pre a = a := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hI⟩
  · intro a ha
    rw [hx] at ha
    exact absurd ha (Finset.notMem_empty a)
  · intro a ha
    refine bdPerm_apply_of (fun b hb e => ?_) (fun b hb e => ?_)
    · exact Finset.disjoint_left.1 hI.privWait ha (e ▸ hat.proph.wait b hb)
    · exact hat.proph.seen b hb (e ▸ hI.seenPriv ha)

theorem proof_fwd_selTh' {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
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
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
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
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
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
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    ∀ a ∈ x.pool.th.dom, bdPerm pre a = a := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hI⟩
  · intro a ha
    rw [hx] at ha
    exact absurd ha (by simp [LzSt.start, Tbl.nil, FMap.empty])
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
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {Pc : Finset 𝔸} {n : 𝔸}
    (hsel : SelTh (bdPerm pre) Pc x n) : n ∉ x.pool.th.dom := fun hn => by
  apply hsel.1
  obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hn
  have h1 : (bdPerm pre • x.pool.th).val (bdPerm pre n) = some (bdPerm pre • e) := by
    rw [FMap.smul_val_apply, he]; rfl
  rw [proof_fwd_own_fixed hat n hn] at h1
  exact FMap.mem_dom_of_eq_some h1

theorem proof_fwd_priv_pool {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) : Disjoint x.priv l.2.1.pool.dom := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hI⟩
  · rw [hx]; exact Finset.disjoint_empty_left _
  · exact hI.privThr

theorem proof_fwd_park_pool {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    Disjoint x.park.2.1.dom l.2.1.pool.dom := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hI⟩
  · rw [hx]
    show Disjoint (emp : Part 𝔸 W Fml).2.1.dom _
    rw [part_emp]
    exact Finset.disjoint_empty_left _
  · exact Finset.disjoint_left.2 fun a ha => (hI.deadThr a ha).1

theorem proof_fwd_th_none {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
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

end SSA.Vf590ad4c.SC.Pool
