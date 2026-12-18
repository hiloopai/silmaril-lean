module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdEnvLem.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvLem.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

theorem FwdAtW.proof_rest_cfg0 {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {g : Part 𝔸 W Fml} {sn : Finset 𝔸}
    (hx : x = LzSt.start S Y g x.env sn) : r.2.2.1 = cfg0 S Y := by
  have hθ : ∀ ρ : Cfg 𝔸 S W Fml Y, θ • ρ = cfg0 S Y → ρ = cfg0 S Y := by
    intro ρ h
    have := congrArg (fun c => θ⁻¹ • c) h
    rw [inv_smul_smul] at this
    rw [this, cfg0_smul]
  apply hθ
  have hP := hat.rest
  rw [hx] at hP
  obtain ⟨hpool, htok, hout, r₀, ph, hj1, hj2, hj3⟩ := hP
  have hj1' : Join r₀ (emp : Part 𝔸 W Fml) emp := hj1
  have hr₀ : r₀ = emp := join_func (join_emp r₀) hj1'
  have hph : ph = emp := by
    have hemp : ∀ (P : 𝔸 → Prop) [DecidablePred P],
        ((LzSt.start S Y g x.env sn : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)).pool.th.dom.filter
          P) = ∅ := by
      intro P _; simp [LzSt.start, Tbl.nil, FMap.empty]
    rw [hemp] at hj2
    exact BigJoin.func hj2 BigJoin.empty
  rw [hr₀, hph, NomSepAlg.smul_emp] at hj3
  refine cfg_ext ?_ ?_ ?_ ?_ ?_
  · rw [Cfg.smul_toTbl, hat.restTbl, Tbl.smul_nil]
  · rw [hpool]; exact FMap.smul_empty (bdPerm pre)
  · rw [htok]; exact FMap.smul_empty (bdPerm pre)
  · rw [hout]; exact FMap.smul_empty (bdPerm pre)
  · exact join_func hj3 (join_emp _)

theorem proof_fwdAt_start_at {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    (gh : BkGh 𝔸) {D Dl sn : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    {g gl : Part 𝔸 W Fml} {o ol : LibSt 𝔸 S W Fml Y E.Q}
    (hG : ∀ a ∈ G, θ a = a)
    (hnames : ∃ s : Finset 𝔸, s ⊆ D ∧ Supports (↑s : Set 𝔸) σr ∧
      Supports (↑s : Set 𝔸) ((cfg0 S Y, g, o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s, θ a ∈ Dl)
    (hGD : G ⊆ D) (henv : ol = θ • o) (hR : RoundPool τz (θ • σr) σ)
    (htbl : (θ • σr).toTbl = σ.toTbl) (hgl : gl = (SSA.SC.Pool.Env.liberal M sem E F).part ol)
    (hP : PreStart M sem E G Rs F Dl σ gl (LibSt.noFree ol) sn) (hθg : θ • g = gl)
    (hlib : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) ol.pool ∧ Supports (↑s : Set 𝔸) ol.env ∧
      Disjoint s ol.free)
    (htk : Disjoint (tkn gl) ol.free) (hgf : Disjoint G ol.free)
    (hkf : Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) ol.free)
    (hsf : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part gl i)) ol.free) (hfs : ol.free ⊆ sn)
    (hKl : Known (Env.lazyOf M sem E G Rs F) Dl σ (Sum.inl (LzSt.start S Y gl ol sn)))
    (hK : Known (Env.goOn M sem E F d) D σr (cfg0 S Y, g, o))
    (hfit : Fits sem σ gl) (hfitR : Fits sem σr g) :
    FwdAt M sem E own G Rs F τz d θ [] gh (LzSt.start S Y gl ol sn)
      (D, σr, (cfg0 S Y, g, o)) (Dl, σ, Sum.inl (LzSt.start S Y gl ol sn)) := by
  have hb : bdPerm ([] : List (𝔸 × 𝔸)) = 1 := rfl
  have hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y gl ol sn : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) = gl := by
    exact SSA.Ve2a996fe.SC.Pool.LzSt.shown_start gl ol sn
  have h0 : θ • (cfg0 S Y : Cfg 𝔸 S W Fml Y) = cfg0 S Y := cfg0_smul θ
  have hlk : (θ • σr).lk = σ.lk := congrArg Tbl.lk htbl
  have hth : (θ • σr).th = σ.th := congrArg Tbl.th htbl
  have hgo : g = (SSA.SC.Pool.Env.liberal M sem E F).part o := by
    apply MulAction.injective θ
    show θ • g = θ • (SSA.SC.Pool.Env.liberal M sem E F).part o
    rw [hθg, hgl, henv, lib_part_smul]
  refine
    { fixG := hG
      names := hnames
      restOut := rfl
      gKnown := hGD
      st := rfl
      env := henv
      round := hR
      proph := ?_
      every := ?_
      rest := ?_
      tbl := ?_
      restTbl := rfl
      dirty := ?_
      preFst := List.nodup_nil
      thPriv := by simp [LzSt.start, Tbl.nil, FMap.empty]
      prodR := by rw [← hgo]; exact bigJoin_cfg0 g
      phase := Or.inl ⟨rfl, gl, sn, rfl, hgl, hP⟩
      libFree := hlib
      tkFree := htk
      gFree := hgf
      keyFree := by simpa [LzSt.start, FMap.empty] using hkf
      slotFree := by rw [hsh]; exact hsf
      privTk := by simp [LzSt.start]
      freeSeen := hfs
      freeWait := by simp [LzSt.start]
      pcFreeL := fun h => absurd rfl h
      slotPriv := fun _ _ => Finset.disjoint_empty_right _
      privLk := fun _ _ _ _ _ _ => Finset.disjoint_empty_right _
      privTh := fun _ _ _ _ => Or.inl fun _ _ => Finset.disjoint_empty_right _
      cpHeld := fun ℓ R h => by simp [LzSt.start, Tbl.nil, FMap.empty] at h
      knownL := hKl
      knownR := hK
      fitL := by rw [hsh]; exact hfit
      fitR := hfitR }
  · exact ⟨fun b hb => by simp at hb, fun b hb => by simp at hb, List.nodup_nil,
      fun b hb => by simp at hb, fun c hc => by simp [LzSt.start] at hc⟩
  · intro w hw; simp [LzSt.start] at hw
  · show BackPool (bdPerm []) σ _ (θ • cfg0 S Y)
    rw [hb, h0]
    unfold cfg0
    refine ⟨?_, ?_, ?_, ⟨emp, emp, ?_, ?_, ?_⟩⟩
    · simp only [one_smul]; rfl
    · simp only [one_smul]; rfl
    · simp only [one_smul]; rfl
    · exact SepAlg.join_emp _
    · exact BigJoin.empty
    · simp only [one_smul]; exact SepAlg.join_emp _
  · show BackTbl (bdPerm []) ∅ σ _ ((θ • cfg0 S Y).withTbl (θ • σr).toTbl)
    rw [hb]
    unfold cfg0
    have he1 : ((emp : Part 𝔸 W Fml).2.2.1.dom) = ∅ := rfl
    have he2 : ((emp : Part 𝔸 W Fml).2.1.dom) = ∅ := rfl
    refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · simp only [one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.empty, he1,
        Finset.notMem_empty, or_false, ite_false]
      rw [hlk]
    · simp only [one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.empty, he2,
        Finset.notMem_empty, or_false, ite_false]
      rw [hth]
  · intro ℓ R p h; simp [LzSt.start, Tbl.nil, FMap.empty] at h

theorem FwdAtW.proof_tbl_start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {gh : BkGh 𝔸} {g : Part 𝔸 W Fml} {e : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ [] gh (LzSt.start S Y g e sn) r l) :
    (θ • r.2.1).toTbl = l.2.1.toTbl := by
  obtain ⟨hlk, hth⟩ := hat.tbl
  have hb : bdPerm ([] : List (𝔸 × 𝔸)) = 1 := rfl
  have he1 : ((emp : Part 𝔸 W Fml).2.2.1.dom) = ∅ := rfl
  have he2 : ((emp : Part 𝔸 W Fml).2.1.dom) = ∅ := rfl
  refine tbl_ext (FMap.ext_val (funext fun ℓ => ?_)) (FMap.ext_val (funext fun a => ?_))
  · have := hlk ℓ
    simp only [hb, one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.empty, he1,
      Finset.notMem_empty, or_false, ite_false] at this
    exact this
  · have := hth a
    simp only [hb, one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.empty, he2,
      Finset.notMem_empty, or_false, ite_false] at this
    exact this

end

end SSA.Vf590ad4c.SC.Pool
