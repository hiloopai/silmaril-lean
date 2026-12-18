module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdStepSkel.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepHeap.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepLem.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackInvStep.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdPriv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepSkel.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V086d6bf5.SC.Pool (fwd_step_keys fwd_step_slotFree fwdk_keyFree fwdk_keys_of)
open _root_.SSA.V3d458426.SC.Pool (fwdp_cpHeld fwdp_step fwdp_step_lk)
open _root_.SSA.V96c4f21a.SC.Pool (fwdk_tbl_of)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdAt_step_names {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q} {t : 𝔸}
    {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    {Dl : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {tl : 𝔸} {Bl Nl : Finset 𝔸} {zl : Part 𝔸 W Fml}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hF : FitsAt sem σr ((Env.goOn M sem E F d).part q) z)
    (hs : Step M sem σr ((Env.goOn M sem E F d).part q) t B N σr')
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl) (hsl : Step M sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) tl Bl Nl σl')
    (hdl : Disjoint Bl (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    (hsafe : SafeActs M σl) (hout : q.1.pool ≠ FMap.empty → σr'.out = FMap.empty)
    (s' : Finset 𝔸) (hs'D : s' ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1)
    (hs'σ : Supports (↑s' : Set 𝔸) σr')
    (hs'θ : ∀ a ∈ s', θ a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ • σr') σl')
    (hrest : BackPool (bdPerm pre) σl' x (θ • q.1))
    (htbl : BackTbl (bdPerm pre) ∅ σl' x ((θ • q.1).withTbl (θ • σr').toTbl)) :
    FwdAt M sem E own G Rs F τz d θ pre
      (gh.made ((σl'.lk.dom ∪ σl'.th.dom) \ (σl.lk.dom ∪ σl.th.dom))) x
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q) (Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl x) := by
  have hW := H.back.w1
  have hstR : (sys M sem (Env.goOn M sem E F d)).step (D, σr, q) (D ∪ N ∪ supp z.1, σr', q) :=
    EStep.mk hF hs hd
  have hstL : (sys M sem (Env.lazyOf M sem E G Rs F)).step (Dl, σl, Sum.inl x)
      (Dl ∪ Nl ∪ supp zl.1, σl', Sum.inl x) := EStep.mk hFl hsl hdl
  have hDD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hDl : Dl ⊆ Dl ∪ Nl ∪ supp zl.1 := Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hR : RoundPool τz (θ • σr) σl := hat.round
  have hBl : Disjoint Bl x.env.free :=
    (Finset.disjoint_union_right.1 hdl).1.mono_right hat.free_known
  have hkey := fwdk_keyFree (fwd_step_keys hsl) hat.keyFree hBl
  -- the entries that the rest made: the names that the step makes are not known before
  obtain ⟨hpK, hplK, hlkK⟩ := hat.lz_known
  have hBD : Disjoint Bl Dl := (Finset.disjoint_union_right.1 hdl).1
  have hpo := fwdp_step H.back.tokSame hsl ⟨hat.privLk, hat.privTh⟩ hat.slotPriv
    (hBD.mono_right hplK)
  exact
    { fixG := hat.fixG
      gKnown := hat.gKnown.trans hDD
      names := ⟨s ∪ s', Finset.union_subset (hsD.trans hDD) hs'D,
        hs'σ.mono (Finset.coe_subset.2 Finset.subset_union_right),
        hsq.mono (Finset.coe_subset.2 Finset.subset_union_left),
        fun a ha => (Finset.mem_union.1 ha).elim (fun h => hDl (hsθ a h)) (hs'θ a)⟩
      restOut := hat.restOut
      st := rfl
      env := hat.env
      round := hround
      proph := hat.proph
      every := hat.every
      rest := hrest
      tbl := htbl
      restTbl := hat.restTbl
      dirty := hat.dirty
      preFst := hat.preFst
      thPriv := hat.thPriv
      prodR := hat.prodR
      phase := fwdPhase_step H.back hat.phase hat.knownL hsafe hFl hsl hdl
        (fun ho => (RoundPool.out_empty hR) ho) (fun ho => (RoundPool.out_empty hround) ho) hout
      libFree := hat.libFree
      tkFree := hat.tkFree
      gFree := hat.gFree
      keyFree := hkey
      slotFree := fwd_step_slotFree hsl hFl (fwdk_keys_of hat.keyFree) hat.slotFree hBl
      privTk := hat.privTk
      freeSeen := hat.freeSeen
      freeWait := hat.freeWait
      pcFreeL := fun hp => Finset.disjoint_union_left.2 ⟨hat.pcFreeL hp,
        Disjoint.mono_left Finset.sdiff_subset (fwdk_tbl_of hkey)⟩
      slotPriv := fwd_step_slotFree hsl hFl hat.priv_keys hat.slotPriv (hBD.mono_right hpK)
      privLk := hpo.1
      privTh := hpo.2
      cpHeld := fwdp_cpHeld hat.cpHeld (fun _ _ _ h => fwdp_step_lk hsl h) (hBD.mono_right hlkK)
      knownL := Known.step hW hat.knownL hstL
      knownR := Known.step hW hat.knownR hstR
      fitL := let ⟨z', hz', _⟩ := hsl.fitsAt hFl; ⟨z', hz'⟩
      fitR := let ⟨z', hz', _⟩ := hs.fitsAt hF; ⟨z', hz'⟩ }

theorem proof_fwdAt_step {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q} {t : 𝔸}
    {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    {Dl : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {tl : 𝔸} {Bl Nl : Finset 𝔸} {zl : Part 𝔸 W Fml}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hF : FitsAt sem σr ((Env.goOn M sem E F d).part q) z)
    (hs : Step M sem σr ((Env.goOn M sem E F d).part q) t B N σr')
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl) (hsl : Step M sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) tl Bl Nl σl')
    (hdl : Disjoint Bl (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    (hsafe : SafeActs M σl) (hout : q.1.pool ≠ FMap.empty → σr'.out = FMap.empty)
    (hN : ∀ a ∈ N, θ a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ • σr') σl')
    (hrest : BackPool (bdPerm pre) σl' x (θ • q.1))
    (htbl : BackTbl (bdPerm pre) ∅ σl' x ((θ • q.1).withTbl (θ • σr').toTbl)) :
    FwdAt M sem E own G Rs F τz d θ pre
      (gh.made ((σl'.lk.dom ∪ σl'.th.dom) \ (σl.lk.dom ∪ σl.th.dom))) x
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q) (Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl x) := by
  obtain ⟨s, hsD, hsσ, -, hsθ⟩ := hat.names
  exact proof_fwdAt_step_names H hat hF hs hd hFl hsl hdl hsafe hout (s ∪ N)
    (Finset.union_subset (hsD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.subset_union_right.trans Finset.subset_union_left))
    (hs.supports H.back.w1 hsσ)
    (fun a ha => (Finset.mem_union.1 ha).elim
      (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ (hsθ a h))) (hN a))
    hround hrest htbl

end

end SSA.Vf590ad4c.SC.Pool
