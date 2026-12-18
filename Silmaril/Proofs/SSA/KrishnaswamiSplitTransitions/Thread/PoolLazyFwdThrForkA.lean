module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrForkA.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdThr.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdTok.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepNew.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepSkel.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackInvThr.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdPriv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrForkA.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V086d6bf5.SC.Pool (fwd_step_pool fwdk_keyFree_rest)
open _root_.SSA.V3d458426.SC.Pool (fwdp_own_held fwdp_slot_known fwdp_step_pool)
open _root_.SSA.Vf0941925.SC.Pool (ftf_lazy_own_move)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftf_fwdAtW_own {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s₁ : 𝔸}
    {B' N' : Finset 𝔸}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hfit : FitsAt sem σr q.2.1 z)
    (hrm : (Env.goOn M sem E F d).move q B N lb acc q')
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl)
    (hkind : OwnKind x.pool x.priv s₁ T₁ k₀)
    (hst : Step M sem (x.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) s₁ B' N' σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      x.pool.pool.val s₁ ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join x.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
      (σ₂'.setRest r').slots g₁')
    (hsup : ∀ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x.pool →
      Supports (↑s₀ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₀)
    (hx' : x' = ⟨σ₂'.setRest r', g₁', x.env, x.wait, x.priv ∪ B', x.bound, x.seen ∪ B', k'⟩)
    (hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x))
    (hacc : acc = true → F x.env.env) (hN' : N' ⊆ x.seen ∪ B')
    (hd : Disjoint B' (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    (hpool : q.1.pool ≠ FMap.empty) (hpool' : q'.1.pool ≠ FMap.empty)
    (hout' : σr'.out = FMap.empty) (hrestOut : q'.1.out = FMap.empty)
    (henv : q'.2.2 = q.2.2)
    (s' : Finset 𝔸) (hs'D : s' ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1)
    (hs'σ : Supports (↑s' : Set 𝔸) σr') (hs'q : Supports (↑s' : Set 𝔸) q')
    (hs'θ : ∀ a ∈ s', θ a ∈ Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ • σr') σl)
    (hproph : Proph pre x')
    (hrest : BackPool (bdPerm pre) σl x' (θ • q'.1))
    (htbl : BackTbl (bdPerm pre) ∅ σl x' ((θ • q'.1).withTbl (θ • σr').toTbl))
    (hrestTbl : q'.1.toTbl = Tbl.nil)
    (hthPriv : x'.pool.th.dom ⊆ x'.priv)
    (hprodR : BigJoin (q'.1.part ((SSA.SC.Pool.Env.liberal M sem E F).part q'.2.2)) q'.1.slots q'.2.1)
    (htk : Disjoint (tkn g₁') x.env.free) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') ∧
    FwdAtW M sem E own G Rs F τz d θ pre gh x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q')
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') := by
  subst hx'
  have hmove := ftf_lazy_own_move (M := M) (G := G) (Rs := Rs) (F := F) (Dl := Dl) (σl := σl)
    (LzThr.own hkind hst hna hj hjk hprod (congrArg Prod.snd hsh) hsup) hacc hN' hsh hFl hd
  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hDD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hDl : Dl ⊆ Dl ∪ N' ∪ supp zl.1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hxs : Supports (↑Dl : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  have hrmv : (sys M sem (Env.goOn M sem E F d)).move (D, σr, q) acc
      (D ∪ N ∪ supp z.1, σr', q') := EMove.mk hfit hrm hMv hF hB
  have hB'D : Disjoint B' Dl := (Finset.disjoint_union_right.1 hd).1
  have hB'f : Disjoint B' x.env.free := hB'D.mono_right hat.free_known
  have hpk : (σ₂'.setRest r').pool.dom ∪ (σ₂'.setRest r').out.dom ⊆
      x.pool.pool.dom ∪ x.pool.out.dom ∪ B' := by have h := fwd_step_pool hst; exact h
  -- the entries that the rest made after: those before and `B'`, which the lazy side does not know
  have hσT := Tbl.supports_iff.1 (Cfg.supports_iff.1 hat.knownL.pool).1
  have hpd : (σ₂'.setRest r').pool.dom ⊆ x.pool.pool.dom ∪ B' := by
    have h := fwdp_step_pool hst; exact h
  have hB'r : ∀ {r : Part 𝔸 W Fml} {φ : Fml}, r ∈ sem φ → supp φ ⊆ Dl → Disjoint (tkn r) B' :=
    fun hr hφ => hB'D.symm.mono_left ((TokNamed.tk_sub H.back.tokNamed hr).trans hφ)
  refine ⟨hmove, ?_⟩
  exact
    { fixG := hat.fixG
      names := ⟨s ∪ s', Finset.union_subset (hsD.trans hDD) hs'D,
        hs'σ.mono (Finset.coe_subset.2 Finset.subset_union_right),
        hs'q.mono (Finset.coe_subset.2 Finset.subset_union_right),
        fun a ha => (Finset.mem_union.1 ha).elim (fun h => hDl (hsθ a h)) (hs'θ a)⟩
      restOut := hrestOut
      gKnown := hat.gKnown.trans hDD
      st := rfl
      env := by
        show x.env = θ • q'.2.2
        rw [henv]
        exact hat.env
      round := hround
      proph := hproph
      every := hat.every
      rest := hrest
      tbl := htbl
      restTbl := hrestTbl
      preFst := hat.preFst
      thPriv := hthPriv
      prodR := hprodR
      phase := by
        rcases hat.phase with ⟨hp, -⟩ | ⟨-, ho, hI⟩
        · exact absurd hp hpool
        refine Or.inr ⟨hpool', hout', ?_⟩
        have hσo : σl.out = FMap.empty := (RoundPool.out_empty hat.round) ho
        exact SSA.V30ccd958.SC.Pool.backInv_thr_own (F := F) (y := (LzSt.noFree x)) H.back hkind hst hna hj hjk hprod
          (congrArg Prod.snd hsh) hsup hI hat.knownL.pool (supports_noFree hxs) hFl
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
          (Move.quiet (congrArg Prod.snd hsh)) hd hσo hσo rfl rfl
      libFree := hat.libFree
      tkFree := htk
      gFree := hat.gFree
      keyFree := fwdk_keyFree_rest hpk subset_rfl hat.keyFree hB'f
      slotFree := fun i hi => by rw [hsh]; exact hat.slotFree i hi
      privTk := hat.privTk_fresh hB'D
      freeSeen := hat.freeSeen.trans Finset.subset_union_left
      freeWait := hat.freeWait
      pcFreeL := fun _ => hat.pcFreeL hpool
      slotPriv := fun i hi => by
        rw [hsh]
        exact Finset.disjoint_union_right.2 ⟨hat.slotPriv i hi,
          hB'D.symm.mono_left (fwdp_slot_known hat.knownL hi)⟩
      privLk := fun n φ e hl r hr =>
        Finset.disjoint_union_right.2 ⟨hat.privLk n φ e hl r hr, hB'r hr (hat.knownL.supp_lk hl)⟩
      privTh := fun n φ e hl => by
        rcases hat.privTh n φ e hl with h | ⟨he, hn⟩
        · exact Or.inl fun r hr =>
            Finset.disjoint_union_right.2 ⟨h r hr, hB'r hr (hat.knownL.supp_th hl)⟩
        · refine Or.inr ⟨he, fun h' => ?_⟩
          rcases Finset.mem_union.1 (hpd h') with h1 | h1
          · exact hn h1
          · exact Finset.disjoint_left.1 hB'D h1
              (FMap.dom_subset_of_supports hσT.2 (FMap.mem_dom_of_eq_some hl))
      cpHeld := fun ℓ R hO hA R' e hl => by
        have hA1 : ℓ ∉ x.priv := fun h => hA (Finset.mem_union_left _ h)
        rcases fwdp_own_held hkind hst hO with h | h | ⟨r, h⟩
        · exact hat.cpHeld ℓ R h hA1 R' e hl
        · exact absurd (Finset.mem_union_right _ h) hA
        · rcases hat.phase with ⟨hp, -⟩ | ⟨-, -, hI⟩
          · exact absurd hp hpool
          have h2 : σl.lk.val ℓ = some (R, .held) := hI.cpLk ℓ R r h hA1
          rw [h2] at hl
          exact (Prod.mk.inj (Option.some.inj hl)).1.symm
      knownL := Known.move hat.knownL hmove
      knownR := Known.move hat.knownR hrmv
      fitL := by
        show Fits sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown _)
        rw [hsh]
        exact ⟨zl, hFl⟩
      fitR := hF }

theorem proof_ftf_fwdAt_own {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s₁ : 𝔸}
    {B' N' : Finset 𝔸}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hfit : FitsAt sem σr q.2.1 z)
    (hrm : (Env.goOn M sem E F d).move q B N lb acc q')
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl)
    (hkind : OwnKind x.pool x.priv s₁ T₁ k₀)
    (hst : Step M sem (x.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) s₁ B' N' σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      x.pool.pool.val s₁ ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join x.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
      (σ₂'.setRest r').slots g₁')
    (hsup : ∀ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x.pool →
      Supports (↑s₀ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₀)
    (hx' : x' = ⟨σ₂'.setRest r', g₁', x.env, x.wait, x.priv ∪ B', x.bound, x.seen ∪ B', k'⟩)
    (hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x))
    (hacc : acc = true → F x.env.env) (hN' : N' ⊆ x.seen ∪ B')
    (hd : Disjoint B' (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    (hpool : q.1.pool ≠ FMap.empty) (hpool' : q'.1.pool ≠ FMap.empty)
    (hout' : σr'.out = FMap.empty) (hrestOut : q'.1.out = FMap.empty)
    (henv : q'.2.2 = q.2.2)
    (s' : Finset 𝔸) (hs'D : s' ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1)
    (hs'σ : Supports (↑s' : Set 𝔸) σr') (hs'q : Supports (↑s' : Set 𝔸) q')
    (hs'θ : ∀ a ∈ s', θ a ∈ Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ • σr') σl)
    (hproph : Proph pre x')
    (hrest : BackPool (bdPerm pre) σl x' (θ • q'.1))
    (htbl : BackTbl (bdPerm pre) ∅ σl x' ((θ • q'.1).withTbl (θ • σr').toTbl))
    (hrestTbl : q'.1.toTbl = Tbl.nil)
    (hdirty : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x'.pool.lk.val ℓ = some (R, .free p) →
      ℓ ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) ∨
      (∃ (ℓ' : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), ℓ' ∈ p.2.2.1.dom ∧ ℓ' ∉ x'.priv ∧
        x'.pool.lk.val ℓ' = some (R', .free p')) ∨
      ¬ Disjoint (tkn p) (tkn x'.park))
    (hthPriv : x'.pool.th.dom ⊆ x'.priv)
    (hprodR : BigJoin (q'.1.part ((SSA.SC.Pool.Env.liberal M sem E F).part q'.2.2)) q'.1.slots q'.2.1)
    (htk : Disjoint (tkn g₁') x.env.free) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') ∧
    FwdAt M sem E own G Rs F τz d θ pre gh x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q')
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') := by
  obtain ⟨hmove, hat'⟩ := proof_ftf_fwdAtW_own H hat.toFwdAtW hfit hrm hMv hF hB hFl hkind hst hna hj hjk
    hprod hsup hx' hsh hacc hN' hd hpool hpool' hout' hrestOut henv s' hs'D hs'σ hs'q hs'θ hround
    hproph hrest htbl hrestTbl hthPriv hprodR htk
  exact ⟨hmove, { hat' with dirty := hdirty }⟩

end

end SSA.Vf590ad4c.SC.Pool
