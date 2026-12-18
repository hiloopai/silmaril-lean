module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Reheap.Thms
import Silmaril.SSA.StageOccupied.Exclusion.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdEnvERest.Defs
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdEnvERestC.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdTok.Thms
import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4Inv.Defs

/-! Independent extension of Neel Krishnaswami's *ssa-v2*, §4.15. -/

public section
universe u
namespace SSA.Pool.StageOccupied.Proofs
open Nom SepAlg
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open SSA.V15c66f83.SC.Pool
open SSA.V30ccd958.SC.Pool (FLx FRx FUsed fhi_tblL fhi_rstL fhi_tblR)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.Vf590ad4c.SC.Pool (FwdAt FwdAtW FwdMoveTo)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

open SSA.V96c4f21a.SC.Pool (NoExp)
open SSA.Vf0941925.SC.Pool (fee_bsEnv_tight)

/-- Quiet lower moves with an occupied rest may change the product heap.
Adapted from Neel Krishnaswami’s proof of `fee_after_keep` at f590ad4c.
We use the fit after the real move to construct a new lazy product. -/
theorem quietEdge (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb (.quiet : MvLbl 𝔸 W Fml Y))
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N .quiet acc q')
    (hbs : BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N .quiet acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env))
    (hfree : q'.2.2.free = q.2.2.free) (hpriv : q'.2.2.priv = q.2.2.priv)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hne : q.1.pool ≠ FMap.empty) :
    ∃ (θ' : FinPerm 𝔸) (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
        (l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc l' ∧
      (∀ a ∈ D, θ' a = θ a) ∧
      l'.2.1 = l.2.1 ∧ x'.pool = x.pool ∧ x'.wait = x.wait ∧ x'.priv = x.priv ∧
      x'.park = x.park ∧ x'.env.free = x.env.free ∧ x'.prod.2 = x.prod.2 ∧
      (NoExp sem l.2.1 ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) x →
        NoExp sem l'.2.1 ((SSA.SC.Pool.Env.liberal M sem E F).part x'.env) x') ∧
      FwdAt M sem E own G Rs F τz d θ' pre gh x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l' := by
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (SSA.SC.Pool.Env.liberal M sem E F).Named G :=
    SSA.SC.Pool.Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq
  -- the real move, as a move of the system: the names of the real side after it are known
  have hsys : (sys M sem (Env.goOn M sem E F d)).move (D, σr, q) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') :=
    EMove.mk hfit (Or.inr ⟨.quiet, hl, hm⟩) hMv hF hB
  have hK' := Known.move hat.knownR hsys
  have hNB : N = B := fee_bsEnv_tight H.tight hbs
  subst hNB
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  dsimp only at hbs hfree hpriv hMv hF hne hfit hK'
  obtain ⟨Dl, σ, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  cases hl
  -- the pool of the round stays
  cases hMv with
  | quiet hgq =>
  have hro := hat.restOut
  dsimp only at hro
  have hg0 := hat.prodR
  dsimp only at hg0
  have hm0 := hm
  cases hm with
  | @take _ _ _ _ _ _ _ s _ _ _ _ hout _ _ _ =>
    rw [hro, FMap.val_empty] at hout
    exact absurd hout (by simp)
  | env hlibmv _ hok hprod =>
  -- the phase: after the result of the round is taken
  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hne
  -- the names of the real state
  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hso : Supports (↑s : Set 𝔸) o :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hsq π hπ)
  have hsρ : Supports (↑s : Set 𝔸) ρ :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hsq π hπ)
  have hGD : G ⊆ D := hat.gKnown
  have hGDl : G ⊆ Dl := hI.seenG.trans
    (LzSt.seen_subset (supports_noFree (supports_lzOf
      (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state)))
  obtain ⟨zl, hzl⟩ := hat.fitL
  -- the renaming after
  set V : Finset 𝔸 := Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ x.env.free ∪ (pre.map Prod.snd).toFinset with hV
  have hFi : ((↑V : Set 𝔸)ᶜ).Infinite := (Finset.finite_toSet V).infinite_compl
  let A := D
  obtain ⟨θ', hθ'A, hθ'B⟩ := Sys.exists_perm_into θ A N hFi
  have hNA : ∀ a ∈ N, a ∉ A := fun a ha hA' =>
    Finset.disjoint_left.1 hB ha (Finset.mem_union_left _ hA')
  have hNV : Disjoint (N.map θ'.toEmbedding) V := by
    rw [Finset.disjoint_left]
    intro b hb hbV
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
    exact hθ'B a ha (hNA a ha) hbV
  have hsA : ∀ a ∈ s, a ∈ A := fun _ ha => hsD ha
  have hGA : ∀ a ∈ G, a ∈ A := fun _ ha => hGD ha
  have hθ'G : ∀ a ∈ G, θ' a = a := fun a ha => (hθ'A a (hGA a ha)).trans (hat.fixG a ha)
  have hθ's : ∀ a ∈ (↑s : Set 𝔸), θ' a = θ a := fun a ha => hθ'A a (hsA a ha)
  have hθ'σ : θ' • σr = θ • σr := hsσ.smul_eq_of_eqOn hθ's
  have hθ'ρ : θ' • ρ = θ • ρ := hsρ.smul_eq_of_eqOn hθ's
  have hxo : θ' • o = x.env := (hso.smul_eq_of_eqOn hθ's).trans hat.env.symm
  set N' : Finset 𝔸 := N.map θ'.toEmbedding with hN'
  have hpart : ∀ q : (SSA.SC.Pool.Env.liberal M sem E F).Q,
      (SSA.SC.Pool.Env.liberal M sem E F).part (θ' • q) = θ' • (SSA.SC.Pool.Env.liberal M sem E F).part q :=
    libN.part θ' hθ'G
  -- the move of `E`, renamed
  have hbs' : BsEnv sem E (x.env.pool, x.env.prod, x.env.env) N' N' .quiet acc
      ((θ' • o').pool, (θ' • o').prod, (θ' • o').env) := by
    have h := hbs.smul hsem hNE hθ'G
    rw [MvLbl.smul_quiet] at h
    rw [← hxo]; exact h
  have hfr : (θ' • o').free = x.env.free := by
    rw [← hxo]
    show o'.free.map θ'.toEmbedding = o.free.map θ'.toEmbedding
    rw [hfree]
  have hpv : (θ' • o').priv = x.env.priv := by
    rw [← hxo]
    show o'.priv.map θ'.toEmbedding = o.priv.map θ'.toEmbedding
    rw [hpriv]
  have token : ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')).2 =
      ((SSA.SC.Pool.Env.liberal M sem E F).part x.env).2 := by
    rw [← hxo, hpart, hpart]
    exact congrArg (θ' • ·) hok
  have hok' : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (.quiet : MvLbl 𝔸 W Fml Y)
      ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')) := token
  have rProd := Cfg.prod_smul θ' hprod
  rw [← Cfg.slots_smul, ← hpart, hθ'ρ] at rProd
  have rFit := hF.smul hsem θ'
  rw [hθ'σ] at rFit
  have nil : (θ • ρ).toTbl = Tbl.nil := by
    have e : ρ.toTbl = Tbl.nil := hat.restTbl
    rw [Cfg.smul_toTbl, e, Tbl.smul_nil]
  obtain ⟨u, hprodL, fit'⟩ := replaceHeap H.back hat.round hat.proph hat.rest hat.tbl nil hI
    hat.fitL rProd rFit token
  -- the state of the rest layer after
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨x.pool, (u, x.prod.2), θ' • o', x.wait, x.priv, x.bound,
      x.seen ∪ N' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names, x.park⟩ with hx'
  have slots (i : Slot 𝔸) : tkn (σ.part (LzSt.shown x') i) = tkn (σ.part (LzSt.shown x) i) := by
    cases i <;> rfl
  have hd : Disjoint N' (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    hNV.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
  -- the lazy move
  have hmove : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σ, Sum.inl x) acc
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σ, Sum.inl x') := by
    refine EMove.mk (l := (.quiet : MvLbl 𝔸 W Fml Z)) hzl ?_ (Move.quiet rfl) fit' hd
    show (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      fun x => F x.env).move x N' N' .quiet acc x'
    refine ⟨Or.inr (Or.inr ⟨.quiet, LRel.quiet, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩),
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.subset_union_right.trans Finset.subset_union_left, fun a p h => by cases h⟩
    exact BsEnv.env (Or.inr ⟨hbs', hfr, hpv⟩) (fun l' h => by cases h) hok' hprodL
  -- the names of the real state after
  have hqs : Supports (↑(s ∪ G) : Set 𝔸) ((ρ, g, o) : (Env.goOn M sem E F d).Q) :=
    hsq.mono (Finset.coe_subset.2 Finset.subset_union_left)
  obtain ⟨hq'S, -⟩ := BsEnv.made libN Finset.subset_union_right hqs hm0
  have hstS : Supports (↑(s ∪ G ∪ N) : Set 𝔸) ((ρ, g', o') : (Env.goOn M sem E F d).Q) :=
    hq'S.mono (Finset.coe_subset.2 (by change s ∪ G ∪ N ∪ ∅ ⊆ s ∪ G ∪ N; rw [Finset.union_empty]))
  have hs'D : s ∪ G ∪ N ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (hsD ha))
    · exact Or.inl (Or.inl (hGD ha))
    · exact Or.inl (Or.inr ha)
  -- the invariants of the lazy side after
  have hDσ : Supports (↑Dl : Set 𝔸) σ := hat.knownL.pool
  have hDx : Supports (↑Dl : Set 𝔸) (LzSt.noFree x) :=
    supports_noFree (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      hat.knownL.state)
  have hσlo : σ.out = FMap.empty := (RoundPool.out_empty hat.round) hσo
  have hI' : BackInv (Q := E.Q) sem own G gh (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1) σ (LzSt.noFree x')
      ((SSA.SC.Pool.Env.liberal M sem E F).part x'.env) (E.part x'.env.env) :=
    SSA.V30ccd958.SC.Pool.backInv_env_E (F := F) (y := (LzSt.noFree x)) (x₁ := (LzSt.noFree x')) H.back (l := (.quiet : MvLbl 𝔸 W Fml Z))
      LRel.quiet hbs' ⟨rfl, hpv⟩ (fun l' h => by cases h) hok' hprodL
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hI hDσ hDx hzl (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (Move.quiet rfl) hd hσlo hσlo rfl rfl
  -- the stand-ins of the liberal environment after
  obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hat.libFree
  have hGs₁ : G ⊆ s₁ ∪ G := Finset.subset_union_right
  have hpr : Supports (↑(s₁ ∪ G) : Set 𝔸) x.env.prod :=
    Cfg.supports_prod (hs₁p.mono (Finset.coe_subset.2 Finset.subset_union_left))
      (supports_iff_supp.2 (hNE.supp_part hGs₁
        (hs₁e.mono (Finset.coe_subset.2 Finset.subset_union_left)))) hI.libProd
  obtain ⟨h1, -⟩ := hbs'.made hNE hGs₁ (supports_pair
    (hs₁p.mono (Finset.coe_subset.2 Finset.subset_union_left))
    (supports_pair hpr (hs₁e.mono (Finset.coe_subset.2 Finset.subset_union_left))))
  have hX : Disjoint (s₁ ∪ G ∪ N' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given) (θ' • o').free := by
    rw [hfr]
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨hs₁f, hat.gFree⟩, ?_⟩, Finset.disjoint_empty_left _⟩
    exact hNV.mono_right (show x.env.free ⊆ V from
      Finset.subset_union_right.trans Finset.subset_union_left)
  -- the relation after
  have hfx : x'.env.free = x.env.free := hfr
  have protect (src : NoExp sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) x) :
      NoExp sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part x'.env) x' := by
    obtain ⟨_, _, join⟩ := Cfg.take_env hI.prodOk
    exact noExp_heap src hat.fitL join.1 token rfl rfl
  refine ⟨θ', x', _, hmove, hθ'A, rfl, rfl, rfl, rfl, rfl, hfx, rfl, protect, ?_⟩
  exact
    { fixG := hθ'G
      names := ⟨s ∪ G ∪ N, hs'D, hsσ.mono (Finset.coe_subset.2
          (Finset.subset_union_left.trans Finset.subset_union_left)), hstS, by
        intro a ha
        simp only [Finset.mem_union] at ha ⊢
        rcases ha with (ha | ha) | ha
        · exact Or.inl (Or.inl (by rw [hθ'A a (hsA a ha)]; exact hsθ a ha))
        · exact Or.inl (Or.inl (by rw [hθ'G a ha]; exact hGDl ha))
        · exact Or.inl (Or.inr (Finset.mem_map_of_mem _ ha))⟩
      restOut := hro
      gKnown := hGD.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      st := rfl
      env := rfl
      round := by rw [hθ'σ]; exact hat.round
      proph := ⟨hat.proph.wait, fun b hb => by
          change b.2 ∉ x.seen ∪ N' ∪ ∅
          simp only [Finset.mem_union, not_or]
          refine ⟨⟨hat.proph.seen b hb, fun hN => Finset.disjoint_left.1 hNV hN ?_⟩,
            Finset.notMem_empty _⟩
          exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hb)),
        hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
      every := hat.every
      rest := by
        have h := hat.rest
        dsimp only at h ⊢
        rw [hθ'ρ]
        exact ⟨h.pool, h.tok, h.out, h.rest⟩
      tbl := by
        have h := hat.tbl
        dsimp only at h ⊢
        rw [hθ'ρ, hθ'σ]
        exact ⟨h.lk, h.th⟩
      restTbl := hat.restTbl
      dirty := by rw [hfx]; exact hat.dirty
      preFst := hat.preFst
      thPriv := hat.thPriv
      prodR := hprod
      phase := Or.inr ⟨hne, hσo, hI'⟩
      libFree := ⟨s₁ ∪ G ∪ N' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given,
        fun π hπ => congrArg Prod.fst (h1 π hπ),
        fun π hπ => congrArg (fun y => y.2.2) (h1 π hπ), hX⟩
      tkFree := by rw [hfx]; exact hat.tkFree
      gFree := by rw [hfx]; exact hat.gFree
      keyFree := by rw [hfx]; exact hat.keyFree
      slotPriv := fun i hi => by rw [slots]; exact hat.slotPriv i hi
      privLk := hat.privLk
      privTh := hat.privTh
      cpHeld := hat.cpHeld
      slotFree := fun i hi => by rw [hfx, slots]; exact hat.slotFree i hi
      privTk := by
        show Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o'))) x.priv
        unfold tkn; rw [token]; exact hat.privTk
      freeSeen := by
        rw [hfx]; exact hat.freeSeen.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      freeWait := by rw [hfx]; exact hat.freeWait
      pcFreeL := fun _ => by rw [hfx]; exact hat.pcFreeL hne
      knownL := Known.move hat.knownL hmove
      knownR := hK'
      fitL := fit'
      fitR := hF }

theorem afterQuiet (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb (.quiet : MvLbl 𝔸 W Fml Y))
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N .quiet acc q')
    (hbs : BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N .quiet acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env))
    (hfree : q'.2.2.free = q.2.2.free) (hpriv : q'.2.2.priv = q.2.2.priv)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hne : q.1.pool ≠ FMap.empty) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l := by
  obtain ⟨θ', y, v, edge, agree, _, _, _, _, _, _, _, _, dst⟩ :=
    quietEdge E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb z l acc hat hfit hl hm
      hbs hfree hpriv hMv hF hB hne
  exact ⟨θ', pre, gh, y, v, v, edge, .refl, fun a ha _ => agree a ha, dst⟩

/-- Krishnaswami's exact changed-product proposition at f590ad4c. -/
theorem feeAfterQuietOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    SSA.Vf590ad4c.SC.Pool.FeeAfterQuietOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σ σ' q q' B N z l b atPair fit obs _ lower fr pv _ mv after fresh _ _ _ _ occ
  exact afterQuiet E fz own G Rs F τz d Jr H θ pre gh x D σ σ' q q' B N .quiet z l b atPair fit
    .quiet obs lower fr pv mv after fresh occ

end SSA.Pool.StageOccupied.Proofs
