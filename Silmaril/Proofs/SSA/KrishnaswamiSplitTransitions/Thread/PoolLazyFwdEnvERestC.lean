module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdEnvERestC.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdEnvERestB.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepSkel.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackInvEnv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvERestC.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.Vf0941925.SC.Pool (fee_bsEnv_tight)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fee_after_keep (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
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
    (hkeep : q'.2.2.prod = q.2.2.prod)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hne : q.1.pool ≠ FMap.empty) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l := by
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
  simp only at hbs hfree hpriv hkeep hMv hF hne hfit hK'
  obtain ⟨Dl, σ, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  cases hl
  -- the pool of the round stays
  cases hMv with
  | quiet hgq =>
  have hro := hat.restOut
  simp only at hro
  have hg0 := hat.prodR
  simp only at hg0
  have hm0 := hm
  cases hm with
  | @take _ _ _ _ _ _ _ s _ _ _ _ hout _ _ _ =>
    rw [hro, FMap.val_empty] at hout
    exact absurd hout (by simp)
  | env hlibmv _ hok hprod =>
  -- the phase: after the result of the round is taken
  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hne
  -- the part of the liberal environment stays, and so does the real product
  have hpo : (SSA.SC.Pool.Env.liberal M sem E F).part o' = (SSA.SC.Pool.Env.liberal M sem E F).part o := by
    show stripTok o'.priv o'.prod = stripTok o.priv o.prod
    rw [hpriv, hkeep]
  have hgg : g' = g := BigJoin.func (by rw [← hpo]; exact hprod) hg0
  subst hgg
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
  set A : Finset 𝔸 := D.filter fun a => θ a ∈ Dl with hA
  obtain ⟨θ', hθ'A, hθ'B⟩ := Sys.exists_perm_into θ A N hFi
  have hNA : ∀ a ∈ N, a ∉ A := fun a ha hA' =>
    Finset.disjoint_left.1 hB ha (Finset.mem_union_left _ (Finset.mem_filter.1 hA').1)
  have hNV : Disjoint (N.map θ'.toEmbedding) V := by
    rw [Finset.disjoint_left]
    intro b hb hbV
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
    exact hθ'B a ha (hNA a ha) hbV
  have hsA : ∀ a ∈ s, a ∈ A := fun a ha => Finset.mem_filter.2 ⟨hsD ha, hsθ a ha⟩
  have hGA : ∀ a ∈ G, a ∈ A := fun a ha =>
    Finset.mem_filter.2 ⟨hGD ha, by rw [hat.fixG a ha]; exact hGDl ha⟩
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
  have hpo' : (SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o') = (SSA.SC.Pool.Env.liberal M sem E F).part x.env := by
    rw [← hxo, hpart, hpart, hpo]
  have hok' : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (.quiet : MvLbl 𝔸 W Fml Y)
      ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')) := by
    show ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')).2 = ((SSA.SC.Pool.Env.liberal M sem E F).part x.env).2
    rw [hpo']
  have hprodL : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o'))) x.pool.slots x.prod := by
    rw [hpo']; exact hI.prodOk
  -- the state of the rest layer after
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨x.pool, x.prod, θ' • o', x.wait, x.priv, x.bound,
      x.seen ∪ N' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names, x.park⟩ with hx'
  have hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) := rfl
  have hd : Disjoint N' (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    hNV.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
  -- the lazy move
  have hmove : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σ, Sum.inl x) acc
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σ, Sum.inl x') := by
    refine EMove.mk (l := (.quiet : MvLbl 𝔸 W Fml Z)) hzl ?_ (Move.quiet rfl) hat.fitL hd
    show (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      fun x => F x.env).move x N' N' .quiet acc x'
    refine ⟨Or.inr (Or.inr ⟨.quiet, LRel.quiet, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩),
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.subset_union_right.trans Finset.subset_union_left, fun a p h => by cases h⟩
    exact BsEnv.env (Or.inr ⟨hbs', hfr, hpv⟩) (fun l' h => by cases h) hok' hprodL
  -- the names of the real state after
  have hqs : Supports (↑(s ∪ G) : Set 𝔸) ((ρ, g', o) : (Env.goOn M sem E F d).Q) :=
    hsq.mono (Finset.coe_subset.2 Finset.subset_union_left)
  obtain ⟨hq'S, -⟩ := BsEnv.made libN Finset.subset_union_right hqs hm0
  have hstS : Supports (↑(s ∪ G ∪ N) : Set 𝔸) ((ρ, g', o') : (Env.goOn M sem E F d).Q) :=
    hq'S.mono (Finset.coe_subset.2 (by unfold MvLbl.given; simp))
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
  refine ⟨θ', pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl,
    fun a ha hθa => hθ'A a (Finset.mem_filter.2 ⟨ha, hθa⟩), ?_⟩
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
          show b.2 ∉ x.seen ∪ N' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names
          simp only [Finset.mem_union, not_or]
          refine ⟨⟨hat.proph.seen b hb, fun hN => Finset.disjoint_left.1 hNV hN ?_⟩,
            by simp [MvLbl.names]⟩
          exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hb)),
        hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
      every := hat.every
      rest := by
        have h := hat.rest
        simp only at h ⊢
        rw [hθ'ρ]
        exact ⟨h.pool, h.tok, h.out, h.rest⟩
      tbl := by
        have h := hat.tbl
        simp only at h ⊢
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
      slotPriv := hat.slotPriv
      privLk := hat.privLk
      privTh := hat.privTh
      cpHeld := hat.cpHeld
      slotFree := by rw [hfx]; exact hat.slotFree
      privTk := by
        show Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o'))) x.priv
        rw [hpo']; exact hat.privTk
      freeSeen := by
        rw [hfx]; exact hat.freeSeen.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      freeWait := by rw [hfx]; exact hat.freeWait
      pcFreeL := fun _ => by rw [hfx]; exact hat.pcFreeL hne
      knownL := Known.move hat.knownL hmove
      knownR := hK'
      fitL := hat.fitL
      fitR := hF }

end

end SSA.Vf590ad4c.SC.Pool
