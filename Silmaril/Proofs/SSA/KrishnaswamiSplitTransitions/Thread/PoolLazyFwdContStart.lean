module

public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdContStart.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdContStart.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V4e6bef02.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V086d6bf5.SC.Pool (fwdk_keys_of)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdContStart (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸) (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (F : E.Q → Prop) (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y)
    (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdContStartOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N s zz rp ot z l acc hat hph hfit hrs hacc hMv hF hB htk hJ
    ho hkeep hout'
  obtain ⟨hρ0, g, sn, hx, hgL, hP⟩ := hph
  obtain ⟨Dl, σ, ql⟩ := l
  obtain ⟨ρ, g₁, or⟩ := q
  have hrs' := hrs
  -- the real move is the `resume`
  cases hrs with
  | thr hl _ => exact (LRel.not_cont hl).elim
  | resume hsp hso hbig =>
  rename_i g₁'
  change Move sem σr g₁ _ σr' g₁' at hMv
  generalize hlb : (MvLbl.cont s zz rp ot : MvLbl 𝔸 W Fml Zr) = lb at hMv
  cases hMv with
  | quiet => cases hlb
  | node => cases hlb
  | cont hos hp hj =>
  rename_i p'
  cases hlb
  obtain ⟨xp, xg, o, xw, xpv, xbd, xsn, xpk⟩ := x
  simp only [LzSt.start, SSA.V2a3fbcd1.SC.Pool.LzSt.mk.injEq, true_and] at hx
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hx
  have hst := hat.st
  simp only at hst
  subst hst
  have hpre : pre = [] := by
    cases pre with
    | nil => rfl
    | cons b _ => exact absurd (hat.proph.wait b (by simp)) (by simp)
  subst hpre
  have hb1 : bdPerm ([] : List (𝔸 × 𝔸)) = 1 := rfl
  -- the real rest is empty
  have hρ : ρ = ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ := by
    have hR := hat.rest
    rw [hb1] at hR
    have htok : θ • ρ.tok = FMap.empty := by
      have := hR.tok; rw [one_smul] at this; exact this
    obtain ⟨r₀, ph, h1, h2, h3⟩ := hR.rest
    have hr₀ : r₀ = emp := join_cancel h1 (join_emp emp)
    have hph : ph = emp := by
      simp [Tbl.nil, FMap.empty] at h2
      exact BigJoin.empty_iff.1 h2
    rw [hr₀, hph] at h3
    have h3' : Join emp emp (θ • ρ.rest) := by
      rw [NomSepAlg.smul_emp] at h3
      exact h3
    have hrest : θ • ρ.rest = emp := join_func h3' (join_emp emp)
    obtain ⟨T, pl, tk, ou, re⟩ := ρ
    have hT : T = Tbl.nil := hat.restTbl
    have hpl : pl = FMap.empty := hρ0
    have hou : ou = FMap.empty := hat.restOut
    have htk : tk = FMap.empty := by
      have := congrArg (θ⁻¹ • ·) htok
      simpa using this
    have hre : re = emp := by
      have := congrArg (θ⁻¹ • ·) hrest
      simpa [NomSepAlg.smul_emp] using this
    rw [hT, hpl, hou, htk, hre]
  subst hρ
  -- the real part is the part of the liberal environment
  have hg₁ : g₁ = (SSA.SC.Pool.Env.liberal M sem E F).part or := join_cancel hj (resume_start_prod hbig hp)
  have hθg : θ • g₁ = xg := by
    rw [hgL, hg₁, show o = θ • or from hat.env]
    show θ • stripTok or.priv or.prod = stripTok (or.priv.map θ.toEmbedding) (θ • or.prod)
    rw [SSA.SC.Pool.stripTok_smul]
  set x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩, xg, o, ∅, ∅, [], xsn, emp⟩ with hxdef
  have hshx : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) = xg := SSA.Ve2a996fe.SC.Pool.LzSt.shown_of_empty rfl rfl
  -- the lazy pool
  have hR := hat.round
  have hosL : σ.out.val (θ s) = some (τz (θ • zz), θ • rp) := by
    have h1 := FMap.smul_val_of_some θ hos
    rw [hR.out (θ s), Cfg.smul_out, h1]
    rfl
  have htokL : σ.tok.val (θ s) = θ • σr.tok.val s := by
    rw [hR.tok, Cfg.smul_tok_val]
  set lz : MvLbl 𝔸 W Fml Z := MvLbl.cont (θ s) (τz (θ • zz)) (θ • rp) (σ.tok.val (θ s)) with hlz
  have given : lz.given = {θ s} ∪ (supp (τz (θ • zz)) ∪
      (supp (θ • rp) ∪ supp (σ.tok.val (θ s)))) := rfl
  have hfree : Disjoint lz.given o.free := by
    refine htk lz (by rw [MvLbl.smul_cont]; trivial) ?_
    rw [MvLbl.smul_cont, hlz, htokL]
    exact LRel.cont _ _ _ rfl
  obtain ⟨zl, hzl⟩ := hat.fitL
  have hzl0 : FitsAt sem σ xg zl := by rw [← hshx]; exact hzl
  -- the stand-ins
  set T : Finset 𝔸 := G ∪ supp (𝔸 := 𝔸) (θ • zz) with hT
  have hdz : Supports (↑T : Set 𝔸) (θ • d zz) := by
    intro π' hπ'
    have hG' : ∀ a ∈ G, π' a = a := fun a ha => hπ' a (by simp [hT, ha])
    rw [← H.dEq θ hat.fixG, ← H.dEq π' hG',
      (supp_supports (𝔸 := 𝔸) (θ • zz)) π' fun a ha => hπ' a (by simp [hT, Finset.mem_coe.1 ha])]
  set A := T \ (xsn ∪ G ∪ lz.given) with hA
  obtain ⟨L, hLs, hLsn, hLd, hLfn, hLb, hLinv⟩ := exists_fresh_pairs A
    (Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ T ∪ G ∪ xsn ∪ lz.given)
  set Bs := (L.map Prod.fst).toFinset with hBs
  set π := bdPerm L with hπ
  have hmemB : ∀ a, a ∈ Bs → a ∉ Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ T ∪ G ∪ xsn ∪
      lz.given ∪ A := fun a ha h => Finset.disjoint_left.1 hLd ha h
  have hπfix : ∀ a, a ∉ Bs → a ∉ A → π a = a := fun a h1 h2 => bdPerm_apply_of
    (fun b hb e => h1 (by rw [← e]; exact List.mem_toFinset.2 (List.mem_map_of_mem hb)))
    (fun b hb e => h2 (by rw [← hLs, ← e]; exact List.mem_toFinset.2 (List.mem_map_of_mem hb)))
  have hπA : ∀ a ∈ A, π a ∈ Bs := by
    intro a ha
    rw [← hLs] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    rw [hLb b hb]
    exact List.mem_toFinset.2 (List.mem_map_of_mem hb)
  have hππ : ∀ {T : Type u} [MulAction (FinPerm 𝔸) T] (y : T), π • π • y = y := by
    intro T _ y
    rw [← mul_smul, hLinv, one_smul]
  have hπout : ∀ a, a ∈ Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ T ∪ G ∪ xsn ∪ lz.given →
      a ∉ A → π a = a := fun a h1 h2 => hπfix a (fun h => hmemB a h (Finset.mem_union_left _ h1)) h2
  have hπG : ∀ a ∈ G, π a = a := fun a ha => hπout a (by simp [ha])
    (fun h => (Finset.mem_sdiff.1 h).2 (by simp [ha]))
  have hπgv : ∀ a ∈ lz.given, π a = a := fun a ha => hπout a (by simp [ha])
    (fun h => (Finset.mem_sdiff.1 h).2 (by simp [ha]))
  set u := π • θ • d zz with hu
  have hRs : Rs (τz (θ • zz)) (θ • rp) u := by
    have hJ' := H.jEq θ hat.fixG zz rp (hJ s zz rp hos)
    have h1 := H.res (θ • zz) (θ • rp) π hJ' (fun a ha => by
      simp only [Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact hπG a ha
      · exact hπgv a (by simp [given, ha])
      · exact hπgv a (by simp [given, ha]))
    rwa [H.dEq θ hat.fixG] at h1
  have hsuppU : ∀ s₁ : Finset 𝔸, xsn ⊆ s₁ → G ⊆ s₁ →
      Supports (↑(s₁ ∪ Bs ∪ lz.given) : Set 𝔸) u := by
    intro s₁ h1 h2
    refine (supports_map_smul π hdz).mono ?_
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    refine Finset.mem_coe.2 ?_
    by_cases haA : a ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hπA a haA))
    · have e := hπout a (by simp [ha]) haA
      show π a ∈ _
      rw [e]
      have : a ∈ xsn ∪ G ∪ lz.given := by
        by_contra hn
        exact haA (Finset.mem_sdiff.2 ⟨ha, hn⟩)
      simp only [Finset.mem_union] at this ⊢
      rcases this with (h | h) | h
      · exact Or.inl (Or.inl (h1 h))
      · exact Or.inl (Or.inl (h2 h))
      · exact Or.inr h
  -- the state of the rest layer after the move
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).setThr (θ s) u
      (θ • rp)).putTok (θ s) (σ.tok.val (θ s)), θ • g₁', o, ∅ ∪ Bs, ∅, [], xsn ∪ Bs ∪ lz.names,
      emp⟩ with hx'def
  have hshx' : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = θ • g₁' := SSA.Ve2a996fe.SC.Pool.LzSt.shown_of_empty rfl rfl
  have hLθ : θ • (SSA.SC.Pool.Env.liberal M sem E F).part or = (SSA.SC.Pool.Env.liberal M sem E F).part o := by
    rw [← hg₁, hθg, hgL]
  have hprodx' : BigJoin (x'.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part o)) x'.pool.slots (θ • g₁') := by
    have h := Cfg.prod_smul θ hbig
    rw [← Cfg.slots_smul, Cfg.smul_putTok, Cfg.smul_setThr, Cfg.smul_mk, Tbl.smul_nil,
      FMap.smul_empty, FMap.smul_empty, FMap.smul_empty, NomSepAlg.smul_emp, ← htokL, hLθ] at h
    show BigJoin ((((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).setThr
      (θ s) u (θ • rp)).putTok (θ s) (σ.tok.val (θ s))).part _) _ _
    rw [part_setThr_putTok _ _ u (θ • d zz), slots_setThr_putTok _ _ u (θ • d zz)]
    exact h
  have hthr : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G Rs x Bs Bs lz x' :=
    LzThr.resume (by simp [FMap.empty]) (by simp [FMap.empty]) hRs
      (fun s₁ hG h1 => hsuppU s₁ (LzSt.seen_subset h1) hG) hprodx'
  have hthrNF : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G Rs (LzSt.start S Y xg (LibSt.noFree o) xsn) Bs Bs lz
      (LzSt.noFree x') :=
    LzThr.resume (by simp [FMap.empty]) (by simp [FMap.empty]) hRs
      (fun s₁ hG h1 => hsuppU s₁ (LzSt.seen_subset h1) hG) hprodx'
  -- the move of the lazy pool
  have hpL : Join (θ • rp) (σ.tokPart (θ s)) (θ • p') := by
    have h := NomSepAlg.join_smul θ hp
    have e : θ • σr.tokPart s = σ.tokPart (θ s) := by
      simp only [Cfg.tokPart]
      rw [smul_optTok, ← htokL]
    rwa [e] at h
  have hjL : Join xg (θ • p') (θ • g₁') := by
    have h := NomSepAlg.join_smul θ hj
    rwa [hθg] at h
  have hMvL : Move sem σ xg lz ((σ.dropOut (θ s)).dropTok (θ s)) (θ • g₁') := Move.cont hosL hpL hjL
  have hfitL' : FitsAt sem ((σ.dropOut (θ s)).dropTok (θ s)) (θ • g₁') zl :=
    ⟨Cfg.bigJoin_cont hzl0.prod hosL hpL hjL, hzl0.agree, hzl0.good,
      hzl0.out.mono_right (Finset.erase_subset _ _)⟩
  have hBd : Disjoint Bs (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    Finset.disjoint_left.2 fun a ha h => hmemB a ha (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))))
  have hBgv : Disjoint Bs lz.given :=
    Finset.disjoint_left.2 fun a ha h => hmemB a ha (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hEm : (Env.lazyOf M sem E G Rs F).move (Sum.inl x) Bs Bs lz acc (Sum.inl x') := by
    refine ⟨Or.inl ⟨hthr, fun h => ?_, hfree⟩, by simp [x], ?_, ?_, ?_⟩
    · have h1 := H.fEq θ hat.fixG _ (hacc h)
      show F o.env
      rw [show o = θ • or from hat.env]
      exact h1
    · simp only [x', Finset.empty_union]
      exact hBgv.symm
    · intro a ha
      simp [x', ha]
    · intro a p' h
      exact absurd h (by simp [hlz])
  have hlm : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σ, Sum.inl x) acc
      (Dl ∪ Bs ∪ supp (𝔸 := 𝔸) zl.1, (σ.dropOut (θ s)).dropTok (θ s), Sum.inl x') := by
    refine EMove.mk (z := zl) hzl hEm ?_ ⟨zl, ?_⟩ hBd
    · show Move sem σ (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) lz _ (SSA.Ve2a996fe.SC.Pool.LzSt.shown x')
      rw [hshx, hshx']
      exact hMvL
    · show FitsAt sem _ (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') zl
      rw [hshx']
      exact hfitL'
  have hrm : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g₁, or) acc
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, (σr.dropOut s).dropTok s,
        ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).setThr s (d zz) rp).putTok s (σr.tok.val s), g₁', or) :=
    EMove.mk hfit (Or.inl ⟨hrs', hacc⟩) (Move.cont hos hp hj) hF hB
  -- the facts on the names
  have hgv : ∀ {T : Type u} [Nominal 𝔸 T] (y : T), supp (𝔸 := 𝔸) y ⊆ lz.given → π • y = y :=
    fun y hy => supp_supports y π fun a ha => hπgv a (hy (Finset.mem_coe.1 ha))
  have hsgv : θ s ∈ lz.given := by simp [given]
  have hc0 : ∀ ψ : FinPerm 𝔸, ψ • (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y) = (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y) := fun ψ => by
    rw [Cfg.smul_mk, Tbl.smul_nil, FMap.smul_empty, FMap.smul_empty, FMap.smul_empty,
      NomSepAlg.smul_emp]
  have hpx : π • x'.pool = θ • (((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).setThr s (d zz) rp).putTok s (σr.tok.val s)) := by
    show π • (((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).setThr (θ s) u (θ • rp)).putTok (θ s) (σ.tok.val (θ s))) = _
    rw [Cfg.smul_putTok, Cfg.smul_setThr, Cfg.smul_putTok, Cfg.smul_setThr, hc0, hc0,
      hπgv _ hsgv, hu, hππ, hgv (θ • rp) (fun a ha => by simp [given, ha]),
      hgv (σ.tok.val (θ s)) (fun a ha => by simp [given, ha]), htokL]
  -- the tables
  have he1 : ((emp : Part 𝔸 W Fml).2.2.1.dom) = ∅ := rfl
  have he2 : ((emp : Part 𝔸 W Fml).2.1.dom) = ∅ := rfl
  have hlk0 : (θ • σr).lk = σ.lk := FMap.ext_val (funext fun ℓ => by
    have h := hat.tbl.lk ℓ
    simp only [hb1, one_smul, Cfg.withTbl, hxdef, Tbl.nil, FMap.empty, he1,
      Finset.notMem_empty, or_false, ite_false] at h
    exact h)
  have hth0 : (θ • σr).th = σ.th := FMap.ext_val (funext fun a => by
    have h := hat.tbl.th a
    simp only [hb1, one_smul, Cfg.withTbl, hxdef, Tbl.nil, FMap.empty, he2,
      Finset.notMem_empty, or_false, ite_false] at h
    exact h)
  have hdrop : θ • ((σr.dropOut s).dropTok s) = ((θ • σr).dropOut (θ s)).dropTok (θ s) := by
    rw [Cfg.smul_dropTok, Cfg.smul_dropOut]
  have hR' : RoundPool τz (θ • ((σr.dropOut s).dropTok s)) ((σ.dropOut (θ s)).dropTok (θ s)) := by
    rw [hdrop]; exact RoundPool.drop hR (θ s)
  have hlk' : (θ • ((σr.dropOut s).dropTok s)).lk = ((σ.dropOut (θ s)).dropTok (θ s)).lk := by
    rw [hdrop]; exact hlk0
  have hth' : (θ • ((σr.dropOut s).dropTok s)).th = ((σ.dropOut (θ s)).dropTok (θ s)).th := by
    rw [hdrop]; exact hth0
  have hxlk : (π • x'.pool).lk = FMap.empty := by
    rw [hpx, Cfg.smul_putTok, Cfg.smul_setThr, hc0]; rfl
  have hxth : (π • x'.pool).th = FMap.empty := by
    rw [hpx, Cfg.smul_putTok, Cfg.smul_setThr, hc0]; rfl
  -- the supports
  obtain ⟨s0, hs0D, hs0σ, hs0q, hs0θ⟩ := hat.names
  have hs0ρ : Supports (↑s0 : Set 𝔸) σr := hs0σ
  have hs0g : Supports (↑s0 : Set 𝔸) g₁ := fun ψ hψ => congrArg (fun q => q.2.1) (hs0q ψ hψ)
  have hs0o : Supports (↑s0 : Set 𝔸) or := fun ψ hψ => congrArg (fun q => q.2.2) (hs0q ψ hψ)
  have hs0out : Supports (↑s0 : Set 𝔸) σr.out := fun ψ hψ => by
    rw [← Cfg.smul_out, hs0ρ ψ hψ]
  have hs0tok : Supports (↑s0 : Set 𝔸) σr.tok := fun ψ hψ => by
    rw [← Cfg.smul_tok, hs0ρ ψ hψ]
  have hss0 : s ∈ s0 := FMap.dom_subset_of_supports hs0out (FMap.mem_dom_of_eq_some hos)
  have hzr := FMap.supports_val hs0out hos
  set s' := s0 ∪ G with hs'
  have hmono : (↑s0 : Set 𝔸) ⊆ ↑s' := by rw [hs']; exact Finset.coe_subset.2 Finset.subset_union_left
  have hss' : s ∈ s' := Finset.mem_union_left _ hss0
  have hzz0 : Supports (↑s0 : Set 𝔸) zz := fun ψ hψ => congrArg Prod.fst (hzr ψ hψ)
  have hrp0 : Supports (↑s0 : Set 𝔸) rp := fun ψ hψ => congrArg Prod.snd (hzr ψ hψ)
  have hzz : Supports (↑s' : Set 𝔸) zz := hzz0.mono hmono
  have hrp : Supports (↑s' : Set 𝔸) rp := hrp0.mono hmono
  have hdzz : Supports (↑s' : Set 𝔸) (d zz) := fun ψ hψ => by
    rw [← H.dEq ψ (fun a ha => hψ a (by simp [hs', ha])), hzz ψ hψ]
  have hot : Supports (↑s' : Set 𝔸) (σr.tok.val s) := (supports_opt_of_val hs0tok).mono hmono
  have htp : Supports (↑s' : Set 𝔸) (σr.tokPart s) := fun ψ hψ => by
    show ψ • optTok W s (σr.tok.val s) = optTok W s (σr.tok.val s)
    rw [smul_optTok, hψ s hss', hot ψ hψ]
  have hp's : Supports (↑s' : Set 𝔸) p' := supports_of_join hp hrp htp
  have hg's : Supports (↑s' : Set 𝔸) g₁' := supports_of_join hj (hs0g.mono hmono) hp's
  have hρ's : Supports (↑s' : Set 𝔸) (((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).setThr s (d zz) rp).putTok s (σr.tok.val s)) :=
    Cfg.supports_putTok (Cfg.supports_setThr (fun ψ _ => hc0 ψ) hss' hdzz hrp) hss' hot
  -- the phase after
  have hpne : (((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).setThr s (d zz) rp).putTok s (σr.tok.val s)).pool ≠ FMap.empty := by
    intro h
    have h1 := congrArg (fun m => m.val s) h
    simp [Cfg.putTok, Cfg.setThr, FMap.empty] at h1
  have hKL' := Known.move hat.knownL hlm
  have hKNF : Known (Env.lazyOf M sem E G Rs F) (Dl ∪ Bs ∪ supp (𝔸 := 𝔸) zl.1)
      ((σ.dropOut (θ s)).dropTok (θ s)) (Sum.inl (LzSt.noFree x')) :=
    ⟨hKL'.env, hKL'.pool, fun ψ hψ =>
      congrArg Sum.inl (LzSt.supports_noFree (supports_lzOf hKL'.state) ψ hψ)⟩
  have hshNF : (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.noFree x')) = θ • g₁' := SSA.Ve2a996fe.SC.Pool.LzSt.shown_of_empty rfl rfl
  have hS := PreStart.backStart H.back hP hzl0 hthrNF (by rw [hshNF]; exact hMvL)
    ⟨zl, by rw [hshNF]; exact hfitL'⟩ hBd hKNF
  have hBI := BackStart.inv H.back hS
  -- the tokens of the product after the move
  have htkx' : Disjoint (tkn (θ • g₁')) o.free := by
    have hJ1 := NomSepAlg.join_smul θ hj
    rw [tkn_join hJ1, Finset.disjoint_union_left]
    refine ⟨by rw [hθg]; exact hat.tkFree, ?_⟩
    have hsg : ∀ {T : Type u} [Nominal 𝔸 T] (y : T), supp (𝔸 := 𝔸) y ⊆ lz.given →
        Supports (↑lz.given : Set 𝔸) y :=
      fun y hy => (supp_supports y).mono (Finset.coe_subset.2 hy)
    have hA : Supports (↑lz.given : Set 𝔸) (θ • rp) :=
      hsg _ fun a ha => by simp [given, ha]
    have hT : Supports (↑lz.given : Set 𝔸) (σ.tok.val (θ s)) :=
      hsg _ fun a ha => by simp [given, ha]
    have hB' : Supports (↑lz.given : Set 𝔸) (σ.tokPart (θ s)) := fun ψ hψ => by
      show ψ • optTok W (θ s) (σ.tok.val (θ s)) = optTok W (θ s) (σ.tok.val (θ s))
      rw [smul_optTok, hψ _ hsgv, hT ψ hψ]
    have hsupp : supp (𝔸 := 𝔸) (θ • p') ⊆ lz.given := supp_subset (supports_of_join hpL hA hB')
    exact Finset.disjoint_of_subset_left ((tkn_subset_supp _).trans hsupp) hfree
  refine ⟨θ, L, ⟨∅⟩, x', _, _, hlm, Relation.ReflTransGen.refl, fun _ _ _ => rfl, ?_⟩
  refine
    { fixG := hat.fixG
      names := ⟨s', ?_, ?_, ?_, ?_⟩
      restOut := ho
      gKnown := hat.gKnown.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      st := rfl
      env := hat.env
      round := hR'
      proph := ?_
      every := ?_
      rest := ?_
      tbl := ?_
      restTbl := rfl
      dirty := ?_
      preFst := hLfn
      thPriv := by simp [x', Cfg.putTok, Cfg.setThr, Tbl.nil, FMap.empty]
      prodR := hbig
      phase := Or.inr ⟨hpne, hout' hpne, hBI⟩
      libFree := hat.libFree
      tkFree := htkx'
      gFree := hat.gFree
      keyFree := ?_
      slotFree := ?_
      privTk := Finset.disjoint_empty_right _
      freeSeen := by
        have h := hat.freeSeen
        exact h.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      freeWait := by
        show Disjoint o.free (∅ ∪ Bs)
        rw [Finset.empty_union]
        exact ((Finset.disjoint_union_right.1 hBd).1.mono_right hat.free_known).symm
      pcFreeL := fun _ => Finset.disjoint_empty_left _
      slotPriv := fun _ _ => Finset.disjoint_empty_right _
      privLk := fun _ _ _ _ _ _ => Finset.disjoint_empty_right _
      privTh := fun _ _ _ _ => Or.inl fun _ _ => Finset.disjoint_empty_right _
      cpHeld := fun ℓ R h => by simp [x', Cfg.putTok, Cfg.setThr, Tbl.nil, FMap.empty] at h
      knownL := hKL'
      knownR := Known.move hat.knownR hrm
      fitL := ⟨zl, by rw [hshx']; exact hfitL'⟩
      fitR := hF }
  -- names
  · exact Finset.union_subset (hs0D.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (hat.gKnown.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  · exact Cfg.supports_dropTok (Cfg.supports_dropOut (hs0ρ.mono hmono) hss') hss'
  · exact supports_pair hρ's (supports_pair hg's ((hs0o.mono hmono)))
  · intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hs0θ a ha))
    · rw [hat.fixG a ha]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (hP.seen.1 (hP.seen.2.1 ha)))
  -- proph
  · have hLA : ∀ b ∈ L, b.2 ∈ A := fun b hb => by
      rw [← hLs]; exact List.mem_toFinset.2 (List.mem_map_of_mem hb)
    refine ⟨fun b hb => ?_, fun b hb => ?_, hLsn, fun b _ c hc => by simp [x'] at hc,
      fun c hc => by simp [x'] at hc⟩
    · show b.1 ∈ ∅ ∪ Bs
      exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hb))
    · show b.2 ∉ xsn ∪ Bs ∪ lz.given
      have h1 := hLA b hb
      have h2 := (Finset.mem_sdiff.1 h1).2
      have h3 : b.2 ∉ Bs := fun h => Finset.disjoint_left.1 hLd h (Finset.mem_union_right _ h1)
      simp only [Finset.mem_union, not_or] at h2 ⊢
      exact ⟨⟨h2.1.1, h3⟩, h2.2⟩
  -- every
  · intro w hw
    have hw' : w ∈ Bs := by simpa [x'] using hw
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw')
    exact ⟨b.2, hb⟩
  -- rest
  · refine ⟨by rw [hpx], by rw [hpx], by rw [hpx], ⟨emp, emp, join_emp _, BigJoin.empty, ?_⟩⟩
    rw [NomSepAlg.smul_emp, Cfg.smul_putTok, Cfg.smul_setThr, hc0]
    exact join_emp _
  -- tbl
  · refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · rw [hxlk]
      show (θ • ((σr.dropOut s).dropTok s)).lk.val ℓ = _
      have hpk : x'.park.2.2.1.dom = ∅ := rfl
      simp only [FMap.empty, hpk, Finset.notMem_empty, false_or, ite_false, hlk']
    · rw [hxth]
      show (θ • ((σr.dropOut s).dropTok s)).th.val a = _
      have hpk : x'.park.2.1.dom = ∅ := rfl
      simp only [FMap.empty, hpk, Finset.notMem_empty, false_or, ite_false, hth']
  -- keyFree: the thread of the rest is the result of the pool before
  · refine Disjoint.mono_left ?_ (fwdk_keys_of hat.keyFree)
    have hsk : θ s ∈ σ.out.dom := FMap.mem_dom_of_eq_some hosL
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (((((ha | ha) | ha) | ha) | ha) | ha) | ha
    · exact Or.inl (Or.inl (Or.inl ha))
    · have h1 : a ∈ (σ.out.erase (θ s)).dom := ha
      rw [FMap.dom_erase] at h1
      exact Or.inl (Or.inl (Or.inr (Finset.mem_of_mem_erase h1)))
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ha
    · have h1 : a = θ s := by simpa [x', Cfg.putTok, Cfg.setThr, FMap.empty] using ha
      subst h1
      exact Or.inl (Or.inl (Or.inr hsk))
    · simp [x', Cfg.putTok, Cfg.setThr, FMap.empty] at ha
    · simp [x'] at ha
  -- slotFree: the slots that stay, and the part shown
  · intro i hi
    show Disjoint (tkn (((σ.dropOut (θ s)).dropTok (θ s)).part (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') i)) o.free
    rw [hshx']
    rw [Cfg.slots_dropTok, Cfg.slots_dropOut] at hi
    obtain ⟨hi1, hi⟩ := Finset.mem_erase.1 hi
    obtain ⟨hi2, hi⟩ := Finset.mem_erase.1 hi
    by_cases hie : i = .env
    · subst hie; exact htkx'
    · rw [Cfg.part_dropTok, Function.update_of_ne hi1, Cfg.part_dropOut, Function.update_of_ne hi2,
        Cfg.part_env (g := xg), Function.update_of_ne hie]
      have := hat.slotFree i hi
      rw [hshx] at this
      exact this
  -- dirty
  · intro ℓ R p h; simp [x', Cfg.putTok, Cfg.setThr, Tbl.nil, FMap.empty] at h

end

end SSA.Vf590ad4c.SC.Pool
