module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackShared.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (tk tk_join tk_hdl tk_cell tk_runTok tk_emp tk_eq_of_snd tk_subset_left tk_subset_right tk_subset_supp tk_subset_supp_part)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_old_tok_none {Q₀ : Type u} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q₀)} {g z gE : Part 𝔸 W Fml} {t : 𝔸} {Q : Fml}
    (hfit : FitsAt sem σ g z) (hg : g.2 = (LzSt.shown x).2)
    (hprod : BigJoin (x.pool.part (stripTok x.env.priv x.env.prod)) x.pool.slots x.prod)
    (hlib : BigJoin (x.env.pool.part gE) x.env.pool.slots x.env.prod)
    (htok : σ.tok.val t = some Q) (h1 : t ∉ x.env.priv) (h2 : t ∉ x.priv) :
    x.env.pool.tok.val t = none := by
  cases hQ : x.env.pool.tok.val t with
  | none => rfl
  | some Q' =>
    exfalso
    have a1 := Cfg.tok_whole hlib hQ
    have a2 : (stripTok x.env.priv x.env.prod).2.2.2.val t = some ⟨Q'⟩ := by
      rw [stripTok_run_of h1]; exact a1
    have a3 := Cfg.env_whole hprod a2
    have a4 : g.2.2.2.val t = some ⟨Q'⟩ := by
      have e : g.2.2.2 = (LzSt.shown x).2.2.2 := congrArg (fun u => u.2.2) hg
      rw [e]
      show (stripTok x.priv x.prod).2.2.2.val t = _
      rw [stripTok_run_of h2]; exact a3
    obtain ⟨R, hR, hgR⟩ := Cfg.take_env hfit.prod
    obtain ⟨R', -, hR'⟩ := hR.take
      (Finset.mem_erase.2 ⟨by simp, Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htok)⟩)
    rw [Cfg.part_tok_of htok] at hR'
    have a5 : R.2.2.2.val t = some ⟨Q⟩ := runTok_sub ⟨R', join_comm hR'⟩
    exact Finset.disjoint_left.1 (FMap.join_excl_disjoint (part_join_iff.1 hgR).2.2.2)
      (FMap.mem_dom_of_eq_some a4) (FMap.mem_dom_of_eq_some a5)

theorem proof_target_supports (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hP : Proph pre y)
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E F).part y.env)
      (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (hyD : Supports (↑D : Set 𝔸) y) :
    Supports (↑(D ∪ (pre.map Prod.snd).toFinset) : Set 𝔸) σ' ∧
      Supports (↑D : Set 𝔸) ((SSA.SC.Pool.Env.liberal M sem E F).part x') := by
  set U := (pre.map Prod.snd).toFinset with hU
  set ρ := bdPerm pre with hρ
  set X := D ∪ U with hX
  obtain ⟨-, -, hDenv, hDwait, -, -, -, -⟩ := LzSt.supports_iff.1 hyD
  obtain ⟨hDopool, -, hDoenv, -, hDopriv⟩ := LibSt.supports_iff.1 hDenv
  have hDX : (↑D : Set 𝔸) ⊆ ↑X := Finset.coe_subset.2 Finset.subset_union_left
  have hρseen : ∀ n ∈ y.seen, ρ n ∈ X := fun n hn => bdPerm_seen hP hDwait (hInv.seenD hyD hn)
  -- the rest of the source, renamed
  have hρy : Supports (↑X : Set 𝔸) (ρ • y.pool) := by
    refine (hInv.seenPool.smul ρ).mono ?_
    rintro _ ⟨n, hn, rfl⟩
    exact hρseen n hn
  obtain ⟨hρT, hρp, hρo, -, hρt⟩ := Cfg.supports_iff.1 hρy
  obtain ⟨hρl, hρh⟩ := Tbl.supports_iff.1 hρT
  obtain ⟨hσT, -, -, -, -⟩ := Cfg.supports_iff.1 hσD
  obtain ⟨hσl, hσh⟩ := Tbl.supports_iff.1 hσT
  have hval : ∀ {β : Type u} [MulAction (FinPerm 𝔸) β] {m₁ : FMap 𝔸 β} {m₂ : FMap 𝔸 β} {a : 𝔸}
      {b : β}, Supports (↑X : Set 𝔸) m₁ → Supports (↑D : Set 𝔸) m₂ →
      (m₁.val a = some b ∨ m₂.val a = some b) →
      a ∈ (↑X : Set 𝔸) ∧ Supports (↑X : Set 𝔸) b := by
    intro β _ m₁ m₂ a b h₁ h₂ h
    rcases h with h | h
    · exact ⟨FMap.dom_subset_of_supports h₁ (FMap.mem_dom_of_eq_some h), FMap.supports_val h₁ h⟩
    · have h₂' : Supports (↑X : Set 𝔸) m₂ := h₂.mono hDX
      exact ⟨FMap.dom_subset_of_supports h₂' (FMap.mem_dom_of_eq_some h), FMap.supports_val h₂' h⟩
  have hlk : Supports (↑X : Set 𝔸) σ'.lk := FMap.supports_of_vals fun ℓ e he => by
    refine hval hρl hσl ?_
    rw [hTbl.lk ℓ] at he
    revert he
    cases (ρ • y.pool).lk.val ℓ with
    | some e' => dsimp only; split_ifs <;> intro he <;> simp_all
    | none => dsimp only; split_ifs <;> intro he <;> simp_all
  have hth : Supports (↑X : Set 𝔸) σ'.th := FMap.supports_of_vals fun a e he => by
    refine hval hρh hσh ?_
    rw [hTbl.th a] at he
    revert he
    split_ifs <;> intro he <;> simp_all
  -- the rest slot
  have hW := part_W1 (Fml := Fml) H.w1
  obtain ⟨r₀, ph, hr₀, hph, hrest⟩ := hPool.rest
  have hrs : supp y.pool.rest ⊆ y.seen :=
    supports_iff_supp.1 (Cfg.supports_iff.1 hInv.seenPool).2.2.2.1
  have hr₀s : supp r₀ ⊆ y.seen := by
    rw [hW _ _ _ hr₀] at hrs; exact Finset.union_subset_left hrs
  have hTs := Cfg.supports_tbl hInv.seenPool
  have hphs : supp ph ⊆ y.seen := BigJoin.supp_subset hW hph fun a _ => by
    cases hv : y.pool.th.val a with
    | none => simp only [Option.map_none, Option.getD_none, supp_emp]; exact Finset.empty_subset _
    | some e =>
      obtain ⟨Q, e⟩ := e
      have he := (Tbl.supports_th hTs hv).2.2
      cases e with
      | running => simp only [Option.map_some, Option.getD_some, ThrE.part, supp_emp]
                   exact Finset.empty_subset _
      | stopped q => simpa [ThrE.part] using ThrE.supp_of_stopped he
  have hsm : ∀ q : Part 𝔸 W Fml, supp q ⊆ y.seen → supp (ρ • q) ⊆ X := fun q hq n hn => by
    have h := hq (mem_supp_smul.1 hn)
    have e1 : n = ρ (ρ⁻¹ n) := by simp
    rw [e1]; exact hρseen _ h
  have hrest' : Supports (↑X : Set 𝔸) σ'.rest := by
    refine supports_iff_supp.2 ?_
    rw [hW _ _ _ hrest]
    exact Finset.union_subset (hsm _ hr₀s) (hsm _ hphs)
  refine ⟨Cfg.supports_iff.2 ⟨Tbl.supports_iff.2 ⟨hlk, hth⟩, ?_, ?_, hrest', ?_⟩, ?_⟩
  · rw [hPool.pool]; exact hρp
  · rw [hPool.out]; exact hρo
  · rw [hPool.tok]; exact hρt
  · -- the part of the liberal environment
    have hsX : Supports (↑D : Set 𝔸) x'.pool := BackLib.supports_pool H.fzEq hLib hDopool hσD hInv.pcD
    have hgE : E.part x'.env = E.part y.env.env := congrArg E.part hLib.env
    have hsgE : Supports (↑D : Set 𝔸) (E.part x'.env) := by
      rw [hgE]
      exact supports_iff_supp.2 (H.named.supp_part (hInv.seenG.trans (hInv.seenD hyD)) hDoenv)
    have hprod : BigJoin (x'.pool.part (E.part x'.env)) x'.pool.slots x'.prod := by
      rw [hgE]; exact hLib.prod
    have hpr := Cfg.supports_prod hsX hsgE hprod
    have hpv : x'.priv ⊆ D := by
      rw [hLib.priv]; exact Finset.union_subset hDopriv hInv.pcD
    intro π hπ
    show π • stripTok x'.priv x'.prod = stripTok x'.priv x'.prod
    rw [stripTok_smul, FinPerm.map_eq_of_fixes fun a ha => hπ a (Finset.mem_coe.2 (hpv ha)), hpr π hπ]

end

theorem LzSt.proof_shown_hdl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸} (h : n ∉ x.priv) :
    (LzSt.shown x).2.1.val n = x.prod.2.1.val n := by
  show (if n ∈ x.priv then none else x.prod.2.1.val n) = _
  rw [ite_eq_right h]

theorem LzSt.proof_shown_cell_out {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸}
    (h1 : n ∉ x.pool.lk.dom) (h2 : n ∉ x.priv) :
    (LzSt.shown x).2.2.1.val n = x.prod.2.2.1.val n :=
  LzSt.shown_cell_nf x (fun _ he => absurd (FMap.mem_dom_of_eq_some he) h1) h2

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

theorem BackInv.proof_park_sub {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) : Sub x.park x.prod := by
  obtain ⟨r₀, hr₀⟩ := hI.parkRest
  obtain ⟨Y₀, -, hY₀⟩ := hI.prodOk.take Cfg.rest_mem_slots
  exact Sub.trans ⟨r₀, hr₀⟩ ⟨Y₀, join_comm hY₀⟩

theorem BackInv.proof_fix_own {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    {pre : List (𝔸 × 𝔸)} (hI : BackInv sem own G gh D σ x gL gE) (hP : Proph pre x) :
    (∀ ℓ, (bdPerm pre • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (bdPerm pre • ·)) ∧
      (∀ a, (bdPerm pre • x.pool).th.val a = (x.pool.th.val a).map (bdPerm pre • ·)) := by
  have hTsupp := Tbl.supports_iff.1 (Cfg.supports_iff.1 hI.seenPool).1
  exact ⟨FMap.smul_val_fix fun ℓ hℓ => hP.fix (FMap.dom_subset_of_supports hTsupp.1 hℓ)
      (Finset.disjoint_left.1 hI.ownWait (Finset.mem_union_left _ hℓ)),
    FMap.smul_val_fix fun a ha => hP.fix (FMap.dom_subset_of_supports hTsupp.2 ha)
      (Finset.disjoint_left.1 hI.ownWait (Finset.mem_union_right _ ha))⟩

end

end SSA.Ve2a996fe.SC.Pool
