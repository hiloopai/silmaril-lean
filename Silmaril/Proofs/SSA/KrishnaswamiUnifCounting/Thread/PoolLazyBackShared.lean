module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackShared.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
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

end SSA.V710257e1.SC.Pool
