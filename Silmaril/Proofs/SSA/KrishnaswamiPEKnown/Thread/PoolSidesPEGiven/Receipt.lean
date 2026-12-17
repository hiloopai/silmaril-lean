module

public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEKnown.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Runs
import Silmaril.Proofs.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Crossing

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEGiven.lean
   Revision eacde6ef2bf24484bb990e54ee63f9546111c73c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Veacde6ef.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open _root_.SSA.SC.Pool.Script (Mv)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem proof_probe_false (hK : PEOkKn (X := X) M sem own) (hP : PEHyp M sem own)
    {D₀ D G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {o : Option Fml} {h : SHist 𝔸 W Fml X} {s : Finset 𝔸} {u u' : 𝔸}
    (hle : LeR M sem Sp D₀ c c' p) (hD0 : D₀ ⊆ D) (hok : Script.Ok G H)
    (hS : Start (Env.script G H) D T t p o h) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) h.part)
    (hs : Supports (↑s : Set 𝔸) c') (hps : supp (𝔸 := 𝔸) p ⊆ s) (hts : t ∈ s)
    (hos : supp (𝔸 := 𝔸) o ⊆ s) (huD : u ∈ D) (hus : u ∉ s)
    {Dw : Finset 𝔸} {σw : Cfg 𝔸 S W Fml X} {hw : SHist 𝔸 W Fml X} {PLw PTw : Finset 𝔸}
    (hR : (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
      ((D, Cfg.one T t c p o, h), ∅, ∅) ((Dw, σw, hw), PLw, PTw))
    (hu' : u' ∉ Dw) {l : MvLbl 𝔸 W Fml X} {σ₂ : Cfg 𝔸 S W Fml X} {g₂ : Part 𝔸 W Fml}
    (hMv : Move sem σw hw.part l σ₂ g₂) (hF2 : Fits sem σ₂ g₂) (hTP : TakesPool PLw PTw l)
    (hul : u ∈ l.given) : False := by
  set π := FinPerm.swap u u' with hπ
  have hW := hP.w1
  have hV := hle.valid.mono hD0
  have hc : Supports (↑D : Set 𝔸) c := hV.sup
  have hDw : D ⊆ Dw := proof_sys_reach_mono (sdSys.proof_reach_sys (sdCut.proof_reach_sdSys hR))
  have hu'D : u' ∉ D := fun h' => hu' (hDw h')
  have hut : t ≠ u := fun e => hus (e ▸ hts)
  have hu't : t ≠ u' := fun e => hu'D (e ▸ hS.id)
  have hπt : π t = t := FinPerm.swap_apply_of_ne_of_ne hut hu't
  have hfix : ∀ {A : Type u} [Nominal 𝔸 A] (x : A), supp (𝔸 := 𝔸) x ⊆ s →
      supp (𝔸 := 𝔸) x ⊆ D → π • x = x := fun x h1 h2 =>
    smul_eq_of_fixes_supp fun a ha => FinPerm.swap_apply_of_ne_of_ne
      (fun e => hus (e ▸ h1 ha)) (fun e => hu'D (e ▸ h2 ha))
  have hoD : supp (𝔸 := 𝔸) o ⊆ D := by
    cases o with
    | none => rw [supp_none]; exact Finset.empty_subset _
    | some Q => rw [supp_some]; exact hS.tok Q rfl
  have hπp : π • p = p := hfix p hps hS.part
  have hπo : π • o = o := hfix o hos hoD
  have hsafe : ∀ v, (sdCut M sem (Env.script G H) π).Reach ((D, Cfg.one T t c p o, h), ∅, ∅) v →
      SafeActs M v.1.2.1 := fun v hv =>
    OkAt.proof_safeActs (hV.runs (Env.script G H) D h t T o (Finset.Subset.refl _) hS hSp hfit _ _ _
      (sdSys.proof_reach_sys (sdCut.proof_reach_sdSys hv)))
  obtain ⟨D₁', σ₁', hRt, -, hprobe⟩ := hK hP G H u u' D T t c p o h Dw σw hw PLw PTw hok hS huD hc
    hfit hu' hπp hπt hπo hsafe hR
  obtain ⟨σ₂', g₂', hMv', hF2'⟩ := hprobe l σ₂ g₂ hMv hF2 hTP
  -- the renamed start
  have himg : (π '' (↑D : Set 𝔸)) ⊆ ↑(D ∪ {u'}) := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h1 : a = u
    · subst h1
      rw [hπ, FinPerm.swap_apply_left]
      exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    · have h2 : a ≠ u' := fun e => hu'D (e ▸ Finset.mem_coe.1 ha)
      rw [hπ, FinPerm.swap_apply_of_ne_of_ne h1 h2]
      exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 ha))
  have hDmap : D.map π.toEmbedding ⊆ D ∪ {u'} := fun a ha => by
    have h1 := Finset.coe_map π.toEmbedding D ▸ (Finset.mem_coe.2 ha)
    exact Finset.mem_coe.1 (himg h1)
  have hN' : (Env.script (G.map π.toEmbedding) (π • H)).Named (D ∪ {u'}) :=
    (Env.Named.script_conj hS.env π).mono hDmap
  have hhS : Supports (↑(D ∪ {u'}) : Set 𝔸) (π • h) := (hS.state.smul π).mono himg
  have hS' : Start (Env.script (G.map π.toEmbedding) (π • H)) (D ∪ {u'}) (π • T) t p o (π • h) :=
    ⟨hN', Finset.mem_union_left _ hS.id, (hS.tbl.smul π).mono himg,
      hS.part.trans Finset.subset_union_left,
      fun Q hQ => (hS.tok Q hQ).trans Finset.subset_union_left, hhS⟩
  have hfit' : Fits sem (Cfg.one (π • T) t c p o)
      ((Env.script (G.map π.toEmbedding) (π • H)).part (π • h)) := by
    have h1 := hfit.smul hP.semEq π
    rw [Cfg.smul_one, hπt, hπp, hπo] at h1
    show Fits sem _ (SHist.part (π • h))
    rw [SHist.part_smul]
    exact fits_one_iff.1 h1
  have hs' : Supports (↑(s ∪ D.map π.toEmbedding) : Set 𝔸) (Cfg.one (π • T) t c' p o) := by
    have hts' : t ∈ s ∪ D.map π.toEmbedding := Finset.mem_union_left _ hts
    refine Cfg.supports_iff.2 ⟨(hS.tbl.smul π).mono ?_,
      FMap.supports_single (Finset.mem_coe.2 hts')
        (supports_pair (hs.mono (Finset.coe_subset.2 Finset.subset_union_left))
          (supports_iff_supp.2 (hps.trans Finset.subset_union_left))),
      FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
      supports_tokOne (Finset.mem_coe.2 hts') fun Q hQ => supports_iff_supp.2 ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      refine Finset.mem_coe.2 (Finset.mem_union_right _ ?_)
      rw [FinPerm.mem_map, FinPerm.inv_apply_self]
      exact Finset.mem_coe.1 ha
    · subst hQ
      rw [← supp_some]
      exact hos.trans Finset.subset_union_left
  obtain ⟨h₁'', hg, -, hprobes⟩ := LeR.given_named hW hP.noInv hP.pers hle
    (hD0.trans Finset.subset_union_left) hS' hSp hfit' hs' hRt
  -- the probe
  have hpart : h₁''.part = (π • hw).part := hg.part
  obtain ⟨zz, hzz⟩ := proof_sys_reach_fits hRt hfit'
  have hzz' : FitsAt sem σ₁' (SHist.part h₁'') zz := by rw [hpart]; exact hzz
  obtain ⟨hlm, hln, hlg⟩ := Move.proof_probe_names hW hMv' hTP
  set r : SRec 𝔸 W Fml X := ⟨∅, l, false, g₂'⟩ with hr
  have e1 : (⟨h₁''.init, h₁''.recs ++ [] ++ [r]⟩ : SHist 𝔸 W Fml X) = h₁''.snoc r := by
    simp [SHist.snoc]
  have hpr : SHist.part (h₁''.snoc r) = g₂' := by simp [SHist.part, SHist.snoc, hr]
  have hok_h := Script.hists_ok hN' hhS
  have hokP : Script.Ok (D ∪ {u'})
      {x : SHist 𝔸 W Fml X | x.Pre ⟨h₁''.init, h₁''.recs ++ [] ++ [r]⟩} := by
    rw [e1]
    refine ⟨fun x r' hx => ?_, fun x r' hx s₀ hs₀ hx₀ => ?_⟩
    · rcases SHist.proof_pre_snoc_cases hx with ⟨-, rfl⟩ | hx
      · show l.made ⊆ ∅
        rw [hlm]
      · exact hok_h.fresh x r' (hg.pre hx)
    · rcases SHist.proof_pre_snoc_cases hx with ⟨rfl, rfl⟩ | hx
      · have hgs : supp (𝔸 := 𝔸) (π • hw).part ⊆ s₀ := by
          rw [← hpart]
          exact supp_subset fun ρ hρ => by rw [← SHist.part_smul, hx₀ ρ hρ]
        have hsub : ∀ y, y ∈ supp (𝔸 := 𝔸) (π • hw).part ∪ l.given →
            y ∈ s₀ ∪ (∅ : Finset 𝔸) ∪ l.given := by
          intro y hy
          rcases Finset.mem_union.1 hy with hy | hy
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hgs hy))
          · exact Finset.mem_union_right _ hy
        intro ρ hρ
        rw [SRec.smul_def]
        show (⟨(∅ : Finset 𝔸).map ρ.toEmbedding, ρ • l, false, ρ • g₂'⟩ : SRec 𝔸 W Fml X) =
          ⟨∅, l, false, g₂'⟩
        rw [Finset.map_empty, MvLbl.supports_iff.2 (fun y hy => hsub y (hln hy)) ρ hρ,
          supports_iff_supp.2 (fun y hy => hsub y (hlg hy)) ρ hρ]
      · exact hok_h.made x r' (hg.pre hx) s₀ hs₀ hx₀
  have hReachP : (sys M sem (Env.script (D ∪ {u'})
      {x : SHist 𝔸 W Fml X | x.Pre ⟨h₁''.init, h₁''.recs ++ [] ++ [r]⟩})).Reach
      (D₁', σ₁', h₁'') (D₁' ∪ ∅ ∪ supp zz.1, σ₂', ⟨h₁''.init, h₁''.recs ++ [] ++ [r]⟩) := by
    rw [e1]
    refine Relation.ReflTransGen.single (Or.inr ⟨false, ?_⟩)
    refine EMove.mk (z := zz) (B := ∅) (N := ∅) (l := l) hzz' ?_ ?_ ?_
      (Finset.disjoint_empty_left _)
    · refine ⟨r, rfl, rfl, Finset.Subset.refl _, rfl, rfl, 1, fun _ _ => rfl, _, ?_,
        (one_smul _ _).symm⟩
      rw [← e1]
      exact SHist.Pre.refl _
    · show Move sem σ₁' (SHist.part h₁'') l σ₂' (SHist.part (h₁''.snoc r))
      rw [hpart, hpr]
      exact hMv'
    · show Fits sem σ₂' (SHist.part (h₁''.snoc r))
      rw [hpr]
      exact hF2'
  rcases hprobes [] r _ σ₂' hokP hReachP u hul (Finset.mem_union_left _ huD) with h1 | h1
  · rcases Finset.mem_union.1 h1 with h2 | h2
    · exact hus h2
    · rw [FinPerm.mem_map, hπ, FinPerm.swap_inv, FinPerm.swap_apply_left] at h2
      exact hu'D h2
  · obtain ⟨r', hr', hn, -⟩ := h1
    rw [List.append_nil] at hr'
    obtain ⟨r₀, hr₀, e⟩ := Script.Gen.proof_lbl_of hg r' hr'
    have hr₀' : r₀ ∈ hw.recs.map (π • ·) := hr₀
    obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.1 hr₀'
    have hKw : Known (Env.script G H) Dw σw hw :=
      Known.reach hW (sdSys.proof_reach_sys (sdCut.proof_reach_sdSys hR)) (hS.known hc)
    have hsr : Supports (↑Dw : Set 𝔸) r₁ := SHist.proof_supports_rec hKw.state hr₁
    have hln₁ : r₁.lbl.names ⊆ Dw :=
      MvLbl.supports_iff.1 fun ρ hρ => congrArg SRec.lbl (hsr ρ hρ)
    rw [e] at hn
    have hn' : u ∈ (π • r₁.lbl).names := hn
    rw [MvLbl.names_smul, FinPerm.mem_map, hπ, FinPerm.swap_inv, FinPerm.swap_apply_left] at hn'
    exact hu' (hln₁ hn')

theorem proof_givenTakenOk_of (hK : PEOkKn (X := X) M sem own) : GivenTakenOk (X := X) M sem Sp own := by
  intro hP D₀ D G H c c' p T t o h s u D₁ σ₁ σ₂ h₁ h₂ PL PT B N l acc z hle hD0 hok hS hSp hfit
    hs hps hts hos huD hus hR hz hmv hMv hF2 hBd hTP hul
  obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset D₁
  have hW := hP.w1
  have hc : Supports (↑D : Set 𝔸) c := (hle.valid.mono hD0).sup
  have hKn : ∀ v, (sdSys M sem (Env.script G H)).Reach ((D, Cfg.one T t c p o, h), ∅, ∅) v →
      Known (Env.script G H) v.1.1 v.1.2.1 v.1.2.2 := fun v hv =>
    Known.reach hW (sdSys.proof_reach_sys hv) (hS.known hc)
  have claim : ∀ v, (sdSys M sem (Env.script G H)).Reach ((D, Cfg.one T t c p o, h), ∅, ∅) v →
      (sdSys M sem (Env.script G H)).Reach v ((D₁, σ₁, h₁), PL, PT) →
      ((sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
          ((D, Cfg.one T t c p o, h), ∅, ∅) v ∨
        ∃ v₀ v₀' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × SHist 𝔸 W Fml X) × Finset 𝔸 × Finset 𝔸,
          (sdSys M sem (Env.script G H)).Reach ((D, Cfg.one T t c p o, h), ∅, ∅) v₀ ∧
          (sdSys M sem (Env.script G H)).step v₀ v₀' ∧
          (sdSys M sem (Env.script G H)).Reach v₀' v ∧
          ((∃ ℓ, ℓ ∉ v₀.2.1 ∧ v₀'.1.2.1.lk.val ℓ ≠ v₀.1.2.1.lk.val ℓ ∧
              ∃ e, v₀.1.2.1.lk.val ℓ = some e ∧ u ∈ supp (𝔸 := 𝔸) e.2.part) ∨
            ∃ a, a ∉ v₀.2.2 ∧ v₀'.1.2.1.th.val a ≠ v₀.1.2.1.th.val a ∧
              ∃ e, v₀.1.2.1.th.val a = some e ∧ u ∈ supp (𝔸 := 𝔸) e.2.part)) := by
    intro v hv
    induction hv with
    | refl => exact fun _ => Or.inl Relation.ReflTransGen.refl
    | @tail v₁ v₂ hv₁ ht ih =>
      intro hfin
      have hfin₁ := Relation.ReflTransGen.head ht hfin
      have hu'₁ : u' ∉ v₁.1.1 := fun h' => hu' (proof_sys_reach_mono (sdSys.proof_reach_sys hfin₁) h')
      rcases ih hfin₁ with hcut | ⟨w, w', hw, hst, hw', hbad⟩
      · rcases ht with hs1 | ⟨acc', hm1⟩
        · by_cases hfix : StepFix (FinPerm.swap u u') v₁ v₂
          · exact Or.inl (hcut.tail (Or.inl ⟨hs1, hfix⟩))
          · exact Or.inr ⟨v₁, v₂, hv₁, hs1, Relation.ReflTransGen.refl,
              proof_cross_step hfix (hKn v₁ hv₁).pool hu'₁⟩
        · by_cases hfix : MoveFix (FinPerm.swap u u') v₁ v₂
          · exact Or.inl (hcut.tail (Or.inr ⟨acc', hm1, hfix⟩))
          · exfalso
            obtain ⟨_, _, _, l', _, _, _, _, hMv1, hF1, _, hTP1, hul1⟩ :=
              proof_cross_move hm1 hfix (hKn v₁ hv₁).pool hu'₁
            obtain ⟨⟨Dw, σw, hw⟩, PLw, PTw⟩ := v₁
            exact proof_probe_false hK hP hle hD0 hok hS hSp hfit hs hps hts hos huD hus hcut hu'₁ hMv1
              hF1 hTP1 hul1
      · exact Or.inr ⟨w, w', hw, hst, hw'.tail ht, hbad⟩
  rcases claim _ hR Relation.ReflTransGen.refl with hcut | hex
  · exact (proof_probe_false hK hP hle hD0 hok hS hSp hfit hs hps hts hos huD hus hcut hu' hMv hF2 hTP
      hul).elim
  · exact hex

end SSA.Veacde6ef.SC.Pool
