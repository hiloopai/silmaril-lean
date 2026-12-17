module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEFit.Thms
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStep.Thms
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Thms
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEProbe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPERun.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸}

theorem proof_map_eq_self_of_fixes
    {𝔸 : Type u} [DecidableEq 𝔸]
    {π : FinPerm 𝔸} {B : Finset 𝔸} (h : ∀ a ∈ B, π a = a) :
    B.map π.toEmbedding = B := by
  ext a
  rw [FinPerm.mem_map]
  constructor
  · intro ha
    have := h _ ha
    rw [FinPerm.apply_inv_self] at this
    exact this ▸ ha
  · intro ha
    have := h a ha
    have e : π⁻¹ a = a := by
      conv_lhs => rw [← this]
      exact FinPerm.inv_apply_self π a
    rw [e]
    exact ha

theorem proof_map_swap_subset
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {u u' : 𝔸} {N : Finset 𝔸} :
    N.map (FinPerm.swap u u').toEmbedding ⊆ N ∪ {u'} ∪ {u} := by
  intro a ha
  rw [FinPerm.mem_map, FinPerm.swap_inv] at ha
  by_cases h1 : a = u
  · exact Finset.mem_union_right _ (Finset.mem_singleton.2 h1)
  · by_cases h2 : a = u'
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.2 h2))
    · rw [FinPerm.swap_apply_of_ne_of_ne h1 h2] at ha
      exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)

theorem proof_supp_fst_sub (z : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) z.1 ⊆ supp z := by
  obtain ⟨w, k⟩ := z
  rw [supp_prod]
  exact Finset.subset_union_left

theorem Known.proof_supp_env {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : SHist 𝔸 W Fml X} (hK : Known (Env.script G H) D σ q) :
    supp (𝔸 := 𝔸) q.part ⊆ D :=
  hK.env.supp_part (Finset.Subset.refl _) hK.state

theorem proof_pe_run (hP : PEHyp M sem own) {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)} {u u' : 𝔸}
    {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {o : Option Fml} {h : SHist 𝔸 W Fml X}
    (hS : Start (Env.script G H) D T t p o h) (huD : u ∈ D) (hc : Supports (↑D : Set 𝔸) c)
    (hp : FinPerm.swap u u' • p = p) (ht : FinPerm.swap u u' t = t)
    (ho : FinPerm.swap u u' • o = o)
    (hsafe : ∀ v, (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
        ((D, Cfg.one T t c p o, h), ∅, ∅) v → SafeActs M v.1.2.1)
    {v : (Finset 𝔸 × Cfg 𝔸 S W Fml X × SHist 𝔸 W Fml X) × Finset 𝔸 × Finset 𝔸}
    (hR : (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
        ((D, Cfg.one T t c p o, h), ∅, ∅) v)
    (hu' : u' ∉ v.1.1) :
    ∃ D' : Finset 𝔸,
      (sys M sem (Env.script (G.map (FinPerm.swap u u').toEmbedding)
          (FinPerm.swap u u' • H))).Reach
        (D ∪ {u'}, Cfg.one (FinPerm.swap u u' • T) t c p o, FinPerm.swap u u' • h)
        (D', mixCfg (FinPerm.swap u u') v.2.1 v.2.2 v.1.2.1, FinPerm.swap u u' • v.1.2.2) ∧
      D' ⊆ v.1.1 ∪ {u'} ∧ PEInv (FinPerm.swap u u') u u' v.2.1 v.2.2 v.1.2.1 v.1.2.2.part ∧
      Known (Env.script G H) v.1.1 v.1.2.1 v.1.2.2 := by
  set π := FinPerm.swap u u' with hπ
  have hW := hP.w1
  induction hR with
  | refl =>
    refine ⟨D ∪ {u'}, ?_, Finset.Subset.refl _, ?_, hS.known hc⟩
    · rw [mixCfg_one]
      exact Relation.ReflTransGen.refl
    · exact PEInv.start hπ hp ht ho (fun h' => hu' (hS.part h'))
        (fun e => hu' (e ▸ hS.id))
  | @tail v₁ v₂ hv₁ htr ih =>
    have hmono : v₁.1.1 ⊆ v₂.1.1 := by
      rcases htr with hs | ⟨acc, hm⟩
      · exact sys_reach_mono (Relation.ReflTransGen.single (Or.inl hs.1.1))
      · exact sys_reach_mono (Relation.ReflTransGen.single (Or.inr ⟨acc, hm.1.1⟩))
    obtain ⟨D', hreach, hD', hI, hK⟩ := ih (fun h' => hu' (hmono h'))
    have hu'₁ : u' ∉ v₁.1.1 := fun h' => hu' (hmono h')
    have huD₁ : u ∈ v₁.1.1 :=
      sys_reach_mono (sdSys.reach_sys (sdCut.reach_sdSys hv₁)) huD
    have hsafe₁ := hsafe v₁ hv₁
    obtain ⟨⟨D₁, σ₁, q₁⟩, PL₁, PT₁⟩ := v₁
    obtain ⟨⟨D₂, σ₂, q₂⟩, PL₂, PT₂⟩ := v₂
    have hN : PENames π u u' D₁ σ₁ q₁.part := ⟨hπ, huD₁, hu'₁, hK.pool, (Known.proof_supp_env hK)⟩
    rcases htr with ⟨⟨hsys, hPL, hPT⟩, hfL, hfT⟩ | ⟨acc, ⟨hsys, hPL, hPT⟩, hfL, hfT, hfO⟩
    · -- a step
      have hK₂ : Known (Env.script G H) D₂ σ₂ q₂ := hK.step hW hsys
      have hsys' : EStep M sem SHist.part (D₁, σ₁, q₁) (D₂, σ₂, q₂) := hsys
      cases hsys' with
      | @mk _ _ _ _ t₀ B N z hF hs hd =>
        obtain ⟨z', hf', hz'⟩ := PEInv.fitsAt hP hN hI hF
        have hu'B : u' ∉ B := fun h' => hu' (Finset.mem_union_left _
          (Finset.mem_union_right _ (Step.made_subset hs h')))
        obtain ⟨hI₂, N', hst', hN'⟩ := PEInv.step hP hN hI hF hs hd hsafe₁ hu'B hK₂.pool hu'
          hPL hPT hfL hfT hf' hz'
        have hz'1 : supp (𝔸 := 𝔸) z'.1 ⊆ D₁ ∪ {u'} := (proof_supp_fst_sub z').trans hz'
        refine ⟨D' ∪ N' ∪ supp (𝔸 := 𝔸) z'.1, hreach.tail (Or.inl ?_), ?_, hI₂, hK₂⟩
        · show EStep M sem SHist.part _ _
          have hf'' : FitsAt sem (mixCfg π PL₁ PT₁ σ₁) (SHist.part (π • q₁)) z' := by
            rw [SHist.part_smul]; exact hf'
          have hst'' : Step M sem (mixCfg π PL₁ PT₁ σ₁) (SHist.part (π • q₁)) t₀ B N'
              (mixCfg π PL₂ PT₂ σ₂) := by
            rw [SHist.part_smul]; exact hst'
          refine EStep.mk hf'' hst'' (Finset.disjoint_left.2 fun b hb hb' => ?_)
          have hb₁ : b ∈ D₁ ∪ {u'} := by
            rcases Finset.mem_union.1 hb' with h1 | h1
            · exact hD' h1
            · exact hz'1 h1
          rcases Finset.mem_union.1 hb₁ with h1 | h1
          · exact Finset.disjoint_left.1 hd hb (Finset.mem_union_left _ h1)
          · exact hu'B (Finset.mem_singleton.1 h1 ▸ hb)
        · intro b hb
          rcases Finset.mem_union.1 hb with hb | hb
          · rcases Finset.mem_union.1 hb with hb | hb
            · rcases Finset.mem_union.1 (hD' hb) with h1 | h1
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ h1))
              · exact Finset.mem_union_right _ h1
            · rcases Finset.mem_union.1 (hN' hb) with h1 | h1
              · exact Finset.mem_union_left _ h1
              · exact Finset.mem_union_right _ h1
          · rcases Finset.mem_union.1 (hz'1 hb) with h1 | h1
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ h1))
            · exact Finset.mem_union_right _ h1
    · -- a move
      have hK₂ : Known (Env.script G H) D₂ σ₂ q₂ := hK.move hsys
      have hsys' : EMove sem SHist.part (fun q B N l q' => Script.Mv G H q B N l acc q')
          (D₁, σ₁, q₁) (D₂, σ₂, q₂) := hsys
      cases hsys' with
      | @mk _ _ _ _ _ B N l z hF hmv hm hfit hd =>
        obtain ⟨z', hf', hz'⟩ := PEInv.fitsAt hP hN hI hF
        have hz'1 : supp (𝔸 := 𝔸) z'.1 ⊆ D₁ ∪ {u'} := (proof_supp_fst_sub z').trans hz'
        have hBN : B ⊆ N := hK.env.known _ _ _ _ _ _ hmv
        have hmade : Disjoint l.made D₁ := Finset.disjoint_left.2 fun b hb hb' =>
          Finset.disjoint_left.1 hd (hK.env.fresh _ _ _ _ _ _ hmv hb)
            (Finset.mem_union_left _ hb')
        have hl : l.names ⊆ D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1 := by
          obtain ⟨r, hq', -, -, hrl, -⟩ := hmv
          have hr : r ∈ q₂.recs := by rw [hq']; simp [SHist.snoc]
          have hsr := SHist.supports_rec hK₂.state hr
          rw [← hrl]
          exact MvLbl.supports_iff.1 fun ρ hρ => congrArg SRec.lbl (hsr ρ hρ)
        obtain ⟨hI₂, hmv'⟩ := PEInv.move hP hN hI hF hm hfit hmade hK₂.pool (Known.proof_supp_env hK₂) hl hu'
          hPL hPT hfL hfT hfO hf'
        obtain ⟨z₂, hz₂⟩ := hfit
        have hN₂ : PENames π u u' (D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1) σ₂ q₂.part :=
          ⟨hπ, Finset.mem_union_left _ (Finset.mem_union_left _ huD₁), hu', hK₂.pool,
            (Known.proof_supp_env hK₂)⟩
        obtain ⟨z₂', hf₂', -⟩ := PEInv.fitsAt hP hN₂ hI₂ hz₂
        have hu'N : u' ∉ N := fun h' => hu' (Finset.mem_union_left _ (Finset.mem_union_right _ h'))
        have hBfix : B.map π.toEmbedding = B := proof_map_eq_self_of_fixes fun b hb =>
          FinPerm.swap_apply_of_ne_of_ne
            (fun e => Finset.disjoint_left.1 hd hb (Finset.mem_union_left _ (e ▸ huD₁)))
            (fun e => hu'N (e ▸ hBN hb))
        refine ⟨D' ∪ N.map π.toEmbedding ∪ supp (𝔸 := 𝔸) z'.1,
          hreach.tail (Or.inr ⟨acc, ?_⟩), ?_, hI₂, hK₂⟩
        · show EMove sem SHist.part
            (fun q B N l q' => Script.Mv (G.map π.toEmbedding) (π • H) q B N l acc q') _ _
          have hf'' : FitsAt sem (mixCfg π PL₁ PT₁ σ₁) (SHist.part (π • q₁)) z' := by
            rw [SHist.part_smul]; exact hf'
          have hmv'' : Move sem (mixCfg π PL₁ PT₁ σ₁) (SHist.part (π • q₁)) (π • l)
              (mixCfg π PL₂ PT₂ σ₂) (SHist.part (π • q₂)) := by
            rw [SHist.part_smul, SHist.part_smul]; exact hmv'
          have hfit'' : Fits sem (mixCfg π PL₂ PT₂ σ₂) (SHist.part (π • q₂)) := by
            rw [SHist.part_smul]; exact ⟨z₂', hf₂'⟩
          refine EMove.mk hf'' (Script.Mv.conj hmv π) hmv'' hfit''
            (Finset.disjoint_left.2 fun b hb hb' => ?_)
          rw [hBfix] at hb
          have hb₁ : b ∈ D₁ ∪ {u'} := by
            rcases Finset.mem_union.1 hb' with h1 | h1
            · exact hD' h1
            · exact hz'1 h1
          rcases Finset.mem_union.1 hb₁ with h1 | h1
          · exact Finset.disjoint_left.1 hd hb (Finset.mem_union_left _ h1)
          · exact hu'N (Finset.mem_singleton.1 h1 ▸ hBN hb)
        · intro b hb
          have hgoal : ∀ b, b ∈ D₁ ∪ {u'} → b ∈ D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∪ {u'} := by
            intro b hb
            rcases Finset.mem_union.1 hb with h1 | h1
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ h1))
            · exact Finset.mem_union_right _ h1
          rcases Finset.mem_union.1 hb with hb | hb
          · rcases Finset.mem_union.1 hb with hb | hb
            · exact hgoal b (hD' hb)
            · rcases Finset.mem_union.1 (proof_map_swap_subset hb) with h1 | h1
              · rcases Finset.mem_union.1 h1 with h2 | h2
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ h2))
                · exact Finset.mem_union_right _ h2
              · rw [Finset.mem_singleton.1 h1]
                exact hgoal u (Finset.mem_union_left _ huD₁)
          · exact hgoal b (hz'1 hb)

theorem proof_peOkKn : PEOkKn (X := X) M sem own := by
  intro hP G H u u' D T t c p o h D₁ σ₁ h₁ PL PT _hok hS huD hc hfit hu' hp ht ho hsafe hR
  obtain ⟨D', hreach, -, hI, hK⟩ := proof_pe_run hP hS huD hc hp ht ho hsafe hR hu'
  refine ⟨D', mixCfg (FinPerm.swap u u') PL PT σ₁, hreach, sdMix_mixCfg _ _ _ _, ?_⟩
  intro l σ₂ g₂ hMv hF2 hTP
  have huD₁ : u ∈ D₁ := sys_reach_mono (sdSys.reach_sys (sdCut.reach_sdSys hR)) huD
  have hN : PENames (FinPerm.swap u u') u u' D₁ σ₁ h₁.part :=
    ⟨rfl, huD₁, hu', hK.pool, (Known.proof_supp_env hK)⟩
  obtain ⟨z, hz⟩ := sys_reach_fits (sdSys.reach_sys (sdCut.reach_sdSys hR)) hfit
  obtain ⟨z', hf', -⟩ := PEInv.fitsAt hP hN hI hz
  obtain ⟨σ₂', g₂', hmv', hF'⟩ := PEInv.probe hP hN hI hz hf' hMv hF2 hTP
  refine ⟨σ₂', g₂', ?_, hF'⟩
  rw [SHist.part_smul]
  exact hmv'

theorem proof_givenTakenOk {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} :
    GivenTakenOk (X := X) M sem Sp own :=
  givenTakenOk_of proof_peOkKn

end SSA.V2d0080c6.SC.Pool
