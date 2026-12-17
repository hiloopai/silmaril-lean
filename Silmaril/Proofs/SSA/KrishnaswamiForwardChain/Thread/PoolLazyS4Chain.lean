module

public import Silmaril.SSA.KrishnaswamiForwardChain.Thread.PoolLazyS4ChainLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4Chain.lean
   Revision 12a1dcfa25edb35efda91b7370db4d45d2fa11b1. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V12a1dcfa.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open _root_.SSA.V79f482db.SC.Pool hiding FwdAt FwdStepOk FwdStartOk
open scoped Pointwise ProdAlg
open _root_.SSA.Veacde6ef.SC.Pool
open _root_.SSA.SC.Pool.Script (Mv)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem proof_givenChainOk_of (hK : PEOkKn (X := X) M sem own) : GivenChainOk (X := X) M sem Sp own := by
  intro hP L _ D₀ D c c' p T t o q s u D₁ σ₁ σ₂ σ₃ q₁ g₂ g₃ PL PT PL₂ PT₂ l hle hD0 hSL hSp hfit
    hs hps hts hos huD hus hR hch hMv hF3 hTP hul
  have hW := hP.w1
  have hN := hSL.env
  -- the run, replayed beside the script of its history
  obtain ⟨hrun, hgrun, -, hrep⟩ := dark_replay (M := M) (sem := sem) (u := u) hN.known
    (w₀ := (D, Cfg.one T t c p o, q)) (PL := ∅) (PT := ∅)
    (Script.Gen.nil : Script.Gen L q ⟨L.part q, []⟩ q) hR
  have hF1 : Fits sem σ₁ (L.part q₁) :=
    sys_reach_fits (sdSys.reach_sys (sdDark.reach_sdSys hR)) hfit
  -- the chain, as moves of the script, after it
  obtain ⟨x', hpre, hpart, hokx, hchain⟩ := chain_script hW u hch hrun hgrun.part hF1
  have hok : Script.Ok D {y | y.Pre x'} :=
    hokx D ((Script.hists_ok hN hSL.state).anti fun y hy => hgrun.pre hy)
  obtain ⟨D₂, hR2⟩ := hchain D {y | y.Pre x'} (fun y hy => hy) D₁
  have hR1 := hrep D {y | y.Pre x'} fun y hy => hy.trans hpre
  have hRall := hR1.trans hR2
  -- the start beside the script
  have hh0 : Supports (↑D : Set 𝔸) (⟨L.part q, []⟩ : SHist 𝔸 W Fml X) := fun π hπ => by
    rw [SHist.smul_def]
    simp only [List.map_nil]
    rw [← hN.part π (fun a ha => hπ a (Finset.mem_coe.2 ha)), hSL.state π hπ]
  have hS : Start (Env.script D {y | y.Pre x'}) D T t p o ⟨L.part q, []⟩ :=
    ⟨Env.script_named hok, hSL.id, hSL.tbl, hSL.part, hSL.tok, hh0⟩
  -- a name new for the whole run and the chain; the run and the chain are in the cut
  obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset D₂
  have hcut := dark_cut hK hP hle hD0 hok hS hSp hfit hs hps hts hos huD hus hRall hu'
  have hMv' : Move sem σ₂ x'.part l σ₃ g₃ := by rw [hpart]; exact hMv
  exact probe_false hK hP hle hD0 hok hS hSp hfit hs hps hts hos huD hus hcut hu' hMv' hF3 hTP hul

end

end SSA.V12a1dcfa.SC.Pool
