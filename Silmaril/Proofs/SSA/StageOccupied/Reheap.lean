module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Frame.Thms

/-! Independent extension of Neel Krishnaswami's *ssa-v2*, §4.15. -/

public section
universe u
namespace SSA.Pool.StageOccupied.Proofs
open Nom SepAlg
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open SSA.V15c66f83.SC.Pool
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.Vf590ad4c.SC.Pool (FwdAt FwdAtW FwdMoveTo)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- Replace the lower observer heap while retaining the token component.
Only the owned names of the frame of the lazy rest must be fixed by
the pending bindings. This follows at the source, before the heap changes. -/
theorem replaceHeap {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {fz : Z → Y} {own : W → Finset 𝔸} {G D : Finset 𝔸} {gh : BkGh 𝔸} {τz : Zr → Z}
    {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σa : Cfg 𝔸 S W Fml Zr} {σl : Cfg 𝔸 S W Fml Z} {ρa : Cfg 𝔸 S W Fml Y}
    {lib lib' ext ga : Part 𝔸 W Fml}
    (h : BackHyp M sem E fz own G) (round : RoundPool τz σa σl) (hp : Proph pre x)
    (pool : BackPool (bdPerm pre) σl x ρa)
    (tbl : BackTbl (bdPerm pre) ∅ σl x (ρa.withTbl σa.toTbl))
    (nil : ρa.toTbl = Tbl.nil)
    (inv : BackInv (Q := E.Q) sem own G gh D σl (LzSt.noFree x) lib ext)
    (fitL : Fits sem σl (LzSt.shown x))
    (prodR : BigJoin (ρa.part lib') ρa.slots ga) (fitR : Fits sem σa ga)
    (tok : lib'.2 = lib.2) :
    ∃ u : W, BigJoin (x.pool.part lib') x.pool.slots (u, x.prod.2) ∧
      Fits sem σl (u, (LzSt.shown x).2) := by
  obtain ⟨zl, hl⟩ := fitL
  obtain ⟨zr, hr⟩ := fitR
  have xl : BigJoin (x.pool.part lib) x.pool.slots x.prod := inv.prodOk
  obtain ⟨ar, rt, jr⟩ := hr.prod.take Cfg.env_mem_slots
  obtain ⟨al, lt, jl⟩ := hl.prod.take Cfg.env_mem_slots
  obtain ⟨rr, rrParts, rJoin⟩ := prodR.take Cfg.env_mem_slots
  obtain ⟨rl, rlParts, lJoin⟩ := xl.take Cfg.env_mem_slots
  have r0 : BigJoin (ρa.part emp) ρa.slots rr := by
    rw [Cfg.part_env (g := lib')]
    exact BigJoin.replace Cfg.env_mem_slots rrParts (join_comm (join_emp _))
  have l0 : BigJoin (x.pool.part emp) x.pool.slots rl := by
    rw [Cfg.part_env (g := lib)]
    exact BigJoin.replace Cfg.env_mem_slots rlParts (join_comm (join_emp _))
  obtain ⟨w, combined, lower⟩ := join_assoc rJoin.1 jr.1
  have split := frameSplit round hp pool tbl nil inv rt lt r0 l0 (join_comm combined)
  obtain ⟨w', lowerTbl, withRest⟩ := join_assoc' lower split
  let π := bdPerm pre
  have fixed : ∀ a ∈ own (π • rl.1), π⁻¹ a = a := by
    intro a ha
    rw [h.ownEq] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    have inProd : b ∈ own x.prod.1 := h.ownSub _ _ _ (join_comm lJoin.1) hb
    have seen : b ∈ x.seen := supp_fst_subset_part inv.seenProd (h.ownSupp _ inProd)
    have fix : π b = b := hp.fix seen (Finset.disjoint_left.mp inv.noOwn inProd)
    show π⁻¹ (π b) = π b
    rw [fix]
    exact FinPerm.inv_apply_of_fixes fix
  obtain ⟨z, swap⟩ := h.valSwap w' (π • rl.1) zr.1 π⁻¹ withRest fixed
  rw [inv_smul_smul] at swap
  obtain ⟨u, uj, all⟩ := join_assoc (join_comm lowerTbl) swap
  refine ⟨u, ?_, (z, zl.2), ?_, ⟨hl.agree.hdls, hl.agree.cells, hl.agree.runs,
    hl.agree.stopped⟩, hl.good, hl.out⟩
  · have same : Join lib'.2 rl.2 x.prod.2 := tok.symm ▸ lJoin.2
    rw [Cfg.part_env (g := lib)]
    exact BigJoin.replace Cfg.env_mem_slots rlParts ⟨uj, same⟩
  · rw [Cfg.part_env (g := LzSt.shown x)]
    exact BigJoin.replace Cfg.env_mem_slots lt ⟨join_comm all, jl.2⟩

end SSA.Pool.StageOccupied.Proofs
