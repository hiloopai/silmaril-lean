module

public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Defs
import Silmaril.Proofs.SSA.StageForward.Entry.Consume
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdEnvOldB.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdEnvERestB.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdCont.Thms

/-! Matching every guarded move before the rest is occupied.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-entry.md`. -/

public section

universe u

namespace SSA.Pool.StageForward.Entry.Proofs

open Nom SepAlg
open SSA.Vf590ad4c.SC.Pool (FwdAtW FwdAt FwdMoveTo)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {D B N : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
  {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}

/-- Copy preservation is automatic while the real rest is empty. -/
theorem copy (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (empty : q.1.pool = FMap.empty) : CopyKept θ pre x σ σ' := by
  rcases h.phase with ⟨_, _, _, hx, _⟩ | ⟨ne, _⟩
  · rw [hx]
    constructor <;> intro a ha <;> exact (Finset.notMem_empty a (Finset.mem_sdiff.mp ha).1).elim
  · exact (ne empty).elim

/-- Guarded split moves from an empty rest, including collection. -/
theorem move (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    (h : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (empty : q.1.pool = FMap.empty)
    (hf : FitsAt sem σ q.2.1 z) (obs : (Env.goOn M sem E F d).move q B N lb acc q')
    (mv : Move sem σ q.2.1 lb σ' q'.2.1) (fit : Fits sem σ' q'.2.1)
    (fresh : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (env : ∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
      BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q' →
      Disjoint (θ • lb).given x.env.free)
    (payload : ∀ lz : MvLbl 𝔸 W Fml Z, RsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) d q B N lb q' →
      SSA.Ve4af7af9.SC.Pool.TakesOut pre x (θ • lb) →
      LRel (fun z z' => z' = τz z) (θ • lb) lz → Disjoint lz.given x.env.free)
    (good : ∀ s y p, σ.out.val s = some (y, p) → Jr y p)
    (after : q'.1.pool ≠ FMap.empty → σ'.out = FMap.empty) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q') l := by
  rcases obs with ⟨thread, marked⟩ | ⟨l₀, rel, side⟩
  · cases thread with
    | thr _ step =>
      cases step with
      | @mk ρ _ _ _ _ t _ _ _ st _ =>
        have absent {e} (val : ρ.pool.val t = some e) : False := by
          change ρ.pool = FMap.empty at empty
          rw [empty, FMap.val_empty] at val
          cases val
        cases st <;> exact (absent (by assumption)).elim
    | resume h₁ h₂ h₃ =>
      exact SSA.Vf590ad4c.SC.Pool.fwdMoveContOk E fz own G Rs F τz d Jr H θ pre gh x D σ σ'
        _ _ ∅ ∅ _ _ _ _ z l acc h hf (.resume h₁ h₂ h₃) marked mv fit fresh
        (fun lz => payload lz (.resume h₁ h₂ h₃)) good h.restOut (fun ne => (ne empty).elim) after
  · have given := env l₀ rel side
    have src := side
    obtain ⟨ρ, g, o⟩ := q
    obtain ⟨ρ', g', o'⟩ := q'
    cases side with
    | take _ out _ _ _ =>
      have no := h.restOut
      change ρ.out = FMap.empty at no
      rw [no] at out
      cases out
    | env act _ _ _ =>
      rcases act with ⟨old, mark⟩ | ⟨under, fr, pv⟩
      · by_cases same : o'.free = o.free
        · exact SSA.Vf590ad4c.SC.Pool.feo_start E fz own G Rs F τz d Jr H θ pre gh x D σ σ' _ _
            B N lb l₀ z l acc h hf rel src rfl old mark mv fit fresh given empty same
        · exact makeStart E fz own G Rs F τz d Jr H θ pre gh x D σ σ' _ _
            B N lb l₀ z l acc h hf rel src rfl old mark mv fit fresh given empty same
      · exact SSA.Vf590ad4c.SC.Pool.fee_start E fz own G Rs F τz d Jr H θ pre gh x D σ σ' _ _
          B N lb l₀ z l acc h hf rel src under fr pv mv fit fresh given empty

end SSA.Pool.StageForward.Entry.Proofs
