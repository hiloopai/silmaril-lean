module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Local.Thms
import Silmaril.SSA.StageOccupied.Preserve.Thms
import Silmaril.SSA.StageOccupied.Round.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStep.Thms
import Silmaril.SSA.StageForward.Transfer.Thms

/-! Guarded forward responses in the local table fragment. Independent extension of
Neel Krishnaswami's split simulation and §4.15 of ssa-v2. -/

public section

universe u

namespace SSA.Pool.StageOccupied.Proofs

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
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

open StageForward (RealSt LazySt RestSt Rel Responses)

variable {A X : Type u} [Nominal 𝔸 A] [Nominal 𝔸 X]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → X}
  {R : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {f : Y ⊕ X → Y} {post : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem responses
    (hf : FwdHyp M sem E f own G R (fun _ => False) (Sum.map id τ) (Tree.go c) post)
    (no : NoNode E) : Responses M sem E own G R τ c post (Paired M sem E own G R τ c) := by
  refine ⟨fun _ _ _ _ _ _ h => h.1.toFwdAtW, ?_, ?_⟩
  · rintro θ pre gh x r r' l ⟨pair, frag⟩ edge safe after
    obtain ⟨π, ghost, v, tick, _, _, dst⟩ :=
      SSA.Vf590ad4c.SC.Pool.fwdStepOk E f own G R _ _ _ post hf θ pre gh x r r' l pair edge
        (copy pair.toFwdAtW frag.1.1.1) safe after
    exact ⟨π, ghost, v, tick, dst, fragment_step frag tick⟩
  · rintro θ pre gh x r r' l b ⟨pair, frag⟩ edge good out stay after
    have inner := frag.1.2
    rw [pair.st] at inner
    cases edge with | mk fit obs mv fits fresh =>
    obtain ⟨π, bs, ghost, y, s, v, first, tail, agree, dst⟩ :=
      move hf pair no inner (target frag.1.1) fit obs mv fits fresh good out stay after
    have path : (sys M sem (Env.lazyOf M sem E G R (fun _ => False))).Reach s v := Relation.ReflTransGen.mono (fun _ _ h => Or.inr ⟨false, h⟩) _ _ tail
    exact ⟨π, bs, ghost, y, s, v, first, tail, agree, dst, fragment_reach no (fragment_move no frag first) path⟩

end SSA.Pool.StageOccupied.Proofs
