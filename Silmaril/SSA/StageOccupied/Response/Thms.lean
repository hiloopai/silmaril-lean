module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.Proofs.SSA.StageOccupied.Response

/-! Guarded forward responses in the local table fragment. Independent extension of
Neel Krishnaswami's split simulation and §4.15 of ssa-v2. -/

public section

universe u

namespace SSA.Pool.StageOccupied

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
    (no : NoNode E) : Responses M sem E own G R τ c post (Paired M sem E own G R τ c) :=
  Proofs.responses hf no

end SSA.Pool.StageOccupied
