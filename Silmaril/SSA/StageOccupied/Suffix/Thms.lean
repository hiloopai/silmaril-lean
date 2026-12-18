module

public import Silmaril.SSA.StageOccupied.Defs
public import Silmaril.SSA.StageForward.Transfer.Thms
import Silmaril.Proofs.SSA.StageOccupied.Suffix

/-! Active suffixes after the visible round has retired. Independent extension
of Neel Krishnaswami's split simulation. The segment argument adapts
Silmaril StageForward's proof of gated_inf. -/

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

open StagePrefix (flagged)
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.Ve2a996fe.SC.Pool.Env (lazyOf)
variable {r₀ : RealSt S E A} {l₀ : LazySt S E X} {t : 𝔸}
  {u₀ : StageForward.Full S (SSA.SC.Pool.Env.liberal M sem E (fun _ => False))}

/-- If the real round has no workers and the rest is occupied, its
outbox is empty. Regardless of the code of the continuation, the
strict lazy gate admits an infinite marked suffix from either flag. -/
theorem suffix
    (hf : FwdHyp M sem E f own G R (fun _ => False) (Sum.map id τ) (Tree.go c) post)
    (no : NoNode E)
    (pair : FwdAt M sem E own G R (fun _ => False) (Sum.map id τ) (Tree.go c) θ pre gh x r₀ l₀)
    (loc : Local (M := M) (sem := sem) (E := E) (G := G) (Rs := R) (F := fun _ => False) l₀)
    (retired : r₀.2.1.pool = FMap.empty) (occ : r₀.2.2.1.pool ≠ FMap.empty) (b : Bool) :
    let H := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
    let P := goOn M sem E (fun _ => False) (Tree.go c)
    let L := lazyOf M sem E G R (fun _ => False)
    BRel sem H (Tree.go c) r₀ u₀ →
    Valid M sem H (fun _ => Set.univ) (fun _ => ∅) t u₀ →
    StageForward.Active M sem H t u₀ →
    (sys M sem P).Inf r₀ → (sys M sem (L.gate fun _ => False)).Inf (flagged l₀ b) :=
  Proofs.suffix hf no pair loc retired occ b

end SSA.Pool.StageOccupied
