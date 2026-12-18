module

public import Silmaril.SSA.StageForward.Entry.Singleton.Thms
public import Silmaril.SSA.StageForward.Entry.Move.Thms
import Silmaril.Proofs.SSA.StageForward.Entry.Observer

/-! Observer moves and preservation at every weak endpoint.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-entry.md`. -/

public section

universe u

namespace SSA.Pool.StageForward.Entry

open Nom SepAlg
open SSA.V15c66f83.SC.Pool (cfg0)
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {E : Env 𝔸 W Fml Y} {q : E.Q}

open SSA.Ve2a996fe.SC.Pool (BkGh)
open SSA.SC.Pool (LibSt)
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.Vf590ad4c.SC.Pool (FwdAtW)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τ : A → X} {own : W → Finset 𝔸}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.SC.Pool.Env (liberal)
open SSA.Vf590ad4c.SC.Pool (S4Inv FwdAt)

variable {o : LibSt 𝔸 S W Fml Y E.Q} {fz : Y ⊕ X → Y}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}

open SSA.V79f482db.SC.Pool (StageOk)
open SSA.Vf590ad4c.SC.Pool (FwdMoveTo)
variable {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : RestSt S E}
  {r r' : RealSt S E A} {l : LazySt S E X}
  {g : Part 𝔸 W Fml} {σ : Cfg 𝔸 S W Fml (Y ⊕ A)}

open SSA.Ve2a996fe.SC.Pool (CopyKept)
variable {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml (Y ⊕ A)}
  {σ' : Cfg 𝔸 S W Fml (Y ⊕ A)}
  {q' : (goOn M sem E (fun _ => False) (Tree.go c)).Q} {acc : Bool}

/-- The three move side conditions at a confined singleton.
No thread of the empty rest can step and no result is pending. -/
theorem guards (ok : StageOk M sem J sd G c b τ D σ g o)
    (src : FwdAtW M sem E own G Rs (fun _ => False) (Sum.map id τ) (Tree.go c)
      θ pre gh x (D, σ, (cfg0 S Y, g, o)) l)
    (mv : Move sem σ g lb σ' q'.2.1) :
    CopyKept θ pre x σ σ' ∧ Disjoint (θ • lb).given x.env.free ∧
      ¬ RsThr M sem (liberal M sem E (fun _ => False)) (Tree.go c) (cfg0 S Y, g, o) B N lb q' :=
  Proofs.guards ok src mv

/-- Until a round-pool step is taken, every real observer move has
a strong response and leaves another singleton satisfying StageOk. -/
theorem observer (ok : StageOk M sem (Machine.namesPost J₀) sd G c b τ D σ g o)
    (H : FwdHyp M sem E fz own G Rs (fun _ => False) (Sum.map id τ) (Tree.go c) Jr)
    (src : FwdAt M sem E own G Rs (fun _ => False) (Sum.map id τ) (Tree.go c)
      θ pre gh x (D, σ, (cfg0 S Y, g, o)) l)
    (edge : (sys M sem (goOn M sem E (fun _ => False) (Tree.go c))).move
      (D, σ, (cfg0 S Y, g, o)) acc r') :
    r'.2.2.1 = cfg0 S Y ∧ r'.2.2.2.1 = (liberal M sem E (fun _ => False)).part r'.2.2.2.2 ∧
    StageOk M sem (Machine.namesPost J₀) sd G c b τ r'.1 r'.2.1 r'.2.2.2.1 r'.2.2.2.2 ∧
    FwdMoveTo M sem E own G Rs (fun _ => False) (Sum.map id τ) (Tree.go c) θ D acc r' l :=
  Proofs.observer ok H src edge

/-- Every related endpoint of an observer move at a singleton satisfies S4.
In particular preservation does not assume a canonical response. -/
theorem preserved (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (hJ : Supports (↑G : Set 𝔸) J₀)
    (ok : StageOk M sem (Machine.namesPost J₀) sd G c b τ D σ g o)
    (H : FwdHyp M sem E fz own G (StageLink.Rs G (Machine.namesPost J₀) c τ)
      (fun _ => False) (Sum.map id τ) (Tree.go c) (StageLink.Jr G (Machine.namesPost J₀)))
    (src : FwdAt M sem E own G (StageLink.Rs G (Machine.namesPost J₀) c τ)
      (fun _ => False) (Sum.map id τ) (Tree.go c) θ pre gh x (D, σ, (cfg0 S Y, g, o)) l)
    (edge : (sys M sem (goOn M sem E (fun _ => False) (Tree.go c))).move
      (D, σ, (cfg0 S Y, g, o)) acc r')
    {θ' : FinPerm 𝔸} {bs : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸} {x' : RestSt S E} {l' : LazySt S E X}
    (dst : FwdAtW M sem E own G (StageLink.Rs G (Machine.namesPost J₀) c τ)
      (fun _ => False) (Sum.map id τ) (Tree.go c) θ' bs gh' x' r' l') :
    S4Inv M sem E own G (StageLink.Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
      (StageLink.Jr G (Machine.namesPost J₀)) (Machine.namesPost J₀) c b τ sd θ' bs x' r' l' :=
  Proofs.preserved h hJ ok H src edge dst

end SSA.Pool.StageForward.Entry
