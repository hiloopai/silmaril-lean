module

public import Silmaril.SSA.StageAbsorption.Absorb.Thms
public import Silmaril.SSA.StageLink.Target.Thms
import Silmaril.Proofs.SSA.StageAbsorption.Loop

/-! Absorbing peers at a loop exit or feedback in Neel Krishnaswami’s loop stage.
See `docs/ssa/ssa-v2/comparisons/stage-absorption.md`. -/

public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {o : LibSt 𝔸 S W Fml Y E.Q} {D₀ D G sn : Finset 𝔸}
  {g p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {v m : Cfg 𝔸 S W Fml Y}

variable {A A' : Type u} [Nominal 𝔸 A] [Nominal 𝔸 A']
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {τ : A → A'} {J₀ : Set (A × Part 𝔸 W Fml)}
  {B N : Finset 𝔸} {bs : List (𝔸 × 𝔸)} {z' : Y ⊕ A'}
  {σ₁ σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {whole : Part 𝔸 W Fml} {π : FinPerm 𝔸} {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {own : W → Finset 𝔸}

/-- Read the peers by the public loop continuation. At the same enlarged
reservation, the renamed lazy thread is literally an original continuation,
and the public continuation joins to the unchanged external state. The
observer does not depend on the avoidance set. This is a state relation.
It asserts no run of either continuation. -/
theorem link
    (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (mark : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (pre : PreStart M sem E G (StageLink.Rs G (Machine.namesPost J₀) c τ) F D σ₁ g o sn)
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E F) (Tree.go b)
      (D, σ₁, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (old : LibJoinF M sem E G π (D₀, v, o) s m)
    (fit : FitsAt sem σ₁ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G
      (StageLink.Rs G (Machine.namesPost J₀) c τ) (LzSt.start S Y g o sn) B N (.cont t z' p tk) x)
    (mv : Move sem σ₁ g (.cont t z' p tk) σ₂ (LzSt.shown x))
    (fit' : Fits sem σ₂ (LzSt.shown x)) (empty : σ₂.out = FMap.empty)
    (fresh : Disjoint B D) (pr : PrAt bs x) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let K := D₁ ∪ (bs.map Prod.snd).toFinset
    let L := SSA.SC.Pool.Env.liberal M sem E F
    ∃ q : LibSt 𝔸 S W Fml Y E.Q, BackAt M sem E F (Tree.go b) bs D₁ σ₂ x q ∧ LibOk E G q ∧
      ∀ av : Finset 𝔸, ∃ (w : Y ⊕ A) (j : Finset 𝔸),
        Disjoint j (av ∪ K) ∧ j = supp (𝔸 := 𝔸) w \ K ∧ Supports (↑(K ∪ j) : Set 𝔸) w ∧
        (w, p) ∈ sumPost Set.univ (Machine.namesPost J₀ (K ∪ j)) ∧ Sum.map id τ w = z' ∧
        (bdPerm bs • x.pool).withTbl σ₂.toTbl = Cfg.one σ₂.toTbl t (Tree.go c w) p tk ∧
        Known L (K ∪ j) (Cfg.one σ₂.toTbl t (Tree.go c w) p tk) q ∧
        LibJoinF M sem E G π (K ∪ j, Cfg.one σ₂.toTbl t (Tree.go b z') p tk, q) s m :=
  Proofs.link hc ht hJ back mark pre before old fit cont mv fit' empty fresh pr

end SSA.Pool.StageAbsorption
