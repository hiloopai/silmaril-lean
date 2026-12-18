module

public import Silmaril.SSA.StageReader.Link.Thms
public import Silmaril.SSA.StageReader.Feedback.Defs
import Silmaril.Proofs.SSA.StageReader.Feedback

/-! Typed feedback with a tree reader in Neel Krishnaswami’s loop stage.
See `docs/ssa/ssa-v2/comparisons/stage-reader.md`. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open StageAbsorption (BackAt)
open StageLink (Rs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {o : LibSt 𝔸 S W Fml Y E.Q}
  {D₀ D G sn B N : Finset 𝔸} {g p whole : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml}
  {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')} {v m : Cfg 𝔸 S W Fml Y}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {π : FinPerm 𝔸} {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {own : W → Finset 𝔸}

variable {sd : Finset 𝔸} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {a' : A'} {root : 𝔸}

/-- Use validity to discharge both reachable-state guards. Choose bindings and one
observer for the original marked loop and the public join, then restart all
four valid systems. No equivariant map from feedback to exit values is required. -/
theorem feedback
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) (Tree.go b)
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (old : LibJoinF M sem E G π (D₀, v, o) s m)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) G
      (Rs G (Machine.namesPost J₀) c τ)
      (LzSt.start S Y g o sn) B N (.cont t (.inr a') p tk) x)
    (mv : Move sem σ g (.cont t (.inr a') p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let H := Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    Valid M sem H (fun K => sumPost Set.univ (J' K)) (fun _ => ∅) root
      (D, σ, .inl (LzSt.start S Y g o sn)) →
    Infs M sem H D₁ σ' (.inl x) →
    t = root ∧ (a', p) ∈ J' D ∧
      ∃ (bs : List (𝔸 × 𝔸)) (q : LibSt 𝔸 S W Fml Y E.Q),
        let K := D₁ ∪ (bs.map Prod.snd).toFinset
        PrAt bs x ∧ BackAt M sem E (fun _ => False) (Tree.go b) bs D₁ σ' x q ∧ LibOk E G q ∧
        ∀ av : Finset 𝔸, ∃ (a : A) (j : Finset 𝔸),
          Disjoint j (av ∪ K) ∧ Supports (↑(K ∪ j) : Set 𝔸) a ∧ τ a = a' ∧
          (a, p) ∈ Machine.namesPost J₀ (K ∪ j) ∧
          Next M sem E own J₀ J' sd G c b τ (K ∪ j) σ'.toTbl t a p tk q π s m :=
  Proofs.feedback unif sdG hJ back pre before old fit cont mv fresh

end SSA.Pool.StageReader
