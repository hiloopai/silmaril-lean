module

public import Silmaril.SSA.StageReader.Absorb.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms
import Silmaril.Proofs.SSA.StageReader.Link

/-! Matching an exit or feedback of Neel Krishnaswami’s lazy loop stage.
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
  {D₀ D G sn B N : Finset 𝔸} {g p whole : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {z : Y ⊕ A'}
  {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')} {v m : Cfg 𝔸 S W Fml Y}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {π : FinPerm 𝔸} {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {own : W → Finset 𝔸}

/-- With the two suffix guards and a marked run, obtain the original run and
the external join at the same reservation. The bindings and observer are
chosen before the set of names to avoid. -/
theorem link_inf
    (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) (Tree.go b)
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (old : LibJoinF M sem E G π (D₀, v, o) s m)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) G
      (Rs G (Machine.namesPost J₀) c τ)
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let H := Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    let L := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
    EmptySuffix M sem H (D₁, σ', .inl x) →
    (∀ w, (sys M sem H).Reach (D₁, σ', .inl x) w → SafeActs M w.2.1) →
    Infs M sem H D₁ σ' (.inl x) →
    ∃ (bs : List (𝔸 × 𝔸)) (q : LibSt 𝔸 S W Fml Y E.Q),
      let U := (bs.map Prod.snd).toFinset
      let K := D₁ ∪ U
      let target := (bdPerm bs • x.pool).withTbl σ'.toTbl
      PrAt bs x ∧ BackAt M sem E (fun _ => False) (Tree.go b) bs D₁ σ' x q ∧
      LibOk E G q ∧ q.free = o.free ∪ (U \ D₁) ∧ Known L K target q ∧
      ∀ av : Finset 𝔸, ∃ (w : Y ⊕ A) (j : Finset 𝔸),
        Disjoint j (av ∪ K) ∧ j = supp (𝔸 := 𝔸) w \ K ∧ Supports (↑(K ∪ j) : Set 𝔸) w ∧
        (w, p) ∈ sumPost Set.univ (Machine.namesPost J₀ (K ∪ j)) ∧ Sum.map id τ w = z ∧
        target = Cfg.one σ'.toTbl t (Tree.go c w) p tk ∧
        Infs M sem L (K ∪ j) (Cfg.one σ'.toTbl t (Tree.go c w) p tk) q ∧
        LibJoinF M sem E G π (K ∪ j, Cfg.one σ'.toTbl t (Tree.go b z) p tk, q) s m :=
  Proofs.link_inf hc ht hJ back pre before old fit cont mv fresh

/-- At a valid exit the two continuation trees literally agree. Transfer the
marked run to the external state with its reservation unchanged. -/
theorem exit_inf {y : Y} {Post : Finset 𝔸 → Set ((Y ⊕ A') × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {root : 𝔸}
    (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) (Tree.go b)
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (old : LibJoinF M sem E G π (D₀, v, o) s m)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) G
      (Rs G (Machine.namesPost J₀) c τ)
      (LzSt.start S Y g o sn) B N (.cont t (.inl y) p tk) x)
    (mv : Move sem σ g (.cont t (.inl y) p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let H := Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    Valid M sem H Post Sp root (D, σ, .inl (LzSt.start S Y g o sn)) →
    Infs M sem H D₁ σ' (.inl x) → (sys M sem E).Inf s :=
  Proofs.exit_inf hc ht hJ back pre before old fit cont mv fresh

end SSA.Pool.StageReader
