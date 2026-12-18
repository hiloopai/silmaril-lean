module

public import Silmaril.SSA.StageLink.Target.Thms
import Silmaril.Proofs.SSA.StageLink.Suffix

/-! Transporting a marked suffix in Neel Krishnaswami's stage proposal.
See `docs/ssa/ssa-v2/comparisons/stage-link.md`. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

variable {G D : Finset 𝔸} {J₀ : Set (A × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {z' : Y ⊕ A'} {p : Part 𝔸 W Fml}

open SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {g : Part 𝔸 W Fml} {sn B N : Finset 𝔸} {t : 𝔸} {tk : Option Fml}

/-- Adding finitely many names at a known state preserves the *existence*
of infinitely many marked moves. Later fresh choices may be renamed. -/
theorem inf_union (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} (known : Known E D σ q) (j : Finset 𝔸)
    (h : Infs M sem E D σ q) : Infs M sem E (D ∪ j) σ q :=
  Proofs.inf_union hW hE hsem known j h

/-- Transport an infinite marked suffix from a continuation at the false
auxiliary marking. All reachable suffix states must have an empty round
outbox and individually safe round actions. Choose the prophecy and liberal
target **before** the avoidance set. The backward relation holds at `K`.
The one-thread start and marked suffix persist at `K ∪ j`. -/
theorem link_inf (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) {fz : Y ⊕ A' → Y} {own : W → Finset 𝔸}
    (back : BackHyp M sem E fz own G) {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')}
    {o : LibSt 𝔸 S W Fml Y E.Q} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {whole : Part 𝔸 W Fml}
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (apart : Disjoint σ.pool.dom o.pool.out.dom) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) G
      (Rs G (Machine.namesPost J₀) c τ) (LzSt.start S Y g o sn) B N (.cont t z' p tk) x)
    (mv : Move sem σ g (.cont t z' p tk) σ' (LzSt.shown x))
    (fit' : Fits sem σ' (LzSt.shown x)) (new : Disjoint B (D ∪ supp (𝔸 := 𝔸) whole.1)) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let L := Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    let E₁ := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
    Infs M sem L D₁ σ' (.inl x) →
    (∀ v, (sys M sem L).Reach (D₁, σ', .inl x) v → v.2.1.out = FMap.empty ∧ SafeActs M v.2.1) →
    ∃ (bs : List (𝔸 × 𝔸)) (o' : LibSt 𝔸 S W Fml Y E.Q),
      let U := (bs.map Prod.snd).toFinset
      let K := D₁ ∪ U
      let target := (bdPerm bs • x.pool).withTbl σ'.toTbl
      PrAt bs x ∧ LzBackT M sem E (fun _ => False) fz bs ⟨∅⟩ D₁ σ' (LzSt.shown x) x K target o' ∧
      Known E₁ K target o' ∧ Infs M sem E₁ K target o' ∧ LibOk E G o' ∧
      o'.free = x.env.free ∪ (U \ D₁) ∧
      (∃ s : Finset 𝔸, s ⊆ D ∧ Disjoint s o'.free ∧ Supports (↑s : Set 𝔸) σ'.toTbl ∧
        (MvLbl.cont t z' p tk : MvLbl 𝔸 W Fml (Y ⊕ A')).names ⊆ s) ∧
      ∀ av : Finset 𝔸, ∃ (z : Y ⊕ A) (j : Finset 𝔸),
        Disjoint j (av ∪ K) ∧ j = supp (𝔸 := 𝔸) z \ K ∧ Supports (↑(K ∪ j) : Set 𝔸) z ∧
        (z, p) ∈ sumPost Set.univ (Machine.namesPost J₀ (K ∪ j)) ∧ Sum.map id τ z = z' ∧
        target = Cfg.one σ'.toTbl t (Tree.go c z) p tk ∧ Start E₁ (K ∪ j) σ'.toTbl t p tk o' ∧
        Infs M sem E₁ (K ∪ j) (Cfg.one σ'.toTbl t (Tree.go c z) p tk) o' :=
  Proofs.link_inf hc ht hJ back pre apart fit cont mv fit' new

end SSA.Pool.StageLink
