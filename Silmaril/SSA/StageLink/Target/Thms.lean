module

public import Silmaril.SSA.StageLink.Fresh.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreStart.Thms
import Silmaril.Proofs.SSA.StageLink.Target

/-! The one-thread target at a result of Neel Krishnaswami's lazy environment.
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
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable {g : Part 𝔸 W Fml} {sn B N : Finset 𝔸} {t : 𝔸} {tk : Option Fml}
  {bs : List (𝔸 × 𝔸)}

/-- After a lazy continuation and any compatible future bindings, choose
a fresh representative that works for **every** replacement table.
The support of the renamed tree is derived from the transition. No
hypothesis about actions, `fz`, or the other loop is used. -/
theorem cont_target (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) {q : E.Q} {x : LzSt 𝔸 S W Fml Y E.Q}
    (cont : LzThr M sem E G (Rs G (Machine.namesPost J₀) c τ)
      (LzSt.start S Y g q sn) B N (.cont t z' p tk) x)
    (hg : G ⊆ sn) (hsn : sn ⊆ D) (st : Supports (↑D : Set 𝔸) (LzSt.start S Y g q sn))
    (label : (MvLbl.cont t z' p tk : MvLbl 𝔸 W Fml (Y ⊕ A')).given ⊆ D)
    (new : Disjoint B D) (pr : PrAt bs x) {K : Finset 𝔸}
    (reserve : D ∪ B ∪ (bs.map Prod.snd).toFinset ⊆ K) (av : Finset 𝔸) :
    ∃ (z : Y ⊕ A) (j : Finset 𝔸),
      Disjoint j (av ∪ K) ∧ j = supp (𝔸 := 𝔸) z \ K ∧ Supports (↑(K ∪ j) : Set 𝔸) z ∧
      (z, p) ∈ sumPost Set.univ (Machine.namesPost J₀ (K ∪ j)) ∧ Sum.map id τ z = z' ∧
      ∀ T : Tbl 𝔸 W Fml, (bdPerm bs • x.pool).withTbl T = Cfg.one T t (Tree.go c z) p tk :=
  Proofs.cont_target hc ht hJ cont hg hsn st label new pr reserve av

/-- Result and confinement clauses at the concrete target of `BackStart.target_ok`.
The pre-move whole contributes its heap support. Only the read result, token,
id, part and table need a support clear of the target's unmade stand-ins.
This theorem does not assert the remaining first-state or run obligations. -/
theorem link_target (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')}
    {o : LibSt 𝔸 S W Fml Y E.Q} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) F D σ g o sn)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G (Rs G (Machine.namesPost J₀) c τ)
      (LzSt.start S Y g o sn) B N (.cont t z' p tk) x)
    (mv : Move sem σ g (.cont t z' p tk) σ' (LzSt.shown x)) (new : Disjoint B D)
    (pr : PrAt bs x) (whole : Part 𝔸 W Fml) (av : Finset 𝔸) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let U := (bs.map Prod.snd).toFinset
    let K := D₁ ∪ U
    (∃ s : Finset 𝔸, s ⊆ D ∧ Disjoint s (x.env.free ∪ (U \ D₁)) ∧
      Supports (↑s : Set 𝔸) σ'.toTbl ∧
      (MvLbl.cont t z' p tk : MvLbl 𝔸 W Fml (Y ⊕ A')).names ⊆ s) ∧
    ∃ (z : Y ⊕ A) (j : Finset 𝔸),
      Disjoint j (av ∪ K) ∧ j = supp (𝔸 := 𝔸) z \ K ∧ Supports (↑(K ∪ j) : Set 𝔸) z ∧
      (z, p) ∈ sumPost Set.univ (Machine.namesPost J₀ (K ∪ j)) ∧ Sum.map id τ z = z' ∧
      (bdPerm bs • x.pool).withTbl σ'.toTbl = Cfg.one σ'.toTbl t (Tree.go c z) p tk :=
  Proofs.link_target hc ht hJ pre cont mv new pr whole av

end SSA.Pool.StageLink
