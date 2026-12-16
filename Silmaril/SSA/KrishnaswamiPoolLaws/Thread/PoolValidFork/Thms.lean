module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidFork.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- **A state with the two readings is as validity of the parent asks.**  No thread faults, by
(union).  A result is on the left in one of the readings: in the first it is a result of the
parent, in its postcondition, and the second has none.  The parent at `stop` is on the left in
the first. -/
theorem Both.okAt {t a : 𝔸} {Qf : Fml} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Both M sem E (ParentAt M sem E Post Sp t) (ChildAt M sem E Qf a) u) :
    OkAt M sem Post Sp t u.1 u.2.1 :=
  Both.proof_okAt h

variable [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}

/-- **Before the fork the state is as validity asks**, if `P` is precise and the part has a part in
`P`: the one thread is at `fork`, which does not fault, and there is no result. -/
theorem ForkPre.okAt (hP : Precise sem P)
    (hp : ∃ pc pp : Part 𝔸 W Fml, pc ∈ sem P ∧ Join pc pp p)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : ForkPre sem E D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) t p o u) :
    OkAt M sem Post Sp t u.1 u.2.1 :=
  ForkPre.proof_okAt hP hp h

/-- **A transition of the pool before the fork.**  A move of the environment leaves the pool as it
is.  The step of `fork` leaves the two readings: the parent beside `E` with the child, with what
validity of the parent gives along its runs, and the child beside `E` with the parent. -/
theorem ForkPre.tr (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      ValidRuns M sem (fun _ => ∅) (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      ValidRuns M sem Post Sp (insert a D₀) (κ (Sum.inl a)) pp')
    (hSp : StopOk sem Sp o) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : ForkPre sem E D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) t p o u)
    (htr : (sys M sem E).tr u u') :
    ForkPre sem E D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) t p o u' ∨
      ∃ a, Both M sem E (ParentAt M sem E Post Sp t) (ChildAt M sem E Qf a) u' :=
  ForkPre.proof_tr hW hM hE hI hsem hchild hparent hSp h htr

/-! ## The rule -/

/-- **The rule of `fork`, for validity on runs.**  Let `P` be precise and the part `p` have a part in `P`.
Let the child of `κ` be valid on runs with each part of `p` in `P`, for a thread that returns nothing
and stops with a part of `Qf`; and let the parent of `κ` be valid with the other part and the handle of
the child.  Both are asked knowing the id of the child, which is new.  Then `fork[P, Qf]` followed by
`κ` is valid on runs with `p`. -/
theorem ValidRuns.fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsup : Supports (↑D₀ : Set 𝔸) (Tree.node _ κ))
    (hP : Precise sem P) (hp : ∃ pc pp : Part 𝔸 W Fml, pc ∈ sem P ∧ Join pc pp p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      ValidRuns M sem (fun _ => ∅) (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      ValidRuns M sem Post Sp (insert a D₀) (κ (Sum.inl a)) pp') :
    ValidRuns M sem Post Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p :=
  ValidRuns.proof_fork hW hM hE hI hsem hsup hP hp hchild hparent

end Pool

end SSA
