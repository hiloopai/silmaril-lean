module

public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolGuess.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong4.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLoopCong4.lean
   Revision 5681a2c5c2862dfde90b9e54086289850220bc8f.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-loop-runs.md. -/

/-! SC loop boundaries for two representations. `LoopHypRuns` uses run validity. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 C] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

/-- The name remains reserved after both the thread and its outbox entry disappear. -/
def Gone {Q : Type u} (t : 𝔸) (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) : Prop :=
  t ∈ v.1 ∧ v.2.1.pool.val t = none ∧ v.2.1.out.val t = none

/-- Run-valid loop bodies with feedback compared through `lam` and `rho`.
The mapped rounds are compared at each length. The two finite loop observations
are premises for transferring the two infinite observations. -/
structure LoopHypRuns (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (K₀ : Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (lam : A → C) (rho : A' → C) : Prop where
  hW : NomSepAlg.W1 𝔸 W
  hM : ∀ a, M.PersAct a
  hE : M.Equivariant
  hI : M.NoInvent
  hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → JL D₁ ⊆ JL D₂
  hJ' : ∀ D₁ D₂, D₁ ⊆ D₂ → JR D₁ ⊆ JR D₂
  hcs : FunSupports (↑sd : Set 𝔸) c
  hcs' : FunSupports (↑sd : Set 𝔸) c'
  hlam : FunSupports (↑sd : Set 𝔸) lam
  hrho : FunSupports (↑sd : Set 𝔸) rho
  hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ JL D →
    ValidRuns M sem (fun D => sumPost Set.univ (JL D)) (fun _ => ∅) D (c a) p
  hc' : ∀ D b p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A') → (b, p) ∈ JR D →
    ValidRuns M sem (fun D => sumPost Set.univ (JR D)) (fun _ => ∅) D (c' b) p
  hK : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ K₀ → (π • a, π • p) ∈ K₀
  hJK : ∀ D, JL D ⊆ K₀
  /-- A left feedback name must be visible in the fixed support, its image or its part. -/
  hN : ∀ a p, (a, p) ∈ K₀ → supp a ⊆ sd ∪ supp (lam a) ∪ supp p
  /-- Recover the left invariant when the images agree and the entry is supported. -/
  hKJ : ∀ D a b p, sd ⊆ D → (a, p) ∈ K₀ → (b, p) ∈ JR D → lam a = rho b →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → supp p ⊆ D →
    (a, p) ∈ JL D
  hle : ∀ (n : ℕ) D a b p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A') → lam a = rho b →
    (a, p) ∈ JL D → (b, p) ∈ JR D →
    ShowsLeS M sem (fun _ => ∅) D (Tree.bind (Tree.rounds c n a) (Tree.rmap lam))
      (Tree.bind (Tree.rounds c' n b) (Tree.rmap rho)) p
  hfin : ∀ D a b p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A') → lam a = rho b →
    (a, p) ∈ JL D → (b, p) ∈ JR D →
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' b) p

noncomputable instance Env.loopRMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (K₀ : Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (lam : A → C) (rho : A' → C) (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (E.loopRD16 M sem K₀ c lam rho F).Q :=
  Env.gateMulAction (E.guess M sem (fun z : Y ⊕ A' => GoesD16 K₀ c lam (Sum.map id rho z)) F) _

end Pool

end SSA
