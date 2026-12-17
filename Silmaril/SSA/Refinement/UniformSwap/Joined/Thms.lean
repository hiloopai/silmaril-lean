module

public import Silmaril.SSA.Refinement.UniformSwap.Joined.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.JoinedPool

/-!
# Joined branches suffice for marked checkpoints

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {Fml X Y : Type u}

/-- A return with no pending join. -/
theorem joined_ret (x : X) : Joined ∅ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
  Proofs.joined_ret x

/-- A divergent leaf imposes no obligations. -/
theorem joined_bot (B : Finset 𝔸) : Joined B (⊥ : Tree (thrSigF 𝔸 Fml S).R X) :=
  Proofs.joined_bot B

/-- One local obligation per reply, with a separate check for stopping. -/
theorem joined_node {B : Finset 𝔸} {α : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X} :
    Joined B (Tree.node α κ) ↔ (α.1 = .inr .stop → B = ∅) ∧ ∀ r, Joined (pending B α r) (κ r) :=
  Proofs.joined_node

/-- A return reached by the first tree discharges its pending joins. -/
theorem joined_bind {B : Finset 𝔸} {w : Tree (thrSigF 𝔸 Fml S).R X}
    {k : X → Tree (thrSigF 𝔸 Fml S).R Y} (hw : Joined B w) (hk : ∀ x, Joined ∅ (k x)) :
    Joined B (Tree.bind w k) :=
  Proofs.joined_bind hw hk

/-- Joined branches compose over any finite number of backedges. -/
theorem joined_rounds {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    (h : ∀ x, Joined ∅ (c x)) (m : ℕ) (x : X) : Joined ∅ (Tree.rounds c m x) :=
  Proofs.joined_rounds h m x

/-- The tree condition is closed under unrestricted feedback. -/
theorem joined_dagger {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    (h : ∀ x, Joined ∅ (c x)) (x : X) : Joined ∅ (Tree.dagger c x) :=
  Proofs.joined_dagger h x

variable {W : Type u}
variable [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)} {t s : 𝔸} {σ σ' : Cfg 𝔸 S W Fml X}

variable {E : Env 𝔸 W Fml X} {D U : Finset 𝔸} {T : Tbl 𝔸 W Fml} {w : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml} {o : Option Fml} {q z : E.Q}

/-- When the root has returned, no thread of this pool is still live.
Arbitrary fitting environment moves may interleave with its steps. -/
theorem joined_out (hw : Joined ∅ w) (fit : Fits sem (Cfg.one T t w p o) (E.part q))
    (r : (sys M sem E).Reach (D, Cfg.one T t w p o, q) (U, σ, z)) (out : t ∈ σ.out.dom) :
    σ.pool.dom = ∅ :=
  Proofs.joined_out hw fit r out

variable [∀ k, Nominal 𝔸 (S.Arg k)] {A A' : Type u} [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {J : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {τ : A → A'}

/-- A structural check independent of the projection, invariant,
observer, and number of rounds. -/
theorem checkpoints_of_joined (h : ∀ a, Joined ∅ (c a)) : Checkpoints M sem J sd c τ :=
  Proofs.checkpoints_of_joined h

end SSA.Pool.UniformSwap
