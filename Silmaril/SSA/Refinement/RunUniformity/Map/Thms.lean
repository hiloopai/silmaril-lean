module

public import Silmaril.SSA.Refinement.RunUniformity.Map.Defs
public import Silmaril.SSA.Refinement.UniformSwap.Feedback.Thms
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Map

/-!
# Replacing a conversion equivalent on runs to a map of states

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunUniformity

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

section

variable {h : A → Tree (thrSigF 𝔸 Fml S).R A'} (H : UnifHypRev M sem J J' sd c c' τ)
  (impl : Represents M sem J J' sd h τ)
  {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
  (hd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
  (hx : (a, p) ∈ J D)

include H impl hd ha hx

/-- Replace the initial conversion before running the entire target loop. -/
theorem initial_map :
    EquivRet M sem D (Tree.bind (h a) (Tree.dagger c')) (Tree.dagger c' (τ a)) p :=
  Proofs.initial_map H impl hd ha hx

/-- The simulation premise on runs is equivalent to the pure square
when the conversion represents the map at every admitted part. -/
theorem round_map :
    EquivRet M sem D (Tree.bind (c a) (Machine.hat h)) (Tree.bind (h a) c') p ↔
      EquivRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p :=
  Proofs.round_map H impl hd ha hx

end

variable {J₀ : Set (A × Part 𝔸 W Fml)} {h : A → Tree (thrSigF 𝔸 Fml S).R A'}
  (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
  (stable : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
  (impl : Represents M sem (Machine.namesPost J₀) J' sd h τ)
  (square : ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ Machine.namesPost J₀ D → EquivRet M sem D (Tree.bind (c a) (Machine.hat h)) (Tree.bind (h a) c') p)

include H stable impl square

/-- The exact remaining condition for the map case of fix-sim uses
only the source loop and the names lost by the function. -/
theorem sim_map_iff :
    (∀ x p, (x, p) ∈ J₀ → ∀ D : Finset 𝔸, sd ∪ supp x ∪ supp p ⊆ D →
      EquivRet M sem D (Tree.dagger c x) (Tree.bind (h x) (Tree.dagger c')) p) ↔
    UniformSwap.NoIsolation M sem J₀ sd c τ :=
  Proofs.sim_map_iff H stable impl square

/-- Case (a) of the ghost note with the name guard of run uniformity.
The conversion need not be syntactically pure. -/
theorem sim_map (keep : KeepsNames sd J₀ τ) {x : A} {p : Part 𝔸 W Fml} (mem : (x, p) ∈ J₀)
    {D : Finset 𝔸} (names : sd ∪ supp x ∪ supp p ⊆ D) :
    EquivRet M sem D (Tree.dagger c x) (Tree.bind (h x) (Tree.dagger c')) p :=
  Proofs.sim_map H stable impl square keep mem names

end SSA.Pool.RunUniformity
