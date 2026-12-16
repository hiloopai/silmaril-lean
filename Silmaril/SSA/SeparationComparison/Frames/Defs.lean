module

public import Silmaril.SSA.MergeRuns.Thms
public import Silmaril.SSA.Krishnaswami.Par.Refine.Thms

/-! Labelled sequences for Neel Krishnaswami's *ssa-v2*, parallel §7.1 and
concurrent proofs (A3). New Silmaril constructions. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.SeparationComparison
open Nom

variable {A W : Type}

/-- A sequence of frames with a possible last frame. A transition records
exactly which names the environment makes and whether progress is marked. -/
def line (frame : ℕ → W) (event : ℕ → Option (Finset A × Bool)) : Env A W where
  Q := ℕ
  frame := frame
  move i N b j := j = i + 1 ∧ event i = some (N, b)

/-- A path through a particular environment. Only the prefix up to the first
missing event is reachable from index zero. -/
structure Branch (E : Env A W) where
  state : ℕ → E.Q
  event : ℕ → Option (Finset A × Bool)
  edge : ∀ i N b, event i = some (N, b) → E.move (state i) N b (state (i + 1))

/-- Replay one branch, retaining the position even if a state repeats. -/
def Branch.line {E : Env A W} (p : Branch E) : Env A W :=
  SeparationComparison.line (E.frame ∘ p.state) p.event

/-- A frame-preserving forward simulation which keeps both move labels. -/
structure Routes (E F : Env A W) (R : E.Q → F.Q → Prop) : Prop where
  frame : ∀ q t, R q t → E.frame q = F.frame t
  move : ∀ q t N b r, R q t → E.move q N b r → ∃ u, F.move t N b u ∧ R r u

variable [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {X : Type} [Nominal A X]

/-- The four observations of `Machine.RefAlong` at one environment and known set.
Reachable faults are separate. The thread's private names are bound at exits. -/
structure Includes (M : Machine A S W) (E : Env A W) (D : Finset A)
    (c d : Tree S.R X) (h : W) (q : E.Q) : Prop where
  exits : ∀ N r o, M.AExitsTo E D c h q N r o → M.AExitsTo E D d h q N r o
  covers : ∀ r, M.ACovers E D c h q r → M.ACovers E D d h q r
  divAt : ∀ r, M.ADivAt E D c h q r → M.ADivAt E D d h q r
  infs : M.AInfs E D c h q → M.AInfs E D d h q

end SSA.SeparationComparison
