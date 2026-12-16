module

public import Silmaril.Logic.Hoare.Transport.Pullback
public import Silmaril.SSA.DeadlockOutcomes.Fair.Thms

/-!
# Typed Hoare logic for observations of Neel Krishnaswami's SSA pools

The scheduler may change which runs are admissible. Each model checks
every compatible frame and uses the original nominal exit predicate.
See `NOTICES/KrishnaswamiSSA` for the original development.
-/

@[expose] public section

namespace Silmaril.SSA.HoareTransport

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.DeadlockOutcomes
open Logic.Hoare.Typed

universe u

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A X]
  {C : Type*}

/-- The same observation interface for pool states and programs that
denote such states. Private names remain bound in the result. -/
abbrev Observations (A W X : Type u) [DecidableEq A] [Infinite A] [NomSepAlg A W]
    [Nominal A X] (C : Type*) := C → W → Set (Outcome (Res A (X × W)))

/-- Partial correctness allows deadlock and divergence. Total correctness
additionally forbids both and requires a nonempty observation set. -/
abbrev model (O : Observations A W X C) : Pointwise (Program.plain C) where
  State _ := W
  Post _ _ := Set (X × W)
  valid c Q h := ∀ g w, Join h g w →
    O c w ⊆ insert .deadlock (insert .diverge (framed Q g))
  ends c h := ∀ g w, Join h g w →
    (O c w).Nonempty ∧ .deadlock ∉ O c w ∧ .diverge ∉ O c w

abbrev logic (O : Observations A W X C) := (model O).logic

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- Unrestricted interleaving, including every blocked run. -/
abbrev unrestricted (M : Machine A S W) (X : Type u) [Nominal A X] :=
  logic (pool M (X := X))

/-- The existing weak or strong deadline handler. -/
abbrev scheduled (M : Machine A S W) (X : Type u) [Nominal A X] (m : FairPools.Mode) :=
  logic (fair M m (X := X))

end Silmaril.SSA.HoareTransport
