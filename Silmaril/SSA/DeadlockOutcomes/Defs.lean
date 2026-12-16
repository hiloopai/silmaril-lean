module

public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms

/-!
# Deadlock-sensitive outcomes for Neel Krishnaswami's *SSA v2*

This extension develops decision 30 of `notes/lab-assertions-fork.md` §9.
The scheduler, pool and nominal result type are Krishnaswami's.
See `NOTICES/KrishnaswamiSSA` for attribution and the pinned revision.
-/

@[expose] public section

universe u

namespace SSA.DeadlockOutcomes

open Nom SepAlg
open scoped Pointwise

/-- Each constructor records a possible run. Different runs can witness different constructors. -/
inductive Outcome (R : Type u)
  | exit (result : R)
  | diverge
  | deadlock
  | fault

variable {R : Type u}

/-- The two tags in the original nonfaulting outcome set. -/
def embed : Option R → Outcome R
  | some r => .exit r
  | none => .diverge

open Classical in
/-- A possible fault masks all observations in the original semantics. -/
noncomputable def legacy (O : Set (Outcome R)) : Option (Set (Option R)) :=
  if .fault ∈ O then none else some (embed ⁻¹' O)

/-- An alternative to inclusion. Adding possible deadlock lowers an observation set,
while adding any other outcome raises it. -/
def Below (O O' : Set (Outcome R)) : Prop :=
  (∀ a ∈ O, a ≠ .deadlock → a ∈ O') ∧ (.deadlock ∈ O' → .deadlock ∈ O)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]

/-- Runs of a tree, including those of the scheduler when the machine is `M.withSched`. -/
def outcomes (M : Machine 𝔸 S W) (c : Tree S.R X) (w : W) :
    Set (Outcome (Res 𝔸 (X × W))) := {a | match a with
  | .exit r => M.ExitsTo c w r
  | .diverge => M.Diverges c w
  | .deadlock => M.Blocked c w
  | .fault => M.Faults c w}

/-- Observations computed directly from Krishnaswami's interleaving pool. -/
def pool (M : Machine 𝔸 S W) (σ : St 𝔸 S X) (w : W) :
    Set (Outcome (Res 𝔸 (X × W))) := {a | match a with
  | .exit r => ∃ B x w', M.PoolExits σ w B x w' ∧ r = Res.mk B (x, w')
  | .diverge => M.PoolDiverges σ w
  | .deadlock => M.PoolDeadlocks σ w
  | .fault => M.PoolFaults σ w}

/-- The framed postcondition of a total triple. The result may need a new representative. -/
def framed (Q : Set (X × W)) (g : W) : Set (Outcome (Res 𝔸 (X × W))) :=
  {a | ∃ B x h w, a = .exit (Res.mk B (x, w)) ∧
    Disjoint B (supp g) ∧ Avoids B Q ∧ Join h g w ∧ (x, h) ∈ Q}

/-- Prepending a step binds its private names in an exit. -/
noncomputable def restrict (B : Finset 𝔸) :
    Outcome (Res 𝔸 (X × W)) → Outcome (Res 𝔸 (X × W))
  | .exit r => .exit (Res.nu B r)
  | .diverge => .diverge
  | .deadlock => .deadlock
  | .fault => .fault

/-- Immediate observations before any pool step. An infinite path need never
have an immediate observation. -/
def here (M : Machine 𝔸 S W) (σ : St 𝔸 S X) (w : W) :
    Set (Outcome (Res 𝔸 (X × W))) := {a | match a with
  | .exit r => ∃ x, σ.Done x ∧ r = Res.mk ∅ (x, w)
  | .diverge => ∃ i, σ.tree i = some ⊥
  | .deadlock => M.PoolStuck σ w
  | .fault => M.PoolFault σ w}

end SSA.DeadlockOutcomes
