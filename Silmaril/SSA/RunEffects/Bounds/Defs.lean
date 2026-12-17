module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.Refinement.NoFault.Rigidity.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms

/-!
# Effects on the order of runs

**Neel Krishnaswami**, *ssa-v2*, `notes/lab-assertions-fork.md`, decisions
66 and 71 at `82249052880d07eb4691bd2e97a2c4e9e61f5a89`.
Silmaril formalizes the proposal using his five observations, at a fixed part,
name reservation and stop post. See `docs/ssa/ssa-v2/run-effects.md`.
-/

@[expose] public section

namespace SSA.RunEffects

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

variable (M : Machine A S W) (sem : F → Set (Part A W F))
  (Sp : Finset A → Set (Part A W F)) (D : Finset A)
  (c : Tree (thrSigF A F S).R X) (p : Part A W F)

/-- A single return bounds the whole computation, or bottom does. -/
def Ro : Prop :=
  (∃ x : X, LeR M sem Sp D c (Tree.ret x) p) ∨ LeR M sem Sp D c ⊥ p

/-- Below a supported base tree with one outcome on every compatible
extension of the owned state. Divergence counts as an outcome. -/
def Det : Prop :=
  ∃ b : Tree S.R X, Supports (↑D : Set A) b ∧ M.Det b {p.1} ∧ LeR M sem Sp D c b.thrF p

/-- No named fitting observer can reach a joint deadlock. Fault freedom
is a separate obligation of the typing judgement. -/
abbrev Nb : Prop := NoFault.Avoids M sem {Observations.dead} Sp D c p

/-- Interpret the three existing effect tags at the same pool. -/
def Holds : Pred → Prop
  | .ro => Ro M sem Sp D c p
  | .det => Det M sem Sp D c p
  | .nb => Nb M sem Sp D c p

end SSA.RunEffects
