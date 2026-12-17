module

public import Silmaril.SSA.ScriptOffers.Defs
public import Silmaril.SSA.KrishnaswamiRenameRun.Thms
public import Silmaril.SSA.PoolScripts.Sequence.Thms
public import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.Proofs.SSA.ScriptOffers.Trace

/-! Extracting actual passes with recurrent marks and a D4 name bound. -/

public section

namespace SSA.ScriptOffers

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X Y : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [Nominal A Y]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F X} {s : Core A S W F X} {x : E.Q}
  {w : Script A W F X} {xs : ℕ → Core A S W F X} {q : ℕ → E.Q}

omit [Nominal A X] in
/-- Reach a boundary from any earlier boundary, retaining exact knowledge. -/
theorem Trace.reach (h : Trace M sem E w xs q) {i j : ℕ} (le : i ≤ j) :
    (sys M sem E).Reach ((xs i).withEnv (q i)) ((xs j).withEnv (q j)) :=
  Proofs.Trace.reach h le

omit [Nominal A X] in
/-- Record a run in the restricted system without dropping any unmarked
environment moves. Each post-move boundary satisfies the restriction. -/
theorem record {P : Whole S E → Prop} (h : ((sys M sem E).into P).Inf (s.withEnv x)) :
    ∃ w xs q, xs 0 = s ∧ q 0 = x ∧ Trace M sem E w xs q ∧
      ∀ i, P ((xs (i+1)).withEnv (q (i+1))) :=
  Proofs.record h

variable [∀ k, Nominal A (S.Arg k)] [MulAction (FinPerm A) E.Q]

/-- Krishnaswami's D4 restriction supplies one concrete infinite trace.
All knowledge at its boundaries lies in the initial names and the chosen set. -/
theorem record_within (he : M.Equivariant)
    (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hw : NomSepAlg.W1 A W) (k : Known E s.1 s.2 x) {U : Set A} (hu : U.Infinite)
    (h : (sys M sem E).Inf (s.withEnv x)) :
    ∃ w xs q, xs 0 = s ∧ q 0 = x ∧ Trace M sem E w xs q ∧
      ∀ i, (↑(xs i).1 : Set A) ⊆ ↑s.1 ∪ U :=
  Proofs.record_within he hf hw k hu h

end SSA.ScriptOffers
