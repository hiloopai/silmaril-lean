module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatReachExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatReach.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExitExample.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Thms

/-! # Proofs: a reachable-ranked flat table with a join, a `let` row and a dead cycle -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatReachExample

open FlatLetCase
open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig trun kctx_iff_runs)
open MultiExitExample (exits)
open FlatExample (written writtenTerm dWritten)

set_option backward.isDefEq.respectTransparency false

theorem checked_proof (l : Lv) (sw : Bool) : entryCheck (graph l sw) = true := by
  cases l <;> cases sw <;> decide

theorem global_rejects_proof (l : Lv) (sw : Bool) : Positional.Rank.check (localTargets (graph l sw)) = false := by
  cases l <;> cases sw <;> decide

theorem ranked (l : Lv) (sw : Bool) (j : Fin 3) :
    ((ranks (graph l sw)).get (j.castLE (by omega))).isSome = true := by
  cases l <;> cases sw <;> revert j <;> decide

theorem row_zero (l : Lv) (sw : Bool) (h) :
    (compileRankedAt (witness l sw) 0 h).toLetCase.1 = joinTerm sw := by
  rw [compileRankedAt.eq_def]
  cases sw <;> rfl

theorem row_one (l : Lv) (sw : Bool) (h) :
    (compileRankedAt (witness l sw) 1 h).toLetCase.1 =
      .let₁ (.op (TSig.eprim false l : Sig) (.bv 1)) (.let₁ (.inl (.bv 0)) (.let₁ (.bv 0) (joinTerm sw))) := by
  have e : (compileRankedAt (witness l sw) 1 h).toLetCase.1 =
      .let₁ (.op (TSig.eprim false l : Sig) (.bv 1)) (.let₁ (.inl (.bv 0)) (.let₁ (.bv 0)
        ((compileRankedAt (witness l sw) 0 (ranked l sw 0)).toLetCase.1.rename
          (Fin.cases 0 (fun j => j.succ.succ.succ.succ))))) := by
    rw [compileRankedAt.eq_def]
    rfl
  rw [e, row_zero]
  cases sw <;> rfl

theorem row_two (l : Lv) (sw : Bool) (h) :
    (compileRankedAt (witness l sw) 2 h).toLetCase.1 =
      .let₁ (.inr (.bv 1)) (.let₁ (.bv 0) (joinTerm sw)) := by
  have e : (compileRankedAt (witness l sw) 2 h).toLetCase.1 =
      .let₁ (.inr (.bv 1)) (.let₁ (.bv 0)
        ((compileRankedAt (witness l sw) 0 (ranked l sw 0)).toLetCase.1.rename
          (Fin.cases 0 (fun j => j.succ.succ.succ)))) := by
    rw [compileRankedAt.eq_def]
    rfl
  rw [e, row_zero]
  cases sw <;> rfl

/-- The reachable compiler emits `flatTerm`. -/
theorem term_proof (l : Lv) (sw : Bool) :
    (compileReachable (witness l sw) (checked_proof l sw)).toLetCase.1 = flatTerm l sw := by
  have e : (compileReachable (witness l sw) (checked_proof l sw)).toLetCase.1 =
      .case (.op TSig.test (.bv 0))
        (.let₁ (.bv 0) ((compileRankedAt (witness l sw) 1 (ranked l sw 1)).toLetCase.1.rename
          (Fin.cases 0 (fun j => j.succ.succ))))
        (.let₁ (.bv 0) ((compileRankedAt (witness l sw) 2 (ranked l sw 2)).toLetCase.1.rename
          (Fin.cases 0 (fun j => j.succ.succ)))) := rfl
  rw [e, row_one, row_two]
  cases sw <;> rfl

/-- The flat table has the runs of the structured two-exit code. -/
theorem run_proof (l : Lv) (sw : Bool) (δ) (ρ) : trun δ (dFlat l sw) ρ = trun δ (dWritten l sw) ρ := by
  cases sw <;>
    simp only [trun, dFlat, Derivation.denote, LawfulMonad.pure_bind, LawfulMonad.bind_assoc] <;>
    rfl

theorem written_term (l : Lv) (sw : Bool) : (written l sw).encode.toLetCase.1 = writtenTerm l sw := by
  cases sw <;> rfl

/-- Native ordered replay between two such flat tables is native ordered
replay between the structured two-exit codes: both are inclusion of the same
runs. -/
theorem exitLe_iff_written_proof (l l' : Lv) (sw sw' : Bool) :
    ExitLe Δa exits (graph l sw).erase (graph l' sw').erase ↔
      ExitLe Δa exits (written l sw).toSSA (written l' sw').toSSA := by
  have h1 := FlatLetCase.exitLe_iff_refine (witness l sw) (checked_proof l sw)  (witness l' sw') (checked_proof l' sw')
  rw [term_proof, term_proof] at h1
  have h2 := FiniteExit.exitLe_iff_refine (written l sw) (written l' sw')
  rw [written_term, written_term] at h2
  have runs : (∀ δ ρ, Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (trun δ (dFlat l sw) ρ) ⊆
      Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (trun δ (dFlat l' sw') ρ)) ↔
      ∀ δ ρ, Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (trun δ (dWritten l sw) ρ) ⊆
        Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (trun δ (dWritten l' sw') ρ) := by
    simp only [run_proof]
  exact h1.trans ((kctx_iff_runs (dFlat l sw) (dFlat l' sw')).trans
    (runs.trans ((kctx_iff_runs (dWritten l sw) (dWritten l' sw')).symm.trans h2.symm)))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatReachExample
