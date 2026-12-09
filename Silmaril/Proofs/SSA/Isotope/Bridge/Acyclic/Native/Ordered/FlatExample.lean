module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Flat.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExitExample.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Thms

/-! # Proofs: a checked flat table with a reachable join and two equal-payload exits -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatExample

open Positional.Capture (Table Scope)
open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig exitT exitS exitTy dExitT dExitS)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig trun testModel_test kctx_iff_runs)
open MultiExitExample (exits twoExit swapExit)

set_option backward.isDefEq.respectTransparency false

theorem checked_proof (l : Lv) (sw : Bool) : (table l sw).check = true := by
  cases l <;> cases sw <;> cbv

theorem compile_joinT {l : Lv} {m : Nat} {γ : BoundCtx (Ty Unit) m} (s : Scope Δa γ) :
    (table l false).compileAt (checked_proof l false) 3 s =
      .case (s.operand packet) (.br (i := 0) rfl ⟨.bv 0, .bv⟩) (.br (i := 1) rfl ⟨.bv 0, .bv⟩) := by
  rw [Table.compileAt.eq_def]
  rfl

theorem compile_joinS {l : Lv} {m : Nat} {γ : BoundCtx (Ty Unit) m} (s : Scope Δa γ) :
    (table l true).compileAt (checked_proof l true) 3 s =
      .case (s.operand packet) (.br (i := 1) rfl ⟨.bv 0, .bv⟩) (.br (i := 0) rfl ⟨.bv 0, .bv⟩) := by
  rw [Table.compileAt.eq_def]
  rfl

theorem compile_left {l : Lv} {sw : Bool} {m : Nat} {γ : BoundCtx (Ty Unit) m} (s : Scope Δa γ) :
    (table l sw).compileAt (checked_proof l sw) 1 s =
      .join (.br (s.operand (leftArm l))) ((table l sw).compileAt (checked_proof l sw) 3 (.skip s .unit)) := by
  rw [Table.compileAt.eq_def]
  rfl

theorem compile_right {l : Lv} {sw : Bool} {m : Nat} {γ : BoundCtx (Ty Unit) m} (s : Scope Δa γ) :
    (table l sw).compileAt (checked_proof l sw) 2 s =
      .join (.br (s.operand rightArm)) ((table l sw).compileAt (checked_proof l sw) 3 (.skip s .unit)) := by
  rw [Table.compileAt.eq_def]
  rfl

theorem compile_classify {l : Lv} {sw : Bool} {m : Nat} {γ : BoundCtx (Ty Unit) m} (s : Scope Δa γ) :
    (table l sw).compileAt (checked_proof l sw) 0 s =
      .case (s.operand classify) ((table l sw).compileAt (checked_proof l sw) 1 (.skip s N))
        ((table l sw).compileAt (checked_proof l sw) 2 (.skip s N)) := by
  rw [Table.compileAt.eq_def]
  rfl

/-- The checked compiler emits `flatTerm`. -/
theorem term_proof (l : Lv) (sw : Bool) :
    ((table l sw).toLetCase (checked_proof l sw) 0 entryArg).1 = flatTerm l sw := by
  unfold Table.toLetCase Table.toFiniteExit
  cases sw
  · rw [compile_classify, compile_left, compile_right, compile_joinT]
    rfl
  · rw [compile_classify, compile_left, compile_right, compile_joinS]
    rfl

theorem written_term_proof (l : Lv) (sw : Bool) : (written l sw).encode.toLetCase.1 = writtenTerm l sw := by
  cases sw <;> rfl

/-- **The flat table has the runs of the structured two-exit code** in every
test model, at every valuation. -/
theorem run_proof (l : Lv) (sw : Bool) (δ) (ρ) : trun δ (dFlat l sw) ρ = trun δ (dWritten l sw) ρ := by
  cases sw <;>
    simp only [trun, dFlat, Derivation.denote, LawfulMonad.pure_bind, LawfulMonad.bind_assoc] <;>
    rfl

/-- Native ordered replay between two flat tables is native ordered replay
between their structured counterparts: both are inclusion of the same runs. -/
theorem exitLe_iff_written_proof (l l' : Lv) (sw sw' : Bool) :
    ExitLe Δa exits ((table l sw).toSSA 0 entryArg) ((table l' sw').toSSA 0 entryArg) ↔
      ExitLe Δa exits (written l sw).toSSA (written l' sw').toSSA := by
  have h1 := Table.exitLe_iff_refine (table l sw) (table l' sw') (checked_proof l sw) (checked_proof l' sw') 0
    entryArg 0 entryArg
  rw [term_proof, term_proof] at h1
  have h2 := FiniteExit.exitLe_iff_refine (written l sw) (written l' sw')
  rw [written_term_proof, written_term_proof] at h2
  have runs : (∀ δ ρ, Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (trun δ (dFlat l sw) ρ) ⊆
      Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (trun δ (dFlat l' sw') ρ)) ↔
      ∀ δ ρ, Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (trun δ (dWritten l sw) ρ) ⊆
        Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (trun δ (dWritten l' sw') ρ) := by
    simp only [run_proof]
  exact h1.trans ((kctx_iff_runs (dFlat l sw) (dFlat l' sw')).trans
    (runs.trans ((kctx_iff_runs (dWritten l sw) (dWritten l' sw')).symm.trans h2.symm)))

/-- The positive label step, natively: one operand step in the left arm of the
packed structured encoding, carried back to the original flat regions by the
native flat replay. -/
theorem native_proof {l l' : Lv} (h : l ≤ l') :
    ExitLe Δa exits ((table l false).toSSA 0 entryArg) ((table l' false).toSSA 0 entryArg) := by
  refine Table.exitLe_of_codeLe (table l false) (table l' false) (checked_proof l false)
    (checked_proof l' false) 0 entryArg 0 entryArg ?_
  unfold Table.toFiniteExit
  rw [compile_classify, compile_left, compile_right, compile_joinT, compile_classify, compile_left,
    compile_right, compile_joinT]
  exact CodeLe.join (.refl _) (CodeLe.case (.refl _) (CodeLe.join (CodeLe.br (.inl (.label _ h))) (.refl _))
    (.refl _))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatExample
