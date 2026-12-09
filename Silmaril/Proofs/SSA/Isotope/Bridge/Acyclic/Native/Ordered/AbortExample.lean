module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.AbortExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.AbortExample.Thms

/-! # Proofs: written λSSA with a request whose reply type is empty -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.AbortExample

open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeAbortExample
  (Sig s halt Γ5 t u tB t_u t_tB_not)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff)
open Region.Paper (Extension.Eqv)

set_option backward.isDefEq.respectTransparency false

/-- Close a concrete typing goal by its syntax-directed constructors. -/
local macro "tyck" : tactic => `(tactic| repeat (first | rfl | constructor))

theorem codeU_compile_proof (l h : Lv) : (codeU l h).toLetCase.1 = u l h := rfl

theorem codeTB_compile_proof (l m h : Lv) : (codeTB l m h).toLetCase.1 = tB l m h := rfl

/-- After the empty reply `z`, any two continuations are natively equal: the
native initiality rule at the empty-typed value `z`. -/
theorem unreachable_replay (m : Lv) :
    PureReplayEqv TEff.pure (Γ5.snoc .empty).toList
      ((Code.br ⟨_, .op (f := s m) (.bv (ι := 5))⟩ : Code Sig (Γ5.snoc .empty) N).guardedSSA 0)
      ((Code.br ⟨_, .abort (C := N) (.bv (ι := 0))⟩ : Code Sig (Γ5.snoc .empty) N).guardedSSA 0) [N] := by
  change PureReplayEqv TEff.pure (Γ5.snoc .empty).toList
    (.let₁ (.op (s m) (.var 5)) (.br 0 (.var 0))) (.let₁ (.abort (.var 0)) (.br 0 (.var 0))) [N]
  exact .paper (.cfgEta (.native (.initial (a := .var 0) (.var rfl) (by tyck) (by tyck))))

/-- The aborting branch, both ways: empty sequencing and initiality. -/
theorem branch_codeLe (m h : Lv) :
    CodeLe (.join (.br ⟨_, .op (f := halt h) (.bv (ι := 1))⟩) (.br ⟨_, .op (f := s m) (.bv (ι := 5))⟩) :
        Code Sig Γ5 N) (.br ⟨_, .abort (C := N) (.op (f := halt h) (.bv (ι := 1)))⟩) ∧
      CodeLe (.br ⟨_, .abort (C := N) (.op (f := halt h) (.bv (ι := 1)))⟩ : Code Sig Γ5 N)
        (.join (.br ⟨_, .op (f := halt h) (.bv (ι := 1))⟩) (.br ⟨_, .op (f := s m) (.bv (ι := 5))⟩)) := by
  have seq := PureReplayEqv.abort_seq (D := N) (Derivation.op (f := halt h) (Derivation.bv (β := Γ5) (ι := 1)))
  exact ⟨(CodeLe.join (.refl _) (.replay (unreachable_replay m))).trans (.replay seq.symm),
    (CodeLe.replay seq).trans (CodeLe.join (.refl _) (.replay (unreachable_replay m).symm))⟩

/-- Lift the aborting branch through the frame. -/
theorem frame_codeLe (l : Lv) {B B' : Code Sig Γ5 N} (hB : CodeLe B B') :
    CodeLe (frame l B) (frame l B') :=
  .case (.refl _) (.let₂ (.refl _) (.case (.refl _) hB (.refl _))) (.refl _)

theorem codeT_codeU_proof (l m h : Lv) :
    CodeLe (codeT l m h) (codeU l h) ∧ CodeLe (codeU l h) (codeT l m h) :=
  ⟨frame_codeLe l (branch_codeLe m h).1, frame_codeLe l (branch_codeLe m h).2⟩

/-- The `abort` congruence: the label law inside `abort`. -/
theorem codeU_label_proof (l : Lv) {h h' : Lv} (hh : h ≤ h') : CodeLe (codeU l h) (codeU l h') :=
  frame_codeLe l (CodeLe.of_abort (D := N) (.op (f := halt h) (.bv (β := Γ5) (ι := 1)))
    (.op (f := halt h') (.bv (β := Γ5) (ι := 1))) (CodeLe.of_label hh _ _))

theorem codeT_codeTB_not_proof (l m h l' m' h' : Lv) : ¬ CodeLe (codeT l m h) (codeTB l' m' h') := by
  intro hle
  have hr := ((codeT_codeU_proof l m h).2.trans hle).refine
  rw [codeU_compile_proof, codeTB_compile_proof] at hr
  exact t_tB_not l m h l' m' h' ((t_u l m h).1.trans hr)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.AbortExample
