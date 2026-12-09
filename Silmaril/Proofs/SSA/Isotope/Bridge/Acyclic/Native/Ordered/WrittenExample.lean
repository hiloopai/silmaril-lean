module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.WrittenExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Example.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Thms

/-! # Proofs: a written CFG whose layout differs from the reified rendering -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.WrittenExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (t tA dt t_iff t_tA_not)
open OrderedExample (codeT codeT_compile)

set_option backward.isDefEq.respectTransparency false

theorem codeW_compile_proof (l m : Lv) : (codeW l m).toLetCase.1 = t l m := rfl

theorem codeWA_compile_proof (l m : Lv) : (codeWA l m).toLetCase.1 = tA l m := rfl

theorem codeW_layout_proof (l m : Lv) :
    (codeW l m).guardedSSA 0 ≠ (Code.ofLetCase (codeW l m).toLetCase.2).guardedSSA 0 := by
  intro h
  cases h

theorem codeW_codeLe_iff_proof (l l' m m' : Lv) :
    CodeLe (codeW l m) (codeW l' m') ↔ l ≤ l' ∧ m ≤ m' := by
  rw [CodeLe.iff_refine, codeW_compile_proof, codeW_compile_proof]
  exact t_iff l l' m m'

theorem codeW_codeT_iff_proof (l l' m m' : Lv) :
    CodeLe (codeW l m) (codeT l' m') ↔ l ≤ l' ∧ m ≤ m' := by
  rw [CodeLe.iff_refine, codeW_compile_proof, codeT_compile]
  exact t_iff l l' m m'

theorem codeT_codeW_iff_proof (l l' m m' : Lv) :
    CodeLe (codeT l m) (codeW l' m') ↔ l ≤ l' ∧ m ≤ m' := by
  rw [CodeLe.iff_refine, codeT_compile, codeW_compile_proof]
  exact t_iff l l' m m'

theorem codeW_codeWA_not_proof (l m l' m' : Lv) : ¬ CodeLe (codeW l m) (codeWA l' m') := by
  rw [CodeLe.iff_refine, codeW_compile_proof, codeWA_compile_proof]
  exact t_tA_not l l' m m'

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.WrittenExample
