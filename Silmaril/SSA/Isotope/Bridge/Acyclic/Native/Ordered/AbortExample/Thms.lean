module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.AbortExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.AbortExample.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.AbortExample

/-! # Regression: a request with an empty reply, then unreachable code

Written structured λSSA at the `halt_h : () → empty` signature
(`AbortExample.Defs`):

- **`codeT_codeU`**: `join z = halt_h(w) in br s_m(a)` (unreachable `s_m(a)`
  after the empty reply `z`) and `br (abort (halt_h(w)))` replay natively both
  ways. The steps are native initiality at the empty-typed block parameter
  `z` (any two continuations are equal), and native empty sequencing
  (`PureReplayEqv.abort_seq`: `abort a = let x = a in abort x`, by the native
  seed `ReturnStep.splitAbort`, sound in every model), lifted through the
  frame by structured congruences;
- `codeT_codeU_valid`: hence native ordered validity both ways;
- `codeU_label`: the `abort` congruence (`CodeLe.of_abort`) with the label law
  inside `abort`;
- **`codeT_codeTB_not`**: moving the observable request `s_m(a)` before the
  `abort` is not natively derivable, for any labels (soundness, and
  `PreTestKTreeAbortExample.t_tB_not` through `t_u`);
- `codeU_compile`, `codeTB_compile`: the compiled terms are
  `PreTestKTreeAbortExample.u` and `tB`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.AbortExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeAbortExample (htrg u tB)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Option Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := htrg) (a₀ := ()))
local notation "Valid" => Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => N)

theorem codeU_compile (l h : Lv) : (codeU l h).toLetCase.1 = u l h := codeU_compile_proof l h

theorem codeTB_compile (l m h : Lv) : (codeTB l m h).toLetCase.1 = tB l m h :=
  codeTB_compile_proof l m h

/-- **Unreachable code after an empty reply, natively.** -/
theorem codeT_codeU (l m h : Lv) :
    CodeLe (codeT l m h) (codeU l h) ∧ CodeLe (codeU l h) (codeT l m h) :=
  codeT_codeU_proof l m h

theorem codeT_codeU_valid (l m h : Lv) :
    Valid (codeT l m h).endpoint.typed (codeU l h).endpoint.typed ∧
      Valid (codeU l h).endpoint.typed (codeT l m h).endpoint.typed :=
  ⟨(codeT_codeU l m h).1.sound, (codeT_codeU l m h).2.sound⟩

theorem codeU_label (l : Lv) {h h' : Lv} (hh : h ≤ h') : CodeLe (codeU l h) (codeU l h') :=
  codeU_label_proof l hh

/-- **Moving the observable request before the `abort` is detected.** -/
theorem codeT_codeTB_not (l m h l' m' h' : Lv) : ¬ CodeLe (codeT l m h) (codeTB l' m' h') :=
  codeT_codeTB_not_proof l m h l' m' h'

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.AbortExample
