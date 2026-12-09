module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Institution.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExitExample.Defs
public import Silmaril.SSA.Isotope.Institution.Ordered.Thms

/-! # Two-exit sentences and a label reindexing in the ordered institution

At the signature of `PreTestKTreeReqExample` (`tsig`), with the written
two-exit code of `MultiExitExample` (two exits of payload type `()`):
- `liveSentence l l'`: `twoExit l ⊑ twoExit l'`; `swapSentence l l'`:
  `twoExit l ⊑ swapExit l'`;
- `packedEntails a b`: entailment of the packed LetCase sentence `a ⊑ b` in
  the LetCase refinement institution;
- `raise`: the nonidentity, order-preserving request-label reindexing that
  sends every label to `hi` (`labelHom`).
-/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa rtrg)
open LambdaSSA.Acyclic.Native.MultiExitExample (exitTypes exits twoExit swapExit)

/-- The test signature of the example, as a signature-category object. -/
abbrev sig : InstrSig (Ty Unit) LetCase.Structural.Finite.Stop.PureAtom.PreTest.TEff :=
  tsig Unit (fun _ => N) (fun _ => .atom ()) Bool (fun _ => Lv) (fun _ => N) rtrg ()

/-- The two-exit index: input `a`, exits `[(), ()]`. -/
abbrev index : NativeIndex (Ty Unit) := ⟨1, Δa, 2, exitTypes⟩

/-- `twoExit l ⊑ twoExit l'`. -/
abbrev liveSentence (l l' : Lv) : ExitInequality sig := ⟨index, twoExit l, twoExit l'⟩

/-- `twoExit l ⊑ swapExit l'`. -/
abbrev swapSentence (l l' : Lv) : ExitInequality sig := ⟨index, twoExit l, swapExit l'⟩

/-- Entailment, in the LetCase refinement institution over the example's
theory `caseTheory tTheory`, of a packed LetCase sentence `a ⊑ b` at the
two-exit index. -/
abbrev packedEntails
    (a b : LambdaSSA.Acyclic.Operand sig.Instr Δa (LambdaSSA.Region.packedExitType exits)) : Prop :=
  (Refinement.institution.obj (Refinement.casePSig sig.Instr (Ctx.nil : Ctx Empty (Ty Unit)))).Entails
    (Refinement.caseTheory LetCase.Structural.Finite.Stop.PureAtom.PreTest.TEff.pure
      (Ctx.nil : Ctx Empty (Ty Unit))
      (LetCase.Ordered.caseTheory (LetCase.Structural.Finite.Stop.PureAtom.PreTest.tTheory
        (G := Unit) (gsrc := fun _ => N) (gtrg := fun _ => .atom ()) (K := Bool) (P := fun _ => Lv)
        (src := fun _ => N) (trg := rtrg) (a₀ := ())))).sentences
    [⟨⟨1, Δa, LambdaSSA.Region.packedExitType exits⟩, (a, b)⟩]

/-- Send every request label to `hi`. -/
abbrev raise : sig ⟶ sig := labelHom (fun _ _ => Lv.hi)

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example
