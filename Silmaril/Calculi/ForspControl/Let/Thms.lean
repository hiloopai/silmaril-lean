module

public import Silmaril.Calculi.ForspControl.Let.Defs
public import Silmaril.Calculi.ForspControl.Thms
import Silmaril.Proofs.Calculi.ForspControl.Regions

/-!
# From native let-family judgments to Forsp runs

`locations` relates the named and positional source environments to places
in the read-only input. There is no restriction on the number of iterations.
-/

public section
namespace Silmaril.Calculi.ForspControl

open Silmaril.Isotope
open Silmaril.Isotope.Morphism

variable {α ν Φ W : Type} {n : Nat} {rel : Spec α Φ W} {instr : Instr α Φ W}
  {input : LambdaSSA.Semantics.Env α} {free : ν → Value α} {bound : Fin n → Value α}
  {vars : IterSSA.Vars ν n} {s t : W} {v : Value α}
  (H : Supports rel input instr) (locations : IterSSA.Vars.Relates free bound input vars)
include H locations

/-- Each native terminating loop yields a finite run of the same fixed code. -/
theorem letIter_sound {a : LetIter.LocallyNameless.Tm ν Φ n}
    (h : LetIter.Semantics.Eval instr free bound a s v t) :
    Returns rel (letIter a vars) s v t := by
  intro xs
  have run := Proofs.region_prefix H (IterSSA.compile_return_eval h locations 0) Proofs.initial xs
  exact (run.seq (Proofs.op H (Proofs.installed.prim .payload) rfl)).finish

theorem letCase_sound {a : LetCase.LocallyNameless.Tm ν Φ n}
    (h : LetCase.Semantics.Eval instr free bound a s v t) :
    Returns rel (letCase a vars) s v t :=
  letIter_sound H locations (CaseIter.embed_eval h)

theorem letSeq_sound {a : LetSeq.LocallyNameless.Tm ν Φ n}
    (h : LetSeq.Semantics.Eval instr free bound a s v t) :
    Returns rel (letSeq a vars) s v t :=
  letCase_sound H locations (SeqCase.embed_eval h)

end Silmaril.Calculi.ForspControl
