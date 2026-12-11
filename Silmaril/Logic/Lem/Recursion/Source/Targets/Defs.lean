module

public import Silmaril.Logic.Lem.Recursion.Source
public import Silmaril.Logic.Lem.Development.Recursive.Source
public import Silmaril.Logic.Lem.Recursion.NatMatch.Targets
public import Silmaril.Logic.Lem.Recursion.Iteration.Targets
public import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Targets
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
public import Silmaril.Logic.Lem.Recursion.Targets.Thms
public import Silmaril.Logic.Lem.ToHOL.Recursive.Thms

/-! # Model witnesses for equations of a source declaration -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core
open Elaboration (Scope World)
open HOL4.FromLem (Library Link Agrees)

/-- Simultaneous realization at arbitrary carriers and old imports. -/
def GroupTargets {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}
    (g : Group F S) (N : Model (F.sum S.fragment)) : Prop :=
  (∀ e ∈ ToHOL.Recursive.equations g, ToHOL.family.holds ⟨I, N.sum builtinModel⟩ e) ∧
  (∀ e ∈ g.isabelleEquations, e.holds (ToIsabelle.expand ⟨I, N.sum builtinModel⟩)) ∧
  ∀ (O : HOL4.TypeOps) (H : HOL4.Signature O) (B : Library O) (L : Link B (target F S) H),
    B.Separated → Function.Injective L.name →
    ∃ A : HOL4.Model H, HOL4.FromLem.Standard B A.families ∧ Agrees L (N.sum builtinModel) A ∧
      ∀ e ∈ g.hol4Equations L, (HOL4.room H).Sat (.mk A) e

/-- Keep the original source bindings, their order within each function
and the designated interpretation. HOL4 needs a separated type library
and distinct names for the constants of the enlarged fragment. -/
def GroupRealized (s : Scope) (bs : List Binding) (after : Elaboration.Frame) : Prop :=
  ∃ (w : World) (env : Scope) (ps : List String) (h : Header w env bs ps) (g : Group w.frag h.sig),
    Standard w.frame ∧ Inputs w s bs h ∧
    (∀ i, Rows h (h.bindings i) (g.rules i)) ∧
    letI := w.types
    ∃ N : Model (w.frag.sum h.sig.fragment),
      after = h.interpreted N ∧ N.reduct Hom.left = w.runtime ∧ GroupTargets g N

/-- A checked tail call, with the original curried equation in the
unique least expansion and its three target interpretations. -/
def RankedRealizedAt (w : World) (s : Scope) (bs : List Binding) (after : Elaboration.Frame) : Prop :=
  letI := w.types
  ∃ (b : Binding) (o : Ranked.Origin w s b) (total : ∀ δ, o.arms.group.Total w.runtime δ),
    let N := o.arms.group.extend w.runtime total
    bs = [b] ∧ after = o.output N ∧ o.arms.Equations N ∧ GroupTargets o.arms.group N

/-- The same source declaration, with witnesses in all three targets.
List folds retain their portable Core body. -/
def Realized (s : Scope) (bs : List Binding) (after : Elaboration.Frame) : Prop :=
  GroupRealized s bs after ∨ Spine.Realized s bs after ∨ (∃ w, Spine.Ordered.RealizedAt w s bs after) ∨
    (∃ w, RankedRealizedAt w s bs after) ∨ (∃ w, NatMatch.RealizedAt w s bs after) ∨
    (∃ w, Signed.RealizedAt w s bs after) ∨ (∃ w, Ranked.Accumulator.RealizedAt w s bs after) ∨
    ∃ w, Iteration.RealizedAt w s bs after

end Silmaril.Logic.Lem.Recursion.Source
