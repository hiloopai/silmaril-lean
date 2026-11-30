module

public import Silmaril.Logic.Arithmetic.Institution.Thms
public import Silmaril.Logic.Inst.Graph.Defs
public import Silmaril.Logic.Institution.Hets.DevGraph

@[expose] public section

namespace Silmaril.Logic.Arithmetic.Institution

open CategoryTheory Silmaril.Inst
open Silmaril.Logic.Institution (DevGraph IndexedCoInst)

inductive LogicNode where
  | presburger | arithmetic | secondOrder

/-- The additive, native arithmetic, and full second-order institutions in the standard models. -/
def logicInst : LogicNode → Institution₀
  | .presburger => Buchi.presburger
  | .arithmetic => natInst
  | .secondOrder => fullStandardInst

/-- The two checked comorphisms give a path from UFOL additive syntax to full SOA. -/
def graphSpec : GraphSpec logicInst where
  comors := [⟨.presburger, .arithmetic, presburgerToNat⟩,
    ⟨.arithmetic, .secondOrder, natToFullStandard⟩]

abbrev logicGraph : LogicGraph₀ := graphSpec.toLogicGraph

/-- The composite of the additive inclusion and the PA compiler's sentence translation. -/
def additivePath : Quiver.Path (V := logicGraph.Idx) LogicNode.presburger LogicNode.secondOrder :=
  (Quiver.Path.nil.cons (graphSpec.arrow ⟨0, by decide⟩)).cons (graphSpec.arrow ⟨1, by decide⟩)

/-- The arithmetic-to-SOA edge lifted into the Grothendieck signature category. -/
def compileLink : logicGraph.sigOf LogicNode.arithmetic signature ⟶
    logicGraph.sigOf LogicNode.secondOrder signature :=
  IndexedCoInst.lift logicGraph.indexed (logicGraph.pathHom (Quiver.Path.nil.cons (graphSpec.arrow ⟨1, by decide⟩)))
    signature

inductive TheoryNode where
  | arithmetic | secondOrder

/-- A heterogeneous development with local arithmetic assumptions and one global link
importing them by the actual compiler into the full standard SOA node. -/
def development (Γ : Context 0) : DevGraph logicGraph.flatInst.I where
  Node := TheoryNode
  sig
    | .arithmetic => logicGraph.sigOf LogicNode.arithmetic signature
    | .secondOrder => logicGraph.sigOf LogicNode.secondOrder signature
  axioms
    | .arithmetic => {φ | φ ∈ Γ}
    | .secondOrder => ∅
  globalDef
    | .arithmetic, .secondOrder => {compileLink}
    | _, _ => ∅
  localDef _ _ := ∅
  hidingDef _ _ := ∅
  wf := by
    let rank : TheoryNode → ℕ
      | .arithmetic => 0
      | .secondOrder => 1
    refine (measure rank).wf.mono ?_
    intro a b h
    change rank a < rank b
    cases a <;> cases b
    · simp at h
    · decide
    · simp at h
    · simp at h

end Silmaril.Logic.Arithmetic.Institution
