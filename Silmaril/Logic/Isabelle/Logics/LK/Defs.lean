module

public import Silmaril.Logic.Isabelle.Logics.LK0.Presentation.Thms
public import Silmaril.Logic.Isabelle.Logics.LK.Calculus.Thms
public import Silmaril.Logic.Isabelle.Logics.LK0.Derivations.Thms

/-! # The Isabelle/LK axiom object and its unfolded institution -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK

open CategoryTheory
universe u

def axioms : Isabelle.Axioms := Ground.axioms system code
abbrev inst := Isabelle.family.{u}.obj axioms
abbrev sentence := LK0.sentence

def fromNative : Institution.Inst.CoHom (Ground.native.{u} system) inst.{u} :=
  Ground.fromNative system code

noncomputable def fragmentIso : Ground.native.{u} system ≅ Ground.fragment.{u} system code :=
  Ground.fragmentIso system code

noncomputable def firstOrderIso :
    Ground.concrete.{u} sat ≅ Ground.concreteFragment.{u} code locallySound :=
  Ground.concreteIso code locallySound

noncomputable def expand (m : LK0.Model) : ((rooms.{u} axioms).obj Ground.signature).Mod :=
  Ground.expand system code (Ground.theoryOf locallySound m)

namespace Boundary

/-- Two-element structures differing in the truth of a nullary predicate. -/
def model (b : Bool) : LK0.Model :=
  ⟨Bool, ⟨false⟩, fun _ _ => false, fun _ _ => b = true⟩

def p : LK0.Formula 0 := .rel 0 Fin.elim0

/-- If ⊢ P then ⊢ False. -/
def prem : Judgment := LK0.FirstOrder.seq [.seq ([], [p])] [] [.bot]

/-- P ⊢ False. -/
def concl : Judgment := LK0.FirstOrder.seq [] [p] [.bot]

/-- An invalid generalization of reflexivity where one occurrence of the
parameter has been captured. -/
def capture : Judgment := LK0.FirstOrder.seq (k := 1) [] [] [.all (.eq (.var 0) (.var 1))]

end Boundary

end Silmaril.Logic.Isabelle.Logics.LK
