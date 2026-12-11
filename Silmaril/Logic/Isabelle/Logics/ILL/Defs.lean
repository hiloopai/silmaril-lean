module

public import Silmaril.Logic.Isabelle.Logics.Ground.Thms
public import Silmaril.Logic.Isabelle.Logics.ILL.Resources.Thms

/-! # The released Isabelle/ILL object and its resource-sound restriction -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ILL

open CategoryTheory
universe u

def axioms : Isabelle.Axioms := Ground.axioms system code
abbrev inst := Isabelle.family.{u}.obj axioms
abbrev sentence := Ground.sentence code

def fromNative : Institution.Inst.CoHom (Ground.native.{u} system) inst.{u} :=
  Ground.fromNative system code

noncomputable def fragmentIso : Ground.native.{u} system ≅ Ground.fragment.{u} system code :=
  Ground.fragmentIso system code

namespace Restricted

def axioms : Isabelle.Axioms := Ground.axioms restricted code
abbrev inst := Isabelle.family.{u}.obj axioms

def fromNative : Institution.Inst.CoHom (Ground.native.{u} restricted) inst.{u} :=
  Ground.fromNative restricted code

noncomputable def fragmentIso :
    Ground.native.{u} restricted ≅ Ground.fragment.{u} restricted code :=
  Ground.fragmentIso restricted code

noncomputable def resourceIso :
    Ground.concrete.{u} sat ≅ Ground.concreteFragment.{u} code locallySound :=
  Ground.concreteIso code locallySound

end Restricted

end Silmaril.Logic.Isabelle.Logics.ILL
