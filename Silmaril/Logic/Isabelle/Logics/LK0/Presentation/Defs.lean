module

public import Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder.Thms
public import Silmaril.Logic.Isabelle.Logics.Ground.Thms

/-! # LK0 at the common ground signature -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK0

open CategoryTheory
universe u

def axioms : Isabelle.Axioms := Ground.axioms FirstOrder.system FirstOrder.code
abbrev inst := Isabelle.family.{u}.obj axioms
abbrev sentence := Ground.sentence FirstOrder.code

def fromNative : Institution.Inst.CoHom (Ground.native.{u} FirstOrder.system) inst.{u} :=
  Ground.fromNative FirstOrder.system FirstOrder.code

noncomputable def fragmentIso :
    Ground.native.{u} FirstOrder.system ≅ Ground.fragment.{u} FirstOrder.system FirstOrder.code :=
  Ground.fragmentIso FirstOrder.system FirstOrder.code

noncomputable def firstOrderIso :
    Ground.concrete.{u} FirstOrder.sat ≅
      Ground.concreteFragment.{u} FirstOrder.code FirstOrder.locallySound :=
  Ground.concreteIso FirstOrder.code FirstOrder.locallySound

end Silmaril.Logic.Isabelle.Logics.LK0
