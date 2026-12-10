module

public import Silmaril.LogicGraph.Consequence.Concrete.Defs
public import Silmaril.Logic.Isabelle.Logics.Catalogue.Thms

@[expose] public section

/-! # Object logics from the Isabelle2026 manual and their native comparisons -/

namespace Silmaril.LogicGraph.Consequence.Isabelle.Catalogue

open Silmaril.Logic.Isabelle.Logics
open Silmaril.Logic.Institution (Inst)
open Silmaril.Logic.Isabelle.Logics.Catalogue (Name)

universe u

/-! The comparison is a family indexed by a logic and, when relevant, its profile.
The inverse edge ends at the native institution and starts at the fragment. -/

noncomputable abbrev native (n : Name) := (Name.comparison.{u} n).native
noncomputable abbrev fragment (n : Name) := (Name.comparison.{u} n).fragment

noncomputable abbrev encode (n : Name) : Inst.CoHom (native.{u} n) (fragment n) :=
  n.comparison.iso.hom
noncomputable abbrev decode (n : Name) : Inst.CoHom (fragment.{u} n) (native n) :=
  n.comparison.iso.inv
noncomputable abbrev embed (n : Name) : Inst.CoHom (fragment.{u} n) n.inst :=
  n.comparison.embed
noncomputable abbrev compare (n : Name) : Inst.CoHom (native.{u} n) n.inst :=
  n.comparison.fromNative

theorem expansive (n : Name) : (compare.{u} n).ModelExpansive := n.comparison.expansive

silmaril institution logic.isabelle.catalogue.full := Name.inst
  (title := "All Pure sentences and models admitted by the chosen Isabelle object theory")
silmaril institution logic.isabelle.catalogue.native := native
  (title := "Native HOL or HOLCF models, or closed theories of the selected judgment calculus")
silmaril institution logic.isabelle.catalogue.fragment := fragment
  (title := "Translated sentences, retaining all HOL-style models or canonical ground representatives")
silmaril comorphism logic.isabelle.catalogue.encode := encode
  (title := "Encode the native language in its represented fragment")
silmaril comorphism logic.isabelle.catalogue.decode := decode
  (title := "Inverse on the represented fragment")
silmaril comorphism logic.isabelle.catalogue.embed := embed
  (title := "Include the fragment in the full Pure extension")
silmaril comorphism logic.isabelle.catalogue.compare := compare
  (facts := [expansive])
  (title := "Translate native judgments and reduce models of the full theory")

abbrev dialect (n : Name) : Inst.CoHom (Name.inst.{u} n) Logic.Isabelle.Dialect.inst :=
  (Logic.Isabelle.Dialect.fixed n.axioms).toInstCoHom

silmaril institution logic.isabelle.dialect.inst := Silmaril.Logic.Isabelle.Dialect.inst
  (title := "Isabelle/X with a choice of object theory in each signature")
silmaril comorphism logic.isabelle.dialect.fixed := dialect
  (title := "Select the component of Isabelle/X for a catalogue entry")

/-! Concrete objects and canonical inclusions. -/

silmaril institution logic.isabelle.hol.rules := HOL.inst
  (title := "Supported HOL.thy rules over standard HOL models")
silmaril institution logic.isabelle.holcf.institution := HOLCF.inst
  (title := "HOLCF pointed domain, continuous endomaps and least fixed point")
silmaril institution logic.isabelle.fol.institution := FOL.inst
  (title := "Isabelle/FOL classical first-order rule instances")
silmaril institution logic.isabelle.ccl.institution := CCL.inst
  (title := "Classical Computational Logic over FOL with untyped program and set rules")
silmaril institution logic.isabelle.lcf.institution := LCF.inst
  (title := "LCF over FOL with sorted terms and fixed point induction")
silmaril institution logic.isabelle.zf.institution := ZF.inst
  (title := "Isabelle/ZF set-theory schemes over FOL")
silmaril institution logic.isabelle.lk0.institution := LK0.inst
  (title := "First-order foundation of the LK sequent calculus")
silmaril institution logic.isabelle.lk.institution := LK.inst
  (title := "First-order LK including monotonic and left_cong")
silmaril institution logic.isabelle.ill.institution := ILL.inst
  (title := "Released ILL rules, deriving every object sequent")
silmaril institution logic.isabelle.t.institution := T.inst
  (title := "Modal sequent calculus T over LK0")
silmaril institution logic.isabelle.s4.institution := S4.inst
  (title := "Modal sequent calculus S4 over LK0")
silmaril institution logic.isabelle.s43.institution := S43.inst
  (title := "Literal S43 rules, deriving every object sequent")
silmaril institution logic.isabelle.ifol.institution := IFOL.inst
  (title := "Isabelle intuitionistic first-order rule instances")
silmaril institution logic.isabelle.ill.restricted := ILL.Restricted.inst
  (title := "Resource-sound ILL companion omitting context4b")
silmaril institution logic.isabelle.s43.guarded := S43.Guarded.inst
  (title := "Modal S4.3 with a nonempty active context")

silmaril institution logic.isabelle.ctt.institution := CTT.inst
  (title := "Released unannotated CTT with reduction across types")
silmaril institution logic.isabelle.ctt.profiles := CTT.institution
  (title := "CTT with or without lambda domains and trans_red")
silmaril comorphism logic.isabelle.ctt.unrestricted := Silmaril.Logic.Isabelle.Logics.Catalogue.fromFixed
  (from := "logic.isabelle.catalogue.full") («to» := "logic.isabelle.ctt.institution")
  (title := "Drop the uniform domain condition on unannotated CTT lambdas")
silmaril institution logic.isabelle.cube.institution := Cube.inst
  (title := "Base of the Isabelle lambda cube outside any locale")
silmaril institution logic.isabelle.cube.profiles := Cube.institution
  (title := "Lambda cube at the given corner and conversion profile")
silmaril comorphism logic.isabelle.cube.unrestricted := Silmaril.Logic.Isabelle.Logics.Catalogue.fromTyped

silmaril comorphism logic.isabelle.holcf.extension := HOLCF.fromNativeHOL
  (from := "logic.isabelle.hol.rules")
silmaril comorphism logic.isabelle.fol.classical := IFOL.inclusion
silmaril comorphism logic.isabelle.ccl.extension := CCL.fromFOL
silmaril comorphism logic.isabelle.lcf.extension := LCF.fromFOL
silmaril comorphism logic.isabelle.zf.extension := ZF.inclusion
silmaril comorphism logic.isabelle.lk.extension := Silmaril.Logic.Isabelle.Logics.Catalogue.fromLK0
silmaril comorphism logic.isabelle.ill.unrestricted := Silmaril.Logic.Isabelle.Logics.Catalogue.fromRestricted
silmaril comorphism logic.isabelle.s43.unguarded := S43.fromGuarded

silmaril institution logic.isabelle.ground.native := Ground.native
  (title := "One-signature institution of closed judgment theories of a rule system")

silmaril comorphism logic.isabelle.ifol.from_native := IFOL.fromNative
  («to» := "logic.isabelle.ifol.institution")
  (facts := [IFOL.modelExpansive])
silmaril comorphism logic.isabelle.fol.from_native := FOL.fromNative
  («to» := "logic.isabelle.fol.institution")
  (facts := [FOL.modelExpansive])
silmaril comorphism logic.isabelle.zf.from_native := ZF.fromNative
  («to» := "logic.isabelle.zf.institution")
  (facts := [ZF.modelExpansive])
silmaril comorphism logic.isabelle.ccl.from_native := CCL.fromNative
  (facts := [CCL.modelExpansive])
silmaril comorphism logic.isabelle.lcf.from_native := LCF.fromNative
  (facts := [LCF.modelExpansive])
silmaril comorphism logic.isabelle.lk0.from_native := LK0.fromNative
  (facts := [LK0.modelExpansive])
silmaril comorphism logic.isabelle.lk.from_native := LK.fromNative
  (facts := [LK.modelExpansive])
silmaril comorphism logic.isabelle.ill.from_native := ILL.fromNative
  (facts := [ILL.modelExpansive])
silmaril comorphism logic.isabelle.ill.restricted.from_native := ILL.Restricted.fromNative
  (facts := [ILL.Restricted.modelExpansive])
silmaril comorphism logic.isabelle.t.from_native := T.fromNative
silmaril comorphism logic.isabelle.s4.from_native := S4.fromNative
silmaril comorphism logic.isabelle.s43.from_native := S43.fromNative
silmaril comorphism logic.isabelle.s43.guarded.from_native := S43.Guarded.fromNative
silmaril comorphism logic.isabelle.ctt.from_native := CTT.fromNative
  (facts := [CTT.fromNative_expansive])

abbrev pts (c : Silmaril.Calculi.LambdaCube.Corner) (p : Cube.Profile) := (Cube.semantics c p).inst

silmaril institution logic.isabelle.cube.pts := pts
  (title := "Native PTS judgments with theories of the chosen Cube profile")
silmaril comorphism logic.isabelle.cube.from_pts := Cube.fromPTS
  (facts := [Cube.fromPTS_expansive])

/-! Links to independently implemented semantics. -/

silmaril institution logic.isabelle.holcf.domains := HOLCF.native
  (title := "Native HOL sequents in full-function models of pointed domains")
silmaril comorphism logic.isabelle.hol.native := HOL.fromNative
  (from := "logic.institution.metatheory.hol.institution") (facts := [HOL.modelExpansive])
silmaril comorphism logic.isabelle.holcf.native := HOLCF.fromNative
silmaril comorphism logic.isabelle.holcf.restrict := HOLCF.restrictNative
  (from := "logic.institution.metatheory.hol.institution")

silmaril institution logic.isabelle.modal.pointed := Modal0.pointed
  (title := "Object formula syntax over pointed frames with bounded model morphisms")
silmaril comorphism logic.isabelle.modal.to_k := Modal0.toK
silmaril comorphism logic.isabelle.modal.from_k := Modal0.fromK

silmaril institution logic.isabelle.ctt.common := CTT.Native.fragment
  (title := "Common annotated CTT judgments with the set interpretation")
silmaril comorphism logic.isabelle.ctt.mltt := CTT.Native.toMLTT
  (facts := [CTT.Native.toMLTT_expansive])

end Silmaril.LogicGraph.Consequence.Isabelle.Catalogue
