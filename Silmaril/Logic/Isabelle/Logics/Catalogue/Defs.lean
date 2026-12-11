module

public import Silmaril.Logic.Isabelle.Logics.CCL.Thms
public import Silmaril.Logic.Isabelle.Logics.CTT.Thms
public import Silmaril.Logic.Isabelle.Logics.Cube.Thms
public import Silmaril.Logic.Isabelle.Logics.Ground.Translation.Thms
public import Silmaril.Logic.Isabelle.Logics.HOLCF.Thms
public import Silmaril.Logic.Isabelle.Logics.IFOL.Thms
public import Silmaril.Logic.Isabelle.Logics.ILL.Thms
public import Silmaril.Logic.Isabelle.Logics.LCF.Thms
public import Silmaril.Logic.Isabelle.Logics.LK.Thms
public import Silmaril.Logic.Isabelle.Logics.S4.Thms
public import Silmaril.Logic.Isabelle.Logics.S43.Thms
public import Silmaril.Logic.Isabelle.Logics.T.Thms
public import Silmaril.Logic.Isabelle.Logics.ZF.Thms

@[expose] public section

/-! # Isabelle2026 object logics and their native comparisons -/

namespace Silmaril.Logic.Isabelle.Logics.Catalogue

open CategoryTheory Institution
open Silmaril.Consequence (DerivationSystem)

universe u

/-- The source calculi and separately named companion presentations. -/
inductive Name where
  | hol | fol | zf | lk | ill | t | s4 | s43 | ccl | lcf | holcf
  | ifol | lk0 | illRestricted | s43Guarded
  | cttProfile (annotated transRed : Bool)
  | cttFixed (domain : CTT.Uniform.Domain) (annotated transRed : Bool)
  | cubeProfile (corner : Silmaril.Calculi.LambdaCube.Corner) (profile : Cube.Profile)

/-- Unannotated lambdas with reduction across types. -/
abbrev Name.ctt := Name.cttProfile false true

/-- The base rules outside any locale. -/
abbrev Name.cube := Name.cubeProfile .stlc .source

/-- The object logics in the preface of Paulson’s *Isabelle’s Logics*. -/
def manual : List Name :=
  [.hol, .fol, .zf, .lk, .ill, .t, .s4, .s43, .ctt, .cube, .ccl, .lcf, .holcf]

theorem manual_length : manual.length = 13 := rfl

theorem manual_nodup : manual.Nodup := by simp [manual, Name.ctt, Name.cube]

/-- The actual families of the individual developments. -/
def Name.axioms : Name → Axioms
  | .hol => HOL.axioms
  | .fol => FOL.axioms
  | .zf => ZF.axioms
  | .lk => LK.axioms
  | .lk0 => LK0.axioms
  | .ill => ILL.axioms
  | .t => T.axioms
  | .s4 => S4.axioms
  | .s43 => S43.axioms
  | .cttProfile w red => CTT.presentation w red
  | .cttFixed D w red => CTT.Uniform.presentation D w red
  | .cubeProfile c p => Cube.presentation c p
  | .ccl => CCL.axioms
  | .lcf => LCF.axioms
  | .holcf => HOLCF.axioms
  | .ifol => IFOL.axioms
  | .illRestricted => ILL.Restricted.axioms
  | .s43Guarded => S43.Guarded.axioms

abbrev Name.inst (n : Name) := family.{u}.obj n.axioms

/-- A vocabulary supporting the rules, including the domain block for HOLCF. -/
def Name.signature : Name → Metatheory.HolSig
  | .hol => ⟨HOLLight.initialSignature⟩
  | .holcf => HOLCF.signature
  | _ => Ground.signature

/-- A native comparison that is invertible on a specified fragment.
Every native model expands along the map into the full extension. -/
structure Comparison (A : Axioms) where
  native : CoIns.{0, 0, 0, u + 1, u + 1}
  fragment : CoIns.{0, 0, 0, u + 1, u + 1}
  fromNative : native ⟶ family.obj A
  embed : fragment ⟶ family.obj A
  iso : native ≅ fragment
  factors : iso.hom ≫ embed = fromNative
  expansive : Inst.CoHom.ModelExpansive fromNative
  not_isIso : ¬ IsIso fromNative

/-- Compare a calculus of whole ground judgments, using rule-closed theories. -/
noncomputable def Comparison.ground {J : Type} (D : DerivationSystem J) (code : J ↪ ℕ) :
    Comparison.{u} (Ground.axioms D code) where
  native := Ground.native D
  fragment := Ground.fragment D code
  fromNative := Ground.fromNative D code
  embed := Ground.embedFragment D code
  iso := Ground.fragmentIso D code
  factors := Ground.factorization D code
  expansive := Ground.modelExpansive D code
  not_isIso := Ground.fromNative_not_isIso D code

/-- HOL and HOLCF keep all signatures and model arrows. The ground comparisons
use the encoding signature, image judgments and canonical representatives. -/
noncomputable def Name.comparison : (n : Name) → Comparison.{u} n.axioms
  | .hol =>
    { native := HOL.native, fragment := HOL.fragment, fromNative := HOL.fromNative
      embed := HOL.inclusion, iso := HOL.fragmentIso, factors := HOL.fromNative_eq.symm
      expansive := HOL.modelExpansive, not_isIso := HOL.fromNative_not_isIso }
  | .holcf =>
    { native := HOLCF.native, fragment := HOLCF.fragment, fromNative := HOLCF.fromNative
      embed := HOLCF.embedFragment, iso := HOLCF.fragmentIso, factors := HOLCF.factorization
      expansive := HOLCF.modelExpansive, not_isIso := HOLCF.fromNative_not_isIso }
  | .fol => .ground FOL.system FOL.code
  | .zf => .ground ZF.system FOL.code
  | .lk => .ground LK.system LK.code
  | .lk0 => .ground LK0.FirstOrder.system LK.code
  | .ill => .ground ILL.system ILL.code
  | .t => .ground T.system Modal0.code
  | .s4 => .ground S4.system Modal0.code
  | .s43 => .ground S43.system Modal0.code
  | .cttProfile w red => .ground (CTT.system w red) (CTT.code w)
  | .cttFixed D w red => .ground (CTT.Uniform.system D w red) (CTT.code w)
  | .cubeProfile c p => .ground (Cube.system c p) Cube.code
  | .ccl => .ground CCL.system FOL.code
  | .lcf => .ground LCF.system FOL.code
  | .ifol => .ground IFOL.system FOL.code
  | .illRestricted => .ground ILL.restricted ILL.code
  | .s43Guarded => .ground S43.Guarded.system Modal0.code

end Silmaril.Logic.Isabelle.Logics.Catalogue
