module

public import Silmaril.Logic.Isabelle.Logics.Catalogue.Defs
public import Silmaril.Logic.Isabelle.Logics.IFOL.Kripke.Thms
public import Silmaril.Logic.Isabelle.Logics.ZF.Examples

@[expose] public section

/-! # Changes of calculus that genuinely restrict the unfolded models -/

namespace Silmaril.Logic.Isabelle.Logics.Catalogue

open CategoryTheory

universe u

theorem ifol_square :
    Ground.nativeMap.{u} IFOL.toFOL ≫ Name.fol.comparison.fromNative =
      Name.ifol.comparison.fromNative ≫ IFOL.inclusion :=
  Ground.fromNative_natural IFOL.toFOL (a := FOL.code) (b := FOL.code) (fun _ => rfl)

/-- Double negation elimination fails in a two-world intuitionistic model. -/
theorem ifol_not_isIso : ¬ IsIso IFOL.inclusion.{u} :=
  Ground.not_isIso_of_new_theorem (i := IFOL.axioms_le_fol)
    rfl IFOL.not_derives_test IFOL.fol_derives_test

theorem zf_square :
    Ground.nativeMap.{u} ZF.ofFOL ≫ Name.zf.comparison.fromNative =
      Name.fol.comparison.fromNative ≫ ZF.inclusion :=
  Ground.fromNative_natural ZF.ofFOL (a := FOL.code) (b := FOL.code) (fun _ => rfl)

/-- FOL alone does not require the designated infinite set to have a member. -/
theorem zf_not_isIso : ¬ IsIso ZF.inclusion.{u} :=
  Ground.not_isIso_of_new_theorem (i := ZF.fol_le_axioms)
    rfl ZF.not_fol_inhabited_infinite ZF.inhabited_infinite

theorem ccl_square :
    Ground.nativeMap.{u} CCL.inclusion ≫ CCL.fromNative =
      Name.fol.comparison.fromNative ≫ CCL.fromFOL :=
  Ground.fromNative_natural CCL.inclusion (a := FOL.code) (b := FOL.code) (fun _ => rfl)

theorem lcf_square :
    Ground.nativeMap.{u} LCF.inclusion ≫ LCF.fromNative =
      Name.fol.comparison.fromNative ≫ LCF.fromFOL :=
  Ground.fromNative_natural LCF.inclusion (a := FOL.code) (b := FOL.code) (fun _ => rfl)

private theorem separates_fol {E : Computational.Rules} (j : FOL.Seq)
    (d : (Computational.extend E).derives [] j) (h : ¬ j.ValidIn Computational.constantModel) :
    ¬ IsIso (family.{u}.map (homOfLE (Computational.proper j d h).le)) :=
  Ground.not_isIso_of_new_theorem rfl (fun p => h (FOL.sound p _ (by simp))) d

/-- FOL alone can identify the tagged pair with bottom. -/
theorem ccl_not_isIso : ¬ IsIso CCL.fromFOL.{u} :=
  separates_fol (Computational.seq (CCL.equal (.inl .bot) .bot).neg)
    (CCL.Law.distinct (.pair .tt .bot)).derives
    (fun h => h (fun _ => false) (fun _ a => (List.not_mem_nil a).elim) rfl)

/-- FOL can interpret the approximation predicate as the universal relation. -/
theorem lcf_not_isIso : ¬ IsIso LCF.fromFOL.{u} :=
  separates_fol (LCF.judgment (.neg (.less (.bit true : LCF.Tm .void .tr) .uu)))
    (LCF.Law.not_less_uu true).derives
    (fun h => h (fun _ => false) (fun _ a => (List.not_mem_nil a).elim) trivial)

def fromLK0 : LK0.inst.{u} ⟶ LK.inst.{u} :=
  family.map (homOfLE LK.lk0_lt.le)

theorem lk_square :
    Ground.nativeMap.{u} LK.inclusion ≫ Name.lk.comparison.fromNative =
      Name.lk0.comparison.fromNative ≫ fromLK0 :=
  Ground.fromNative_natural LK.inclusion (a := LK.code) (b := LK.code) (fun _ => rfl)

/-- The separating derivation uses an external premise. -/
theorem lk_not_isIso : ¬ IsIso fromLK0.{u} :=
  fun h => LK.Boundary.not_discharged
    ((Ground.isIso_iff LK.lk0_lt.le).mp h |>.ge _ _ LK.Boundary.discharged)

theorem s43_square :
    Ground.nativeMap.{u} Modal0.forgetGuard ≫ S43.fromNative =
      S43.Guarded.fromNative ≫ S43.fromGuarded :=
  Ground.fromNative_natural Modal0.forgetGuard (a := Modal0.code) (b := Modal0.code) (fun _ => rfl)

/-- The literal π rules derive the empty object sequent. -/
theorem s43_not_isIso : ¬ IsIso S43.fromGuarded.{u} :=
  Ground.not_isIso_of_new_theorem (i := Modal0.guarded_le_literal)
    rfl (Modal0.consistent .s43) (S43.collapse [] [])

def fromRestricted : ILL.Restricted.inst.{u} ⟶ ILL.inst.{u} :=
  family.map (homOfLE ILL.Restricted.axioms_lt.le)

theorem ill_square :
    Ground.nativeMap.{u} ILL.inclusion ≫ Name.ill.comparison.fromNative =
      Name.illRestricted.comparison.fromNative ≫ fromRestricted :=
  Ground.fromNative_natural ILL.inclusion (a := ILL.code) (b := ILL.code) (fun _ => rfl)

/-- The released rules derive zero with an empty resource context. -/
theorem ill_not_isIso : ¬ IsIso fromRestricted.{u} :=
  Ground.not_isIso_of_new_theorem (i := ILL.Restricted.axioms_lt.le)
    rfl (fun d => ILL.Restricted.pure_not_zero ((Ground.derives_empty_iff _ _ _).mp d))
    (ILL.arbitrary_sequent [] .zero)

variable (D : CTT.Uniform.Domain)

/-- Drop the fixed-domain condition on the unannotated rules. -/
def fromFixed : (Name.cttFixed D false true).inst.{u} ⟶ CTT.inst.{u} :=
  family.map (homOfLE (CTT.Uniform.proper D).le)

theorem ctt_square :
    Ground.nativeMap.{u} (CTT.Uniform.inclusion D true false) ≫ Name.ctt.comparison.fromNative =
      (Name.cttFixed D false true).comparison.fromNative ≫ fromFixed D :=
  Ground.fromNative_natural (CTT.Uniform.inclusion D true false)
    (a := CTT.code false) (b := CTT.code false) (fun _ => rfl)

/-- The fixed-domain rules refute membership of zero in the empty type. -/
theorem ctt_not_isIso : ¬ IsIso (fromFixed.{u} D) :=
  Ground.not_isIso_of_new_theorem (i := (CTT.Uniform.proper D).le)
    rfl (fun h => CTT.Uniform.no_empty D true .zero ((Ground.derives_iff ..).mp h))
    ((CTT.derives_iff ..).mpr CTT.empty_inhabited)

open Silmaril.Calculi.LambdaCube (Corner)

def fromTyped (c : Corner) : Cube.institution.{u} c .typed ⟶ Cube.institution c .source :=
  family.map (homOfLE (Cube.presentation_le le_rfl (fun _ => rfl)))

/-- Subject expansion types a term with an untypable argument at every corner. -/
theorem cube_not_isIso (c : Corner) : ¬ IsIso (fromTyped.{u} c) :=
  Ground.not_isIso_of_new_theorem (i := Cube.presentation_le (le_refl c) (fun _ => rfl))
    rfl (fun d => Cube.expansion_not_typed c _ ((Cube.derives_iff ..).mp d))
    ((Cube.derives_iff ..).mpr (Cube.expansion_source c))

theorem cube_square {c d : Corner} {p q : Cube.Profile} (h : c ≤ d) (hp : p = .source → q = .source) :
    Ground.nativeMap.{u} (Cube.inclusion h hp) ≫ (Name.cubeProfile d q).comparison.fromNative =
      (Name.cubeProfile c p).comparison.fromNative ≫ family.map (homOfLE (Cube.presentation_le h hp)) :=
  Ground.fromNative_natural (Cube.inclusion h hp) (a := Cube.code) (b := Cube.code) (fun _ => rfl)

end Silmaril.Logic.Isabelle.Logics.Catalogue
