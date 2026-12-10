module

import Silmaril.Logic.Isabelle.Logics.Catalogue.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics.Catalogue

universe u

-- Check the source presentation of every entry, in catalogue order.
example : manual.map Name.axioms =
    [HOL.axioms, FOL.axioms, ZF.axioms, LK.axioms, ILL.axioms, T.axioms, S4.axioms, S43.axioms,
      CTT.axioms, Cube.axioms, CCL.axioms, LCF.axioms, HOLCF.axioms] := rfl

example : manual.map Name.inst.{u} =
    [HOL.inst, FOL.inst, ZF.inst, LK.inst, ILL.inst, T.inst, S4.inst, S43.inst,
      CTT.inst, Cube.inst, CCL.inst, LCF.inst, HOLCF.inst] := rfl

-- Both directions of each fragment isomorphism come from the original development.
example : (Name.comparison.{u} .hol).iso = HOL.fragmentIso := rfl
example : (Name.comparison.{u} .fol).iso = FOL.fragmentIso := rfl
example : (Name.comparison.{u} .zf).iso = ZF.fragmentIso := rfl
example : (Name.comparison.{u} .lk).iso = LK.fragmentIso := rfl
example : (Name.comparison.{u} .ill).iso = ILL.fragmentIso := rfl
example : (Name.comparison.{u} .t).iso = T.fragmentIso := rfl
example : (Name.comparison.{u} .s4).iso = S4.fragmentIso := rfl
example : (Name.comparison.{u} .s43).iso = S43.fragmentIso := rfl
example : (Name.comparison.{u} .ccl).iso = CCL.fragmentIso := rfl
example : (Name.comparison.{u} .lcf).iso = LCF.fragmentIso := rfl
example : (Name.comparison.{u} .holcf).iso = HOLCF.fragmentIso := rfl
example : (Name.comparison.{u} .ifol).iso = IFOL.fragmentIso := rfl
example : (Name.comparison.{u} .lk0).iso = LK0.fragmentIso := rfl
example : (Name.comparison.{u} .illRestricted).iso = ILL.Restricted.fragmentIso := rfl
example : (Name.comparison.{u} .s43Guarded).iso = S43.Guarded.fragmentIso := rfl

example (w red : Bool) :
    (Name.comparison.{u} (.cttProfile w red)).iso = CTT.fragmentIso w red := rfl

example (D : CTT.Uniform.Domain) (w red : Bool) :
    (Name.comparison.{u} (.cttFixed D w red)).iso =
      Ground.fragmentIso (CTT.Uniform.system D w red) (CTT.code w) := rfl

example (c : Silmaril.Calculi.LambdaCube.Corner) (p : Cube.Profile) :
    (Name.comparison.{u} (.cubeProfile c p)).iso = Cube.fragmentIso c p := rfl

-- Modal0.Quotation contains encoding theorems. The surface grammars are optional.
run_elab do
  for nm in (← Lean.getEnv).allImportedModuleNames do
    if (`Silmaril.Logic.Isabelle).isPrefixOf nm && nm.components.contains `Quotation &&
        nm != `Silmaril.Logic.Isabelle.Logics.Modal0.Quotation then
      throwError "Catalogue.Thms imported the optional frontend {nm}"

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``manual_length, ``manual_nodup, ``Name.comparison, ``Name.effective,
      ``Name.active, ``Name.axioms_ne_bot, ``Name.param_not_mem, ``Name.pure_lt, ``Name.closure_lt_top,
      ``Name.fromPure_not_isIso, ``Name.closedIso, ``Comparison.embed_not_isIso,
      ``Comparison.entails_iff, ``Comparison.dialect_iff, ``ifol_square, ``ifol_not_isIso,
      ``zf_square, ``zf_not_isIso, ``ccl_square, ``ccl_not_isIso, ``lcf_square, ``lcf_not_isIso,
      ``lk_square, ``lk_not_isIso, ``s43_square, ``s43_not_isIso, ``ill_square, ``ill_not_isIso,
      ``ctt_square, ``ctt_not_isIso, ``cube_square, ``cube_not_isIso] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.Catalogue
