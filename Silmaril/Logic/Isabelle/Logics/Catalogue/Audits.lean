module

import Silmaril.Logic.Isabelle.Logics.Catalogue.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics.Catalogue

example : Name.cube.axioms = Cube.axioms := rfl
example : Name.ctt.axioms = CTT.axioms := rfl
example : Name.ill.inst.{0} = ILL.inst := rfl
example : Name.s43.inst.{0} = S43.inst := rfl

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
