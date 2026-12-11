module

import Silmaril.Logic.Isabelle.Logics.T.Thms
import Silmaril.Logic.Isabelle.Logics.S4.Thms
import Silmaril.Logic.Isabelle.Logics.S43.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics

open Modal0

example : ¬ (Isabelle.logic.{0} T.axioms).Derives Ground.signature ∅
    (sentence (.seq [] [law4 (.atom 0)])) :=
  fun d => not_four ((Ground.derives_empty_iff T.system code _).mpr d)

example : (Isabelle.logic.{0} S4.axioms).Derives Ground.signature ∅
    (sentence (.seq [] [law4 (.atom 0)])) :=
  (Ground.derives_empty_iff S4.system code _).mp (four (by decide) _)

example : (Isabelle.logic.{0} S43.Guarded.axioms).Derives Ground.signature ∅
    (sentence (.seq [] [law3 (.atom 0) (.atom 1)])) :=
  (Ground.derives_empty_iff S43.Guarded.system code _).mp (linearity _ _)

example : ¬ (Isabelle.logic.{0} S4.axioms).Derives Ground.signature ∅
    (sentence (.seq [] [law3 (.atom 0) (.atom 1)])) :=
  fun d => not_three ((Ground.derives_empty_iff S4.system code _).mpr d)

example : code (.seq [] []) ≠ code (.star .left [] []) := by decide

example (p : Formula) :
    S4.system.derives [] (.seq [] [Form.iff (.box (.dia (.dia p)))
      (.box (.dia (.neg (.box (.neg p)))))]) :=
  replace (duality .s4 p) (.box (.dia (.atom none)))

open Encode in
example (L R : Context) (p : Formula) :
    (quote (L, .box p :: R)).val = .trueprop (.app (.const (.user 3 []))
      (Ground.numeral (tag 0 ++ contextBits L ++ tag 1 ++ tag 6 ++ formulaBits p ++ contextBits R))) := by
  rw [quote_val, context_cons]
  simp only [formulaBits, formula, bits_put, List.append_assoc]

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``quote_injective, ``quote_val, ``Encode.bits_formula, ``encode_injective, ``retraction, ``derives_iff, ``fragmentIso, ``kripkeIso,
    ``locallySound, ``sat_expand_seq, ``onFrameT, ``onFrame4, ``onFrame3, ``distribution, ``four,
    ``linearity, ``consistent, ``t_not_le, ``s4_not_le_t, ``guarded_not_le_s4,
    ``S43.pure_collapse, ``S43.disagrees, ``S43.guarded_lt, ``literalModel_rejects,
    ``actual_model, ``improper, ``observationIso, ``entails_iff, ``native_iff, ``pure_iff, ``complete,
    ``closure_iff, ``hierarchy, ``formula_complete, ``embed_complete, ``replace, ``duality]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics
