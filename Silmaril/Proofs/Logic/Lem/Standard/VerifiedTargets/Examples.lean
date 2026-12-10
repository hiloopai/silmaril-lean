module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Isabelle

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Proofs

open Core
attribute [local irreducible] project

theorem dropped_head : ¬ Nonempty
    (Lem.ToHOL.Representation binding (world true).runtime Fin.elim0 (listModel (fun _ xs => xs))) := by
  rintro ⟨R⟩
  let ρ : HOLLight.TypeValuation.{0} := fun _ => HOLLight.Carrier.unit
  have hr : binding.refs[0]? = some (ref true) := rfl
  have bad : HOLLight.ConstEval (listModel (fun _ xs => xs)) ρ (.user 0 []) (Lem.ToHOL.ty layout.types mono)
      (fun _ xs => xs) := .user (binding.lookup hr) (layout.valid.lookup (binding.lookup hr)) rfl (by simp)
  have eq := (R.slot ρ hr).unique bad
  let h : Lem.ToHOL.Covers layout.types mono := binding.covers (List.mem_of_getElem? hr)
  let hl := (Lem.ToHOL.covers_arr.mp (Lem.ToHOL.covers_arr.mp h).2).1
  rw [ref_value] at eq
  have obs := congrFun (congrFun eq (R.encode ρ (Lem.ToHOL.covers_arr.mp h).1 true)) (R.encode ρ hl [])
  erw [R.app, R.app] at obs
  exact List.cons_ne_nil _ _ ((R.encode ρ hl).injective obs)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Proofs
