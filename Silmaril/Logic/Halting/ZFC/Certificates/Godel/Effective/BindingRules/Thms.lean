module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Thms
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.BindingRules

/-! The numeric requests agree with the context and goal computations of the five
native rules that use weakening or instantiation. They describe local rule checks. -/

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

open SetTheory.Inductive

theorem allIntroPremise_prim :
    Primrec (fun q : Nat × List Nat × Nat => allIntroPremise q.1 q.2.1 q.2.2) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.allIntroPremise_prim

theorem allElimPremise_prim :
    Primrec (fun q : Nat × Nat × Nat × Nat => allElimPremise q.1 q.2.1 q.2.2.1 q.2.2.2) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.allElimPremise_prim

theorem exIntroPremise_prim :
    Primrec (fun q : Nat × Nat × Nat => exIntroPremise q.1 q.2.1 q.2.2) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.exIntroPremise_prim

theorem exElimPremises_prim :
    Primrec (fun q : Nat × List Nat × Nat × Nat => exElimPremises q.1 q.2.1 q.2.2.1 q.2.2.2) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.exElimPremises_prim

theorem eqSubPremises_prim :
    Primrec (fun q : Nat × Nat × Nat × Nat × Nat =>
      eqSubPremises q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.eqSubPremises_prim

theorem allIntroPremise_encode {n : Nat} (context : List (Formula n)) (goal : Formula n) :
    allIntroPremise n (context.map encodeFormula) (encodeFormula goal) =
      match goal with
      | .all body => some (context.map (encodeFormula ∘ Formula.weaken), encodeFormula body)
      | _ => none :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.allIntroPremise_encode context goal

theorem allElimPremise_encode {n : Nat} (body : Formula (n + 1)) (t : Fin n) (goal : Formula n) :
    allElimPremise n (encodeFormula body) t.val (encodeFormula goal) =
      if body.instantiate t = goal then some (encodeFormula (.all body)) else none :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.allElimPremise_encode body t goal

theorem exIntroPremise_encode {n : Nat} (t : Fin n) (goal : Formula n) :
    exIntroPremise n t.val (encodeFormula goal) =
      match goal with
      | .ex body => some (encodeFormula (body.instantiate t))
      | _ => none :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.exIntroPremise_encode t goal

theorem exElimPremises_encode {n : Nat} (context : List (Formula n)) (body : Formula (n + 1))
    (goal : Formula n) :
    exElimPremises n (context.map encodeFormula) (encodeFormula body) (encodeFormula goal) =
      some (encodeFormula (.ex body), (body :: context.map Formula.weaken).map encodeFormula,
        encodeFormula goal.weaken) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.exElimPremises_encode context body goal

theorem eqSubPremises_encode {n : Nat} (body : Formula (n + 1)) (x y : Fin n) (goal : Formula n) :
    eqSubPremises n (encodeFormula body) x.val y.val (encodeFormula goal) =
      if body.instantiate y = goal then
        some (encodeFormula (.eq x y), encodeFormula (body.instantiate x))
      else none :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.eqSubPremises_encode body x y goal

/-- Universal elimination accepts exactly when the numeric conclusion test and its premise pass. -/
theorem allElim_check_eq {n : Nat} (context : List (Formula n)) (body : Formula (n + 1))
    (t : Fin n) (goal : Formula n) (child : Certificate n) :
    (check (.allE body t child) context goal).isSome =
      ((allElimPremise n (encodeFormula body) t.val (encodeFormula goal)).isSome &&
        (check child context (.all body)).isSome) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.allElim_check_eq context body t goal child

/-- Equality substitution accepts exactly when the numeric conclusion test and both premises pass. -/
theorem eqSub_check_eq {n : Nat} (context : List (Formula n)) (body : Formula (n + 1))
    (x y : Fin n) (goal : Formula n) (equation source : Certificate n) :
    (check (.eqSub body x y equation source) context goal).isSome =
      ((eqSubPremises n (encodeFormula body) x.val y.val (encodeFormula goal)).isSome &&
        ((check equation context (.eq x y)).isSome &&
          (check source context (body.instantiate x)).isSome)) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.eqSub_check_eq
    context body x y goal equation source

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
