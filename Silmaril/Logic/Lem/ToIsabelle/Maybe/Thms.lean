module

public import Silmaril.Logic.Lem.Library.Structural.Equality.Thms
public import Silmaril.Logic.Lem.Library.Structural.Maybe.Operations.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Equality
public import Silmaril.Logic.Lem.ToIsabelle.Maybe.Imports
public import Silmaril.Logic.Lem.ToIsabelle.Maybe.Parsed

/-! # Isabelle constants at the complete types of the parsed Maybe functions -/

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Maybe.Parsed

open Core Library.Structural.Maybe
open HOLLight (Carrier)
open Isabelle.HOL.Native.Optional (carrier)

universe u
variable {D : TypeModel} (h : (group Library.Structural.Source.old).Realizes D)
  {A B : Carrier.{u}} (δ : TyEnv 2) (a : (δ 0).carrier ≃ A.val) (b : (δ 1).carrier ≃ B.val)

/-- The parsed bodies and the exported constructors use the same view. -/
theorem repr_eq (ν : Fin 0 → Nat) (θ : TyEnv 1) (i : (θ 0).carrier ≃ A.val) :
    coordinates (Source.reprAt h ν θ) i = atSize h ν θ i := by
  cases Subsingleton.elim ν Fin.elim0; rfl

theorem case_option :
    b.arrowCongr ((a.arrowCongr b).arrowCongr ((coordinates (Source.rep h (k := 1) δ) a).arrowCongr b))
      ((casesRef h).apply δ) = (fun d f o => o.elim d f) := by
  rw [cases_eq]
  exact case_eq _ _ _ _ (Source.cases_rep h δ)

theorem map_option :
    (a.arrowCongr b).arrowCongr
      ((coordinates (Source.rep h (k := 1) δ) a).arrowCongr (coordinates (Source.resultRep h δ) b))
      ((Source.mapRef h .isabelle (.inr rfl)).apply δ) = Option.map :=
  map_eq _ _ _ _ _ (Source.map_rep h .isabelle (.inr rfl) δ)

/-- Option.bind takes the scrutinee first. No restriction on the continuation. -/
theorem bind :
    let r := coordinates (Source.rep h (k := 1) δ) a
    let s := coordinates (Source.resultRep h δ) b
    r.arrowCongr ((a.arrowCongr s).arrowCongr s)
      ((Source.bindRef h .isabelle (.inr rfl)).apply δ) = Option.bind :=
  bind_eq _ _ _ _ _ (fun o f => Source.bind_rep h .isabelle (.inr rfl) δ f o)

/-- The pinned method with an explicit payload comparator. The prover
override by structural equality need not agree for an arbitrary dictionary. -/
theorem equality_iff (θ : TyEnv 1) (i : (θ 0).carrier ≃ A.val) (eq : (θ 0).carrier → (θ 0).carrier → Bool) :
    let r := coordinates (Source.rep h (k := 0) θ) i
    r.arrowCongr (r.arrowCongr Equiv.ulift.symm) ((Source.equalRef h).apply θ eq) =
      Carrier.eq (carrier A) ↔ Library.Lists.Equality.Structural eq :=
  (Basic.comparator_iff (carrier A) _ _).trans (Source.structural_iff h θ eq)

end Silmaril.Logic.Lem.ToIsabelle.Maybe.Parsed
