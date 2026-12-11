module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe

/-! # Two unfoldings suffice in the two acyclic groups -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe
open Core
variable {D : TypeModel} (isa : Bool) (c : Case) (δ : TyEnv 0)

/-- Agreement holds for all candidate functions, before solving the equations. -/
theorem unfold_step (f : Table sig δ Id) (i : Fin 2) (x y : Bool) :
    step (origin isa c).matrix.bodies (start isa).model δ f ⟨i,x⟩ y =
      next c (env f 0) (env f 1) i x y :=
  Proofs.unfold_step isa c δ f i x y

theorem solves (choice : Bool) : Family.solutions exports.instances (origin isa c).matrix.bodies
    ⟨D, (start isa).model⟩ (candidate c choice) :=
  Proofs.solves isa c choice

theorem twice (valid : c ≠ .cycle) (f : Table sig δ Id) :
    let u := step (origin isa c).matrix.bodies (start isa).model δ
    u (u f) = Family.table exports.instances (candidate c false) δ :=
  Proofs.twice isa c δ f valid

def pointwise (valid : c ≠ .cycle) :
    Mutual.Solution (origin isa c).matrix.bodies (@Elaboration.World.model (start isa) D) δ :=
  ⟨Family.table exports.instances (candidate c false) δ, fun f =>
    ⟨fun eq => eq.symm.trans ((congrArg _ eq.symm).trans (twice isa c δ valid f)),
     fun eq => eq.symm ▸ solves isa c false δ⟩⟩

def solution (valid : c ≠ .cycle) :
    Family.Solution exports.instances (origin isa c).matrix.bodies (@Elaboration.World.model (start isa) D) :=
  Family.ofInstances exports (fun η => pointwise isa c η valid) (candidate c false) fun _ => rfl

def implementation (valid : c ≠ .cycle) : Implementation (origin isa c) :=
  ⟨@solution .unit isa c valid, fun [_] => solution isa c valid⟩

/-- Separate operational evidence for the original probe. The demand
group returns the function of the second argument. -/
theorem agreement :
    step (origin isa .given).matrix.bodies (start isa).model δ =
      (demand _).step (m := Id) (@Elaboration.World.model (start isa) D) :=
  Proofs.agreement isa δ

theorem bounded {F : Fragment} (M : Model F) (z : Key sig δ) :
    (demand F).eval M δ 2 z = some (Family.table exports.instances (candidate .given false) δ z) :=
  Proofs.bounded δ F M z

theorem total {F : Fragment} (M : Model F) : (demand F).Total M δ :=
  fun z => (((demand F).mem_denote_iff M δ z _).mpr ⟨2, bounded δ M z⟩).1

theorem distinct : @candidate .cycle D false ≠ candidate .cycle true :=
  fun eq => Bool.false_ne_true (congrArg (fun v : Model exports.fragment => v _ (exports.symbol 0) Fin.elim0 true false) eq)

/-- Exhaustive rows and two total models, but no unique interpretation. -/
theorem no_implementation : ¬ Nonempty (Implementation (origin isa .cycle)) := by
  rintro ⟨q⟩
  have eq (b) := (q.runtime.solves_iff _).mp (@solves .unit isa .cycle b)
  exact distinct ((eq false).trans (eq true).symm)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe
