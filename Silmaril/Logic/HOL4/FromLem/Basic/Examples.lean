module

public import Silmaril.Logic.HOL4.FromLem.Basic.Source
public import Silmaril.Logic.HOL4.FromLem.Family.Source
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Source

public section

/-! # Comparing actual parsed pairs of functions in the sorted HOL room -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Source

/-- Both original typed claims use precisely the inspected global and
the constructor in the linked world. -/
theorem parsed (v : Bool) : (claim v).term = expected eqRef v :=
  Proofs.Logic.HOL4.FromLem.Basic.parsed v

theorem realized : Lem.Library.Basic.Op.structural.Realized linked.development.world.frame :=
  Proofs.Logic.HOL4.FromLem.Basic.realized

theorem run_value (v : Bool) : (claim v).run = v :=
  Proofs.Logic.HOL4.FromLem.Basic.run_value v

example : yes.Holds := run_value true
example : ¬no.Holds := Bool.eq_false_iff.mp (run_value false)

variable {O : TypeOps} {L : Library O} (K : KernelModel O)
  (h : Product.Laws (K.restrict (Product.sig L)) (.arr .bool .bool) .bool)

include h in
/-- A direct evaluation judgment for the native terms. The only import
hypotheses are the three pair laws at this one instance. -/
theorem linked_kernel (ν : @HOL.FreeEnv _ K.families.toHOL) (v : Bool) :
    letI := K.families.toHOL
    letI := K.terms
    HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (native L v).lower.tm .boolTy (claim v).run :=
  Proofs.Logic.HOL4.FromLem.Basic.linked_kernel K h ν v

include h in
theorem room_iff (V : Family.Supply) (v : Bool) :
    (kernelRoom O).Sat (.mk K) (native L v).lower ↔
      Family.family.holds ⟨_, linked.development.world.runtime⟩ (Family.claim V (claim v)) := by
  let _ := K.families.toHOL
  rw [sat_lower, Family.claim_run_iff]
  exact Iff.of_eq (congrArg (· = true) ((Term.eval_lower_iff _ K _ _ _).1 (linked_kernel K h HOL.defaultFreeEnv v)))

/-- Exact entailment from the three equations. Separation supplies a
model witnessing failure for the negative label. -/
theorem entails_iff (sep : L.Separated) (v : Bool) :
    (kernelRoom O).Entails {(Product.equations L (.arr .bool .bool) .bool).lower}
      (native L v).lower ↔ (claim v).run = true :=
  Proofs.Logic.HOL4.FromLem.Basic.entails_iff v sep

/-- Ignoring the first component gives a well-typed, incorrect replacement. -/
example (M : Model (Product.sig L)) (h : Product.Laws M .bool .bool) :
    (Product.byT L .bool .bool).closed M (fun _ _ => true) ((eqT .bool).closed M) ≠
      (eqT (Product.prod L .bool .bool)).closed M := fun e =>
  Bool.false_ne_true ((((h.by_eq_iff _ _).mp e).1 false true).mp rfl)

end Silmaril.Logic.HOL4.FromLem.Basic.Source
