module

public import Silmaril.Logic.HOL4.FromLem.Basic.Source
public import Silmaril.Logic.HOL4.FromLem.Family.Source
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Source

public section

/-! # Comparing parsed functions and pairs in the sorted HOL room -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Source

open Lem

namespace Checked

variable (B : (D : Core.TypeModel) → Elaboration.Basis D) {D : Core.TypeModel}
  (q : @Sugar.Full D _ (B D).reference)
variable {O : TypeOps} {L : Library O} (K : KernelModel O)
  (h : Product.Laws (K.restrict (Product.sig L)) (.arr .bool .bool) .bool)

open scoped Lem.Shallow in
/-- The unavailable name still resolves at its original higher-order scheme. -/
theorem pairBy_type :
    let k := Lem.Library.Basic.Op.pairBy.key
    let ns := Elaboration.publicNames (linked B q).development.exports
    ((ns.resolve default k).toOption.map fun x => (x.val, ns.unavailable x.val)) =
      some (k, some Lem.Library.Basic.Op.pairBy.scheme) := by lem_rfl

/-- Both original typed claims use precisely the inspected global and
the constructor in the linked world. -/
theorem parsed (v : Bool) : (claim B q v).term = expected (eqRef B q) v :=
  Proofs.Logic.HOL4.FromLem.Basic.parsed B q v

theorem realized : Lem.Library.Basic.Op.structural.Realized (linked B q).development.world.frame :=
  Proofs.Logic.HOL4.FromLem.Basic.realized B q

/-- The imported equality gives the parsed wrapper its law on every
pointed function space, including those with no executable equality. -/
theorem same_true (δ : Core.TyEnv 2) (f g : (δ 0).carrier → (δ 1).carrier) :
    (same B q).apply δ f g = true ↔ f = g :=
  Proofs.Logic.HOL4.FromLem.Basic.same_true B q δ f g

theorem function_agrees (M : Model (Product.sig L)) (σ : Fin 2 → Ty O 0) :
    HEq ((functionDecl L).meaning M σ) ((same B q).apply (params M.families σ)) :=
  Proofs.Logic.HOL4.FromLem.Basic.function_agrees B q M σ

/-- The equation at this instance is necessary and sufficient for agreement
of the entire generated function. Pair laws and standard carriers are unnecessary. -/
theorem function_kernel_iff (ν : @HOL.FreeEnv _ K.families.toHOL) (σ : Fin 2 → Ty O 0) :
    letI := K.families.toHOL
    letI := K.terms
    let d := functionDecl L
    (∃ f, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (d.ref (Γ := []) σ).lower.tm
      (d.scheme.type.subst σ).lower f ∧ HEq f ((same B q).apply (params K.families σ))) ↔
        (kernelRoom O).Sat (.mk K) (d.equation σ).lower :=
  (functionDecl L).eval_heq_iff (Γ := []) K σ
    (function_agrees B q ((K.restrict (functionDecl L).target).reduct (functionDecl L).inclusion) σ)
    ν (@HOL.emptyBoundEnv _ K.families.toHOL)

theorem run_value (v : Bool) : (claim B q v).run = v :=
  Proofs.Logic.HOL4.FromLem.Basic.run_value B q v

include h in
/-- A direct evaluation judgment for the native terms. The only import
hypotheses are the three pair laws at this one instance. -/
theorem linked_kernel (ν : @HOL.FreeEnv _ K.families.toHOL) (v : Bool) :
    letI := K.families.toHOL
    letI := K.terms
    HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (native L v).lower.tm .boolTy (claim B q v).run :=
  Proofs.Logic.HOL4.FromLem.Basic.linked_kernel B q K h ν v

include h in
theorem room_iff (V : Family.Supply) (v : Bool) :
    (kernelRoom O).Sat (.mk K) (native L v).lower ↔
      Family.family.holds ⟨_, (linked B q).development.world.runtime⟩ (Family.claim V (claim B q v)) := by
  let _ := K.families.toHOL
  rw [sat_lower, Family.claim_run_iff]
  exact Iff.of_eq (congrArg (· = true) ((Term.eval_lower_iff _ K _ _ _).1 (linked_kernel B q K h HOL.defaultFreeEnv v)))

/-- Exact entailment from the three equations. Separation supplies a
model witnessing failure for the negative label. -/
theorem entails_iff (sep : L.Separated) (v : Bool) :
    (kernelRoom O).Entails {(Product.equations L (.arr .bool .bool) .bool).lower}
      (native L v).lower ↔ (claim B q v).run = true :=
  Proofs.Logic.HOL4.FromLem.Basic.entails_iff B q v sep

end Checked

variable {O : TypeOps} {L : Library O} (K : KernelModel O)
  (h : Product.Laws (K.restrict (Product.sig L)) (.arr .bool .bool) .bool)

/-- One expansion realizes every instance of the wrapper and all pair equations. -/
theorem function_models (sep : L.Separated) :
    ∃ M : Model (functionDecl L).target,
      (∀ σ, ((functionDecl L).equation σ).closed M = true) ∧
      (∀ A B, (Product.equations L A B).closed (M.reduct (functionDecl L).inclusion) = true) := by
  obtain ⟨N, ok⟩ := Product.consistent sep
  exact ⟨(functionDecl L).expand N, (functionDecl L).expand_models N, by rw [Definition.reduct_expand]; exact ok⟩

/-! ## Specialization to full quantification -/

theorem parsed (v : Bool) : (claim v).term = expected eqRef v :=
  Checked.parsed basis (full .unit) v

theorem realized : Lem.Library.Basic.Op.structural.Realized linked.development.world.frame :=
  Checked.realized basis (full .unit)

theorem run_value (v : Bool) : (claim v).run = v :=
  Checked.run_value basis (full .unit) v

example : yes.Holds := run_value true
example : ¬no.Holds := Bool.eq_false_iff.mp (run_value false)

private def streamTest : Core.TyEnv 2 := fun i =>
  if i.val = 0 then ⟨Nat → Bool, fun _ => false⟩ else ⟨Bool, false⟩

/-- No enumeration of the functions from the naturals to Booleans is needed. -/
example (f g : (Nat → Bool) → Bool) :
    (Checked.same basis (full .unit)).apply streamTest f g = true ↔
      ∀ x, f x = g x :=
  (Checked.same_true basis (full .unit) streamTest f g).trans ⟨congrFun, funext⟩

include h in
theorem linked_kernel (ν : @HOL.FreeEnv _ K.families.toHOL) (v : Bool) :
    letI := K.families.toHOL
    letI := K.terms
    HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (native L v).lower.tm .boolTy (claim v).run :=
  Checked.linked_kernel basis (full .unit) K h ν v

include h in
theorem room_iff (V : Family.Supply) (v : Bool) :
    (kernelRoom O).Sat (.mk K) (native L v).lower ↔
      Family.family.holds ⟨_, (Checked.linked basis (full .unit)).development.world.runtime⟩ (Family.claim V (claim v)) :=
  Checked.room_iff basis (full .unit) K h V v

theorem entails_iff (sep : L.Separated) (v : Bool) :
    (kernelRoom O).Entails {(Product.equations L (.arr .bool .bool) .bool).lower}
      (native L v).lower ↔ (claim v).run = true :=
  Checked.entails_iff basis (full .unit) sep v

/-- Ignoring the first component gives a well-typed, incorrect replacement. -/
example (M : Model (Product.sig L)) (h : Product.Laws M .bool .bool) :
    (Product.byT L .bool .bool).closed M (fun _ _ => true) ((eqT .bool).closed M) ≠
      (eqT (Product.prod L .bool .bool)).closed M := fun e =>
  Bool.false_ne_true ((((h.by_eq_iff _ _).mp e).1 false true).mp rfl)

end Silmaril.Logic.HOL4.FromLem.Basic.Source
