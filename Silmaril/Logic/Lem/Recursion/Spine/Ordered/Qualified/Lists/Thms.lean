module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Defs
public import Silmaril.Logic.Lem.Recursion.Targets.Defs
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists

/-! # Original List equations at every dictionary and their two target interpretations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists
open Core
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

variable (isa inlineEq : Bool) (δ : TyEnv 1) (dm : Dict (δ 0).carrier) (xs ys : List (δ 0).carrier)

theorem linked_ok :
    Lem.Standard.linkSources (target isa) (sources inlineEq) (supply inlineEq) = .ok (project isa inlineEq) :=
  (inputs inlineEq).standardWith_ok _

theorem prefix_value :
    (pre isa inlineEq).apply δ dm xs ys = Library.Lists.Equality.isPrefixOf (select isa inlineEq δ dm) xs ys :=
  Proofs.prefix_value ..

theorem distinct_value :
    (nodup isa inlineEq).apply δ dm xs = Library.Lists.Equality.allDistinct (select isa inlineEq δ dm) xs :=
  Proofs.distinct_value ..

/-- The plain signature selects the actual first field, even if the
two fields disagree or neither one obeys equality laws. -/
theorem bare_method : select isa false δ dm = @Library.Lists.Equality.method (types isa false) 1 elt δ dm := rfl

/-- The explicit inline in basic_classes.lem selects structural
equality on both targets. The full predicate interpretation realizes it. -/
theorem selected : Library.Lists.Equality.Structural (select isa true δ dm) :=
  Proofs.selected isa δ dm

private theorem prefix_method {α : Type} (eq : α → α → Bool) :
    (∀ xs ys, Library.Lists.Equality.isPrefixOf eq xs ys = true ↔ xs.IsPrefix ys) ↔
      Library.Lists.Equality.Structural eq :=
  ⟨fun h x y => by simpa [Library.Lists.Equality.isPrefixOf] using h [x] [y],
    Library.Lists.Equality.prefix_iff⟩

private theorem distinct_method {α : Type} (eq : α → α → Bool) :
    (∀ xs, Library.Lists.Equality.allDistinct eq xs = true ↔ xs.Nodup) ↔
      Library.Lists.Equality.Structural eq :=
  ⟨fun h x y => by simpa [Library.Lists.Equality.allDistinct] using (h [x, y]).not,
    Library.Lists.Equality.distinct_iff⟩

theorem prefix_structural_iff :
    (∀ xs ys : List (δ 0).carrier, (pre isa inlineEq).apply δ dm xs ys = true ↔ xs.IsPrefix ys) ↔
      Library.Lists.Equality.Structural (select isa inlineEq δ dm) := by
  have alg := funext fun l => funext fun r => prefix_value isa inlineEq δ dm l r
  rw [alg]
  exact prefix_method _

theorem distinct_structural_iff :
    (∀ xs : List (δ 0).carrier, (nodup isa inlineEq).apply δ dm xs = true ↔ xs.Nodup) ↔
      Library.Lists.Equality.Structural (select isa inlineEq δ dm) := by
  have alg := funext fun l => distinct_value isa inlineEq δ dm l
  rw [alg]
  exact distinct_method _

theorem prefix_iff : (pre isa true).apply δ dm xs ys = true ↔ xs.IsPrefix ys := by
  rw [prefix_value]
  exact Library.Lists.Equality.prefix_iff (selected isa δ dm) xs ys

theorem distinct_iff : (nodup isa true).apply δ dm xs = true ↔ xs.Nodup := by
  rw [distinct_value]
  exact Library.Lists.Equality.distinct_iff (selected isa δ dm) xs

/-- Check both the canonical name and the original qualified scheme
in the class inventory at the end of the common link. -/
theorem Op.identity (o : Op) :
    (o.exported isa inlineEq).key = ["List", o.name] ∧
      (inventory isa inlineEq).context.qualified.lookup ["List", o.name] = some o.qualified := by
  cases isa <;> cases inlineEq <;> cases o <;> constructor <;> lem_rfl

theorem Op.value (o : Op) : (o.exported isa inlineEq).apply δ = o.expected isa inlineEq δ := by
  cases o
  · exact funext fun d => funext fun l => funext fun r => prefix_value isa inlineEq δ d l r
  · exact funext fun d => funext fun l => distinct_value isa inlineEq δ d l

theorem Op.term_value (o : Op) :
    @Term.value _ (types isa inlineEq) _ _ (runtime isa inlineEq) (o.term isa inlineEq) δ = o.expected isa inlineEq δ := by
  let _ := types isa inlineEq
  let r : Ref (world isa inlineEq).frag 1 := ⟨_, (o.exported isa inlineEq).symbol, Ty.param⟩
  exact (eq_of_heq (r.eval_term (Ty.arr dict o.plain).subst_id _ δ (emptyEnv δ))).trans (o.value isa inlineEq δ)

theorem Op.after (o : Op) {v : Elaboration.World} (e : Elaboration.Extension (world isa inlineEq) v) :
    let ref := o.exported isa inlineEq
    v.lookup ["List", o.name] = some ⟨o.qualified.lower, e.hom _ ref.symbol⟩ ∧
      (v.runtimeAt (e.types_eq.trans (project isa inlineEq).development.files.extension.types_eq))
        _ (e.hom _ ref.symbol) δ = o.expected isa inlineEq δ := by
  intro ref
  have h := e.runtimeAt_reduct (project isa inlineEq).development.files.extension.types_eq
  exact ⟨(congrArg v.lookup (o.identity isa inlineEq).1.symm).trans (e.lookup ref.found),
    (congrFun (congrFun (congrFun h _) ref.symbol) δ).trans (o.value isa inlineEq δ)⟩

theorem Op.body_value (o : Op) :
    @Term.value _ (types isa inlineEq) _ _ (runtime isa inlineEq) (o.body isa inlineEq) δ = o.expected isa inlineEq δ := by
  rw [← o.value]
  cases isa <;> cases inlineEq <;> cases o <;> lem_rfl

theorem Op.no_self (o : Op) : ∀ r ∈ ToHOL.refs (o.body isa inlineEq), r.scheme ≠ o.qualified.lower := by
  have h : (ToHOL.refs (o.body isa inlineEq)).all (fun r => decide (r.scheme ≠ o.qualified.lower)) = true := by
    cases isa <;> cases inlineEq <;> cases o <;> lem_rfl
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)

open HOL4.FromLem

theorem Op.hol4_generated (o : Op) :
    letI := types false inlineEq
    Family.read (Family.supply 1) (o.body false inlineEq) o.name (runtime false inlineEq) δ = o.expected false inlineEq δ :=
  letI := types false inlineEq
  (Family.read_eq ..).trans (o.body_value false inlineEq δ)

/-- One realization works simultaneously for the two qualified
exports, all dictionary values and every ground type instance. -/
theorem hol4_model {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (world false inlineEq).frag S) (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (types false inlineEq) B N.families ∧
      Agrees L (runtime false inlineEq) N ∧ ∀ (o : Op) (σ : Fin 1 → HOL4.Ty O 0),
        HEq (((closed L (o.term false inlineEq)).subst σ).closed N) (o.expected false inlineEq (params N.families σ)) := by
  obtain ⟨_, std⟩ := realize_types sep (types false inlineEq)
  obtain ⟨N, rfl, agree⟩ := realize std inj (runtime false inlineEq)
  exact ⟨N, std, agree, fun o σ => (closed_agrees std agree σ _).trans (heq_of_eq (o.term_value false inlineEq _))⟩

theorem isabelle (o : Op) (ρ : HOLLight.TypeValuation.{0}) :
    letI := types true inlineEq
    let h := ToIsabelle.fits (o.body true inlineEq)
    let N := (ToIsabelle.frame (o.body true inlineEq)).model (runtime true inlineEq) δ
    ∀ ν η, h.checked.denote N ρ ν η = ToIsabelle.encode (types true inlineEq) δ ρ h.result (o.expected true inlineEq δ) := by
  let _ := types true inlineEq
  intro h N ν η
  exact (h.denote ν (xs := emptyEnv δ) (fun j => j.elim0)).trans (congrArg _ (o.body_value true inlineEq δ))

end
end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists
