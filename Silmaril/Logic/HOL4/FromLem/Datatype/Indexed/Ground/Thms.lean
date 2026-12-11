module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Thms
public import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Linked.Thms
public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Ground

@[expose] public section

/-! # Qualified HOL4 constructors at a closed set of indexed instances -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground

open Lem
open Lem.Datatype.Adapter (anchor)
open Lem.Datatype.Indexed.Ground (Plan Checked back argsBack member model model_eq)
open Lem.Standard.Variant.Indexed.Ground (schema)

variable {ss : Elaboration.Sources} (src : Lem.Standard.Linked .hol ss)
  {k : Lem.Datatype.Indexed.Schema} (E : Exported src.development.world k)
  {P : Plan k.heads} (C : Checked P k.labels)
  {O : TypeOps} {B : Library O} {S : Signature O} {p : Mapping.Plan}

section Named

variable (b : Bindings C.fields.group anchor p B S)

/-- Install the finite group over the indexed carriers and interpret
all its qualified constructors at once. Earlier nominal heads agree
by construction. The original indexed realization survives. -/
theorem installed (sep : B.Separated) :
    let D := src.development.world.types
    letI := C.regular.install D
    k.labels.Realizes (C.regular.install D) ∧ ∃ N : Model S, Standard B N.families ∧
      Agrees b.link ((model (F := C.fields) (C.regular.agrees D) E.layout (C.regular.realizes D)).reduct
        (includeCtors C.fields.group anchor)) N := by
  intro D
  rw [model_eq]
  exact ⟨C.retains E.layout, realized b C.regular D sep⟩

variable {J : Core.TypeModel} (r : C.fields.group.Realizes J)
  (same : Lem.Datatype.Agrees k.header.old J src.development.world.types)
  (N : Model S) (std : @Standard O J B N.families)
  (σ : Fin 0 → Ty O 0) (ok : Implements b r N σ)
  (i : P.header.Index) (c : C.fields.group.Tag i)

include std ok in
/-- Compare the named HOL4 constant with the original, unspecialized
HOL4 family. The equivalence covers every input at the selected site. -/
theorem constructor (V : Family.Supply) (xs) :
    let δ := params N.families σ
    back same anchor δ E.layout r i (make b N std σ i c xs) =
      build src E.layout V (P.origin i) (P.inst _ i) (P.tags k.group i c)
        (argsBack same anchor δ E.layout r i c xs) := by
  intro δ
  erw [make_eq b r N std σ ok, build_eq src E.layout]
  exact Lem.Datatype.Indexed.Ground.back_make same _ δ _ _ i c xs

include std ok in
/-- The *only* solution of the rebuilding clauses on the named
constructors is the specialization bijection. The algebra maps the
recursive results back through the checked field routes. -/
theorem transport_iff (f : (j : P.header.Index) →
    @Core.Val _ J (params N.families σ) (P.header.self anchor j) → P.Source src.development.world.types j) :
    Equations b N std σ (C.fields.algebra same anchor (params N.families σ) E.layout) f ↔
      f = back same anchor (params N.families σ) E.layout r :=
  ⟨fold_unique b r N std σ ok _ f, fun e => e.symm ▸ fold_equations b r N std σ ok _⟩

include std ok in
/-- Eliminate any original value at this site by the specialized case
function. Branches receive the original indexed tag and arguments. -/
theorem cases {Y : Type} (op : Recursion.Case (ν := anchor) (G := C.fields.group) (I := J) N σ i Y)
    (law : ∀ t xs fs, op (make b N std σ i t xs) fs = fs t xs)
    (x : P.Source src.development.world.types i)
    (f : (t : k.group.Tag (P.origin i)) →
      @Core.Curried.Args _ src.development.world.types _ (P.inst _ i).2
        (k.labels.args (P.origin i) (P.point i).widths t) → Y) :
    let δ := params N.families σ
    let v := E.layout.out (P.origin i) (P.inst _ i) x
    op ((member same anchor δ E.layout r i).symm x)
      (fun t ys => f (P.tags k.group i t) (argsBack same anchor δ E.layout r i t ys)) = f v.1 v.2 := by
  intro δ
  obtain ⟨y, rfl⟩ := (member same anchor δ E.layout r i).surjective x
  erw [Equiv.symm_apply_apply, Recursion.cases_unique b N std σ r ok i op law, Lem.Datatype.Indexed.Ground.split]; rfl

include std ok in
/-- Preservation and reflection for the named constructor signature in
the sorted HOL kernel, with the indexed operations in ground coordinates. -/
theorem kernel_iff (a : Core.Sentence (constructors C.fields.group anchor))
    (τ : Fin a.params → Ty O 0) :
    letI := J
    (kernelRoom O).Sat (.mk N.toKernel) (assertion b.link a τ).lower ↔
      ∀ ρ, a.body.eval ((model same E.layout r).reduct (includeCtors C.fields.group anchor))
        (params N.families τ) ρ = true := by
  let _ := J; rw [sat_lower, Model.restrict_toKernel, model_eq]
  apply assertion_iff std; rintro _ ⟨j,t⟩ ν
  cases Subsingleton.elim ν σ; exact ok j t

end Named

/-- Even an empty initial signature needs a separated type vocabulary.
The checked installation then supplies all the constructor laws. -/
theorem realized {ts : Elaboration.Sources} {d : Lem.Standard.Linked .hol ts} {thy old}
    (u : Generated.Published d (schema C) B thy old p (.empty _)) (sep : B.Separated) :
    ∃ N : Model u.intro.target, @Standard O d.development.world.types B N.families ∧
      ∀ σ, Implements u.intro.bindings u.exported.layout N σ := by
  obtain ⟨D, std⟩ := realize_types sep d.development.world.types
  obtain ⟨N, parent, ok, _⟩ := u.expands (Model.empty D) std
  exact ⟨N, (congrArg Model.families parent).symm ▸ std, ok⟩

variable {ts : Elaboration.Sources} {d : Lem.Standard.Linked .hol ts} {thy old}
  (u : Generated.Published d (schema C) B thy old p S)
  (same : Lem.Datatype.Agrees k.header.old d.development.world.types src.development.world.types)

/-- Arbitrary HOL4 judgments on the specialized anonymous operations.
A missed selector uses the regular field point. -/
theorem judgment_iff (a : Family.family.Assertion C.fields.group.fragment) :
    letI := d.development.world.types
    Family.family.holds (Development.runtime d.development.world) (Family.family.map u.operations.hom a) ↔
      Family.family.holds ⟨_, model same E.layout u.exported.layout⟩ a := by
  let _ := d.development.world.types
  refine (Family.family.plain.sat_map u.operations.hom (Development.runtime _) a).trans ?_
  exact iff_of_eq (congrArg (fun m => Family.family.holds ⟨_, m⟩ a) (u.operations.agrees.trans (model_eq ..).symm))

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground
