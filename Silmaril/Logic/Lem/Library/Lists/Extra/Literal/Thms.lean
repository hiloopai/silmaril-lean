module

public import Silmaril.Logic.Lem.Library.Lists.Extra.Literal.Defs
public import Silmaril.Logic.Lem.Elaboration.World.Thms
import Silmaril.Proofs.Logic.Lem.Library.Lists.Extra.Literal

/-! # Values and domains of the parsed head and tail functions -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Extra.Literal
open Core Elaboration

/-- A successful publication of the scalar import suffices, even for
a re-export with a different public spelling. -/
theorem failure_point {t ss path} (d : Standard.Linked t ss)
    (f : Shallow.Value d.development path Scalar.failScheme)
    (key : f.key = Adapter.Symbol.failwith.key) (job : d.development.files.jobs.any publishesFailure)
    (τ : TyEnv 1) (m : @Val _ d.prepared.types τ Scalar.string) : f.apply τ m = (τ 0).point :=
  Proofs.failure_point d f key job τ m

variable (isa : Bool) (δ : TyEnv 1)

theorem linked_ok : Standard.linkSources (target isa) _ = .ok (project isa) :=
  files.standard_ok _

/-- The failure directive and both list printers are still recorded. -/
theorem foreign_sites : (project isa).foreignSites.length = 3 := Proofs.foreign_sites isa

theorem head_value : (hd isa).apply δ = Extra.head (δ 0).point :=
  Proofs.head_value isa δ

theorem tail_value : (tl isa).apply δ = @List.tail (δ 0).carrier :=
  Proofs.tail_value isa δ

theorem head_nonempty (xs : List (δ 0).carrier) (h : xs ≠ []) :
    (hd isa).apply δ xs = xs.head h :=
  (congrFun (head_value isa δ) xs).trans (Extra.head_eq _ xs h)

theorem reconstruct_iff (xs : List (δ 0).carrier) :
    (hd isa).apply δ xs :: (tl isa).apply δ xs = xs ↔ xs ≠ [] := by
  rw [head_value, tail_value]
  cases xs <;> simp [Extra.head]
  rfl

/-- HD and List.hd determine the result on a cons. The value on nil
is the only possible obstruction to unconditional agreement. -/
theorem completion_iff (f : List (δ 0).carrier → (δ 0).carrier) (cons : ∀ x xs, f (x :: xs) = x) :
    (hd isa).apply δ = f ↔ f [] = (δ 0).point := by
  rw [head_value]
  exact ⟨fun h => congrFun h.symm [], fun h => funext fun xs => by cases xs <;> simp [Extra.head, h, cons]⟩

/-- The designated polymorphic values persist on the same symbols
through any checked extension. -/
theorem after {v : World} (e : Extension (project isa).development.world v) :
    let M := v.runtimeAt (e.types_eq.trans (project isa).development.files.extension.types_eq)
    M _ (e.hom _ (hd isa).symbol) δ = Extra.head (δ 0).point ∧
      M _ (e.hom _ (tl isa).symbol) δ = @List.tail (δ 0).carrier := by
  have h := e.runtimeAt_reduct (project isa).development.files.extension.types_eq
  exact ⟨(congrFun (congrFun (congrFun h _) (hd isa).symbol) δ).trans (head_value isa δ),
    (congrFun (congrFun (congrFun h _) (tl isa).symbol) δ).trans (tail_value isa δ)⟩

example : (hd isa).apply (fun _ => ⟨Bool, false⟩) ≠ Extra.head true := by
  rw [head_value]
  exact fun h => Bool.false_ne_true (congrFun h [])

variable {isa : Bool} {I : TypeModel} (M : Model (world isa).frag)

variable (std : M.reduct (world isa).lists = Core.Lists.model)

include std in
/-- Characterize the interpretations of *both* printed symbols. No
equation for HD on the empty list is included. -/
theorem equations_iff :
    (∀ j δ, (sides isa j).1.value M δ = (sides isa j).2.value M δ) ↔ Completion M :=
  Proofs.equations_iff M std

include std in
theorem isabelle_iff :
    (∀ j, ToIsabelle.family.holds ⟨I, M⟩ (isabelleStmt isa j)) ↔ Completion M :=
  Proofs.isabelle_iff M std

open HOL4.FromLem
variable {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}

/-- Reflection is at a ground type instance. A single signature need
not express all pointed types. -/
theorem hol4_instance (L : Link B (world isa).frag S) (N : HOL4.Model S)
    (st : HOL4.FromLem.Standard B N.families) (ag : Agrees L M N) (j : Clause) (σ : Fin 1 → HOL4.Ty O 0) :
    (HOL4.room S).Sat (.mk N) (hol4Stmt L j σ) ↔
      (sides isa j).1.value M (params N.families σ) = (sides isa j).2.value M (params N.families σ) :=
  Proofs.hol4_instance M L N st ag j σ

theorem listsLaw (isa : Bool) :
    @Model.reduct (types isa) _ _ (world isa).lists (runtime isa) = @Core.Lists.model (types isa) :=
  Proofs.listsLaw isa

theorem completed (isa : Bool) : @Completion isa (types isa) (runtime isa) :=
  Proofs.completed isa

theorem isabelle (j : Clause) :
    ToIsabelle.family.holds ⟨types true, runtime true⟩ (isabelleStmt true j) :=
  (@isabelle_iff true _ (runtime true) (listsLaw true)).mpr (completed true) j

theorem hol4_model (L : Link B (world false).frag S) (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (types false) B N.families ∧
      Agrees L (runtime false) N ∧ ∀ j σ, (HOL4.room S).Sat (.mk N) (hol4Stmt L j σ) :=
  Proofs.hol4_model L sep inj

end Silmaril.Logic.Lem.Library.Lists.Extra.Literal
