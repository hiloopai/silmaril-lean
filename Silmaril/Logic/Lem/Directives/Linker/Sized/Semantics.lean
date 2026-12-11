module

public import Silmaril.Logic.Lem.Directives.Linker.Sized.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Binding
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Thms

/-! # Closing the original numeric representation operand in a lexical model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Sized
open Numeric Numeric.Source
open Meaning.Varying (Incoming atModel)
variable {T : Core.TypeModel} {s : Signature} {inner : Locals s} {r : s.params.Ty}

/-- Abstract the operand's value over the declared arguments in source order. -/
def Formals.abstract (ν : Assignment s.params.sizes.length) (δ : Core.TyEnv s.params.types.length)
    (body : Capture.Values T ν δ inner → Capture.Value T ν δ r) :
    {xs : List Surface.Name} → {ls : Locals s} → {a : s.params.Ty} →
      Formals s xs ls a inner r → Capture.Values T ν δ ls → Capture.Value T ν δ a
  | _, _, _, .done, ρ => body ρ
  | _, _, _, .bind h, ρ => letI := Vector.types T; fun x => h.abstract ν δ body (ρ.push x)

namespace Definition
variable {t dst : Surface.Target} {w v : Elaboration.Frame} {scope : Elaboration.Scope}
  {path : Surface.Path} {xs : List Surface.Name} {e : Surface.Expr} {x : String}
  (a : Definition t dst T w v scope path xs e x)

def output : Whole.Export T v (scope.key x) a.sig :=
  letI := Vector.types T
  ⟨a.after, a.realizes.hom, a.found⟩

/-- Exactly one written operand, inspected at every admitted assignment.
The formal locals retain their symbolic domains until specialization. -/
def family : Reconstruction.Whole.Family :=
  .sized (Satisfies a.sig.scheme.ranges) a.source.populated fun ν ok =>
    ⟨a.sig.params.types, Meaning.names a.body.locals, Meaning.context ν a.body.locals, a.body.result.erase ν,
      Meaning.profile scope.visible a.sig ν (Meaning.references w scope.visible a.sig ν (Whole.bare a.sig ν ok))⟩

abbrev Forest := Whole.Trees w scope.visible e.val a.family

/-- Fix the source reading once. The incoming model is independent of this choice. -/
noncomputable def trees : a.Forest :=
  fun i => (Meaning.Varying.read_plain a.before i.property a.body.checked.lowers).choose

noncomputable def value (ys : a.Forest) (M : Incoming w) : a.sig.scheme.Values (Vector.types T) :=
  letI := Vector.types T
  fun ν ok δ => cast (congrArg HOL.Pointed.carrier (a.sig.scheme.body.denote_erase ν δ))
    (a.body.formals.abstract ν δ (fun ρ => (ys ⟨ν, ok⟩).denote (atModel a.before M) δ
      (Meaning.direct ok (Meaning.valuesAt a.before M ok (fun _ => Reconstruction.Expression.noForms)) δ)
      (Meaning.env ν δ _ ρ)) (fun j => j.elim0))

def Computes (ys : a.Forest) (M : Incoming w) (N : Incoming v) : Prop :=
  a.output.value N = a.value ys M

end Definition
end Silmaril.Logic.Lem.Directives.Linker.Sized
