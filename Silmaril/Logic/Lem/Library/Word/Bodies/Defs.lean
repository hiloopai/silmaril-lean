module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Context
public import Silmaril.Logic.Lem.Recursion.Spine.Targets

/-! # Checking a ground instance of a literal library binding -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Recursion.Spine Shallow

/-- Retain the parsed binding, including its parameter patterns. -/
def binding? {ss} (f : Parsed ss) (name : String) : Option Recursion.Source.Binding :=
  f.val.findSome? fun file => file.decls.findSome? fun d => match d.val with
    | .value (.plain .all b) | .value (.inline .all b) | .value (.recursive .all [b]) =>
      if Recursion.Source.name b == name then some b else none
    | _ => none

abbrev plain (a : Ty 0) : Signature := ⟨[], a⟩

def scope (b : Recursion.Source.Binding) (a : Ty 0) (signed := false) : Scope :=
  {path := [if signed then "Word" else "List"], visible := visible signed,
   pending := [(Recursion.Source.name b, plain a)]}

namespace Site
variable {base} {s : Representation.Shapes (Scalar.types base)} {t} (v : Site s t)
  (b : Recursion.Source.Binding) (a : Ty 0)

def recur (signed := false) :=
  let sc := scope b a signed
  lowerWith v.world sc (fun ps => synthWith v.world v.hook sc.visible ps 80) b

def folded (signed : Bool) (h : (v.recur b a signed).toOption.isSome) : Body v.world.frag ⟨0,a⟩ :=
  let z := (success _ h).val
  have spec : z.1.sig = plain a := by
    have he := z.1.spec
    simpa [scope] using he.symm
  cast (congrArg (fun x : Signature => Body v.world.frag x.scheme) spec)
    (z.2.body v.world.data v.world.lists)

/-- The unannotated shorten_opt match begins with a polymorphic Nothing.
Supply its expected result when the ordinary compiler checks the rows. -/
def resizeHint {w : World} (hook : ExpressionHook w) : ExpressionHook w := fun ns ps go ls Γ e hint =>
  let pair := match e.val with
    | .cases (some ⟨_, .tuple [⟨_,.ident x⟩, ⟨_,.ident y⟩]⟩) _ =>
      components x == ["new_len"] && components y == ["len"]
    | _ => false
  let hint := if hint.isNone && pair then
    some (.named Representation.maybeHead Datatype.Adapter.anchor (fun _ => .nat)) else hint
  hook ns ps go ls Γ e hint

def check (signed := false) (ns := visible signed) : Check (Body v.world.frag ⟨0,a⟩) := do
  let some (_, rhs) := bindingRhs b | reject b.body.span "expected a function binding"
  let hook := if Recursion.Source.name b == "resizeBitSeq" then resizeHint v.hook else v.hook
  let u ← checkBodyWith 80 v.world hook ns (plain a) rhs
  return u.term

def eval {a : Ty 0} (u : Body v.world.frag ⟨0,a⟩) : @Val 0 (Scalar.types base) empty a :=
  @Term.value _ (Scalar.types base) _ _ v.runtime u empty

/-- The actual elaborated arms with the recursive variable left free.
The list type itself is checked before reading either clause. -/
abbrev Result (signed) := Σ o : Origin v.world (scope b a signed) b, Compiled o.arms

variable {v b a} {signed : Bool} (q : v.Result b a signed)

theorem spec_eq : q.1.sig = plain a := by simpa [scope] using q.1.spec.symm

abbrev carrier (D : TypeModel) (x : Signature) := @Val _ D (fun _ => ⟨Bool,false⟩) x.result

def clause (hb : q.1.elt = .bool) (xs : List Bool) (f : carrier (Scalar.types base) (plain a)) : Prop :=
  letI := Scalar.types base
  let δ := fun _ => ⟨Bool,false⟩
  let g := cast (congrArg (carrier (Scalar.types base)) (spec_eq q).symm) f
  let ys := cast (congrArg (fun u => List (Val δ u)) hb.symm) xs
  q.1.pos.At ys g (q.1.value v.runtime δ g ys)

/-- Memoize the only type assignment of a closed instance. Keep its
whole definition extension, including the saved original typed body. -/
def specialize {D : TypeModel} {a : Ty 0} (f : (δ : TyEnv 0) → @Val 0 D δ a)
    (δ : TyEnv 0) : @Val 0 D δ a :=
  cast (congrArg (fun e => @Val 0 D e a) (Subsingleton.elim empty δ)) (f empty)

theorem specialize_eq {D : TypeModel} {a : Ty 0} (f : (δ : TyEnv 0) → @Val 0 D δ a) :
    specialize f = f := by
  funext δ; rw [Subsingleton.elim δ empty]; rfl

def update (w : World) (N : @Model w.types w.frag) (h : N = w.runtime) : World :=
  letI := w.types
  {w with runtime := N, bodyAt := h.symm ▸ w.bodyAt, inlineAt := h.symm ▸ w.inlineAt,
          observe := h.symm ▸ w.observe,
          dataLaw := by rw [h]; exact w.dataLaw,
          listsLaw := by rw [h]; exact w.listsLaw,
          basis := fun r hr => ⟨(w.basis r hr).hom, by rw [h]; exact (w.basis r hr).agrees⟩}

theorem update_eq (w : World) (N : @Model w.types w.frag) (h : N = w.runtime) :
    update w N h = w := by cases h; rfl

variable (v)

def closedModel {a : Ty 0} (u : Body v.world.frag ⟨0,a⟩) :
    @Model v.world.types (single ⟨0,a⟩)
  | _, .fresh => specialize (@Term.value _ v.world.types _ _ v.world.runtime u)

theorem closed_eq (key : Key) {a : Ty 0} (u : Body v.world.frag ⟨0,a⟩) :
    @Model.sum v.world.types _ _ v.world.runtime (v.closedModel u) = (v.add key u).world.runtime := by
  funext j c; cases c with
  | inl c => rfl
  | inr c => cases c; exact specialize_eq _

def publish (key : Key) {a : Ty 0} (u : Body v.world.frag ⟨0,a⟩) : Site s t :=
  letI := v.world.types
  let N := v.world.runtime.sum (v.closedModel u)
  let z := v.add key u
  have h : N = z.world.runtime := v.closed_eq key u
  let w := update z.world N h
  letI := Scalar.types base
  ⟨w, v.enabled, v.types, ⟨z.ops.hom, by
    change (v.types ▸ N : @Model (Scalar.types base) _).reduct _ = _
    rw [h]; exact z.ops.agrees⟩⟩

theorem publish_eq (key : Key) {a : Ty 0} (u : Body v.world.frag ⟨0,a⟩) :
    (v.publish key u).world = v.world.extend key _ u :=
  update_eq _ _ (v.closed_eq key u)

end Site
end Silmaril.Logic.Lem.Library.Word.Bodies
