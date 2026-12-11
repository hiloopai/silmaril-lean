module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Targets
public import Silmaril.Logic.Lem.Directives.Linker.Agreement
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Source

/-! # Original Word bindings and their typed terms

The captured source spans in a full file differ from the spans in a
quotation. Compare the two results of lowering at the same site, retaining
both the full-file lowering derivation and identity of the Core terms.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Shallow
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
set_option maxRecDepth 60000

/-- Untargeted ordinary or inline definitions and singleton recursive groups. -/
def bindings (fs : List Surface.File) (recursive : Bool) : List Recursion.Source.Binding :=
  fs.flatMap fun f => f.decls.filterMap fun d => match recursive, d.val with
    | false, .value (.plain .all b) | false, .value (.inline .all b)
    | true, .value (.recursive .all [b]) => some b
    | _, _ => none

def occurrences (fs : List Surface.File) (recursive : Bool) (name : String) :=
  (bindings fs recursive).filter fun b => boundName? b == some name

/-- Require exactly one original binding and compare symbols, type
instances and binders. Opaque symbols can decline comparison. -/
def inspect {F : Fragment} {a : Ty 0} (fs : List Surface.File) (recursive : Bool) (name : String)
    (cmp : F.SymbolEq) (lower : Recursion.Source.Binding → Check (Body F ⟨0,a⟩)) (term : Body F ⟨0,a⟩) :
    Check {u : Body F ⟨0,a⟩ // u = term ∧
      ∃ b, occurrences fs recursive name = [b] ∧ lower b = .ok u} :=
  match occurrences fs recursive name with
  | [b] =>
    match he : lower b with
    | .error e => .error e
    | .ok u =>
      match Directives.Linker.sameSyntaxWith cmp u.erase term.erase with
      | none => reject b.body.span ("different or incomparable typed body of " ++ name)
      | some e => .ok ⟨u, Term.erase_injective e.down, b, rfl, he⟩
  | _ => reject default ("missing or repeated binding of " ++ name)

/-- Select the canonical owner before comparing top-level bindings. -/
def wordFiles (fs : List Surface.File) := fs.filter (fun f => moduleName f == some "Word")

def signaturesFor (name : String) (fs : List Surface.File) : List Surface.Scheme :=
  (wordFiles fs).flatMap fun f => f.decls.filterMap fun x => match x.val with
    | .spec n none ty => if n.val == name then some ty else none
    | _ => none

def signatureFor (name : String) (ty : Ty 0) (fs : List Surface.File) :
    Check {q // signaturesFor name fs = [q] ∧ SpecifiesIn (visible false) q (plain ty)} :=
  match signaturesFor name fs with
  | [q] => do
    let sig ← signatureIn (visible false) 64 q
    match sig with
    | ⟨⟨[], a⟩,ha⟩ =>
      if h : a = ty then return ⟨q, rfl, h ▸ ha⟩
      else reject q.body.span ("different type for " ++ name)
    | _ => reject q.body.span ("polymorphic type for " ++ name)
  | _ => reject default ("missing or repeated type for " ++ name)

/-- Recognize one monomorphic signature and the corresponding checked
term at the agreed import site. -/
def inspectWord {F : Fragment} {a : Ty 0} (fs : List Surface.File) (name : String)
    (cmp : F.SymbolEq) (lower : Recursion.Source.Binding → Check (Body F ⟨0,a⟩)) (term : Body F ⟨0,a⟩) :
    Check {u : Body F ⟨0,a⟩ // u = term ∧
      (∃ q, signaturesFor name fs = [q] ∧ SpecifiesIn (visible false) q (plain a)) ∧
      ∃ b, occurrences (wordFiles fs) false name = [b] ∧ lower b = .ok u} := do
  let q ← signatureFor name a fs
  let u ← inspect (wordFiles fs) false name cmp lower term
  return ⟨u.val, u.property.1, ⟨q.val, q.property⟩, u.property.2⟩

namespace Operation
variable (d : Operation)

abbrev signatures := signaturesFor d.name
abbrev signature := signatureFor d.name d.ty

theorem signature_checked : (d.signature d.inputs).toOption.isSome := by cases d <;> lem_rfl

def binding := (bindings d.inputs false).head (by cases d <;> exact List.cons_ne_nil _ _)

def names : Operation → Namespace
  | .listBits | .left | .right => padNames
  | .read | .readList => visible true
  | .write | .writeList => writeNames true
  | .unaryOp | .binaryOp => opNames
  | .combine => combineNames
  | _ => visible false

def lower (b : Recursion.Source.Binding) := (d.parent s t).check b d.ty false d.names

theorem original : occurrences (wordFiles d.inputs) false d.name = [d.binding] := by cases d <;> lem_rfl

theorem checked : d.lower s t d.binding = .ok (d.term s t) := by
  cases d <;> exact (success _ _).property

def Lowered (b : Recursion.Source.Binding) :=
  ∃ x rhs, bindingRhs b = some (x,rhs) ∧
    Lowers (d.parent s t).world d.names [] [] Fin.elim0 rhs.val d.ty (d.term s t).erase

theorem lowered : d.Lowered s t d.binding :=
  Proofs.site_checked _ _ _ _ (d.checked s t)

/-- The return value is the term compiled from the input, with evidence
of its type, source occurrence and exact identity. -/
def replay (fs : List Surface.File) :
    Check {u : Body (d.parent s t).world.frag ⟨0,d.ty⟩ // u = d.term s t ∧
      (∃ q, d.signatures fs = [q] ∧ SpecifiesIn (visible false) q (plain d.ty)) ∧
      ∃ b, occurrences (wordFiles fs) false d.name = [b] ∧ d.lower s t b = .ok u} :=
  inspectWord fs d.name (d.parent s t).world.symbolEq (d.lower s t) (d.term s t)

theorem replayed {fs} (h : (d.replay s t fs).toOption.isSome) :
    (∃ q, d.signatures fs = [q] ∧ SpecifiesIn (visible false) q (plain d.ty)) ∧
    ∃ b, occurrences (wordFiles fs) false d.name = [b] ∧ d.Lowered s t b ∧
      (d.parent s t).eval (success _ h).val.val = d.reference s := by
  obtain ⟨e,q,b,hb,hu⟩ := (success _ h).val.property
  rw [e] at hu ⊢
  exact ⟨q, b, hb, Proofs.site_checked _ _ _ _ hu, d.meaning s t⟩

end Operation

namespace Recurrence
variable (r : Recurrence)

def name : Recurrence → String
  | .accumulator => "integerFromBoolListAux"
  | .digits => "boolListFromNatural"
  | .padding => "boolListFrombitSeqAux"

def inputs : Recurrence → List Surface.File
  | .accumulator => Text.integerFromBoolListAux.val
  | .digits => Text.boolListFromNatural.val
  | .padding => Text.boolListFrombitSeqAux.val

def binding : Recurrence → Recursion.Source.Binding
  | .accumulator => aux
  | .digits => digitBinding
  | .padding => padBinding

def names : Recurrence → Namespace
  | .accumulator => visible true
  | .digits => writeNames false
  | .padding => padNames

def lower (b : Recursion.Source.Binding) := functional (r.parent s t) r.names b r.ty

theorem original : occurrences (wordFiles r.inputs) true r.name = [r.binding] := by cases r <;> lem_rfl

theorem checked : r.lower s t r.binding = .ok (r.body s t) := by
  cases r <;> exact (success _ _).property

def Lowered (b : Recursion.Source.Binding) :=
  ∃ (x : Surface.Name) (rhs : Surface.Expr) (z : Term (r.parent s t).world.frag (Ctx.push Fin.elim0 r.ty) r.ty),
    bindingRhs b = some (x,rhs) ∧
    Lowers (r.parent s t).world r.names [] [x.val] (Ctx.push Fin.elim0 r.ty) rhs.val r.ty z.erase ∧
    r.body s t = .lam z

theorem lowered : r.Lowered s t r.binding :=
  Proofs.functional_checked _ _ _ _ (r.checked s t)

def replay (fs : List Surface.File) :=
  inspect (wordFiles fs) true r.name (r.parent s t).world.symbolEq (r.lower s t) (r.body s t)

theorem replayed {fs} (h : (r.replay s t fs).toOption.isSome) :
    ∃ b, occurrences (wordFiles fs) true r.name = [b] ∧ r.Lowered s t b ∧
      ∀ f : Den base r.ty, (r.parent s t).eval (success _ h).val.val f = f ↔ f = r.reference base := by
  obtain ⟨e,b,hb,hu⟩ := (success _ h).val.property
  rw [e] at hu ⊢
  exact ⟨b, hb, Proofs.functional_checked _ _ _ _ hu, r.fixed_iff s t⟩

end Recurrence
end Silmaril.Logic.Lem.Library.Word.Bodies
