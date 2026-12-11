module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching

/-! # Contracts for dictionary-abstracted Lem value definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole
open Core Elaboration Lem.Reconstruction.Expression
open Lem.Reconstruction.Whole (Context Family Plan Contract operands)
open Linked (qualified namedTerm locals)

variable {w v : World} {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel}

/-- Only notes may follow the unique definition in this job. -/
inductive Notes : {w v : World} → Extension w v → Prop where
  | one {w n} : Notes (.note w n)
  | comp {w u v} {f : Extension w u} {g : Extension u v} :
      Notes f → Notes g → Notes (f.comp g)

/-- The term is in the *preceding* fragment. The introduction fixes its syntax
independently of later expansions and re-elaboration. -/
inductive Adds (w : World) (k : Key) (sig : Scheme) (b : Elaboration.Body w.frag sig) :
    {v : World} → Extension w v → Prop where
  | mk {v : World} (fresh : w.lookup k = none) (post : Extension (w.extend k sig b) v) :
      Notes post → Adds w k sig b ((Extension.add w k sig b fresh).comp post)

def Recorded (old now : Adapter.Inventory) : Adapter.Note → Prop
  | .definition k q => old.context.qualified.lookup k = none ∧ now.context.qualified.lookup k = some q
  | .replacement k =>
    old.context.replacements.lookup k = none ∧ now.context.replacements.lookup k = some (Adapter.alternative k)
  | _ => False

/-- All three nonrecursive forms accepted by the class adapter. -/
inductive Written (b : Surface.Binding Surface.Expr) : Surface.DeclNode → Prop where
  | plain {ts} : Written b (.value (.plain ts b))
  | inline {ts} : Written b (.value (.inline ts b))
  | transform : Written b (.value (.transform .all b))

theorem Written.sites {b node} (h : Written b node) : operands node = [b.body] := by cases h <;> rfl

theorem Written.binding {b node} (h : Written b node) : Adapter.binding node = bindingRhs b := by cases h <;> rfl

variable (inc : Component (Adapter.rules t) r D) (f : Extension w v) (s : Scope)
    (d : Surface.Decl) (p : Publication)

/-- Freeze the original binding, qualification and canonical destination.
For a replacement, the destination is the fresh alternative.
The original export survives. Two classes can have identical lowered dictionary types. -/
structure Header where
  on : w.rules = some r
  types : w.types = D
  active : Elaboration.active t d.val
  binding : Surface.Binding Surface.Expr
  written : Written binding d.val
  name : Surface.Name
  rhs : Surface.Expr
  wrap : bindingRhs binding = some (name, rhs)
  sig : Elaboration.Signature
  needs : List (Requirement sig.params.length)
  valid : (qualified sig needs).Valid
  key : Key
  note : Adapter.Note
  destination : Adapter.Destination w s (Adapter.inventory (inc.readNotes on) s.visible) d.val rhs
    (sig.params, qualified sig needs) key p note
  recorded : Recorded (Adapter.inventory (inc.readNotes on) s.visible)
    (Adapter.inventory (inc.readNotes (f.rules_eq.trans on)) s.visible) note

/-- Fixed by the client for the whole contract. Extended forms must
justify lowering and expose the actual lexical child of each lambda. -/
structure Expressions (w : World) (ns : Namespace) (ps : List String) where
  forms : Forms ps
  code : Handler forms (Site.Code w.frag)
  ready : Condition forms w.frag
  exposes : Binding.Exposes forms
  licensed : Licensed w ns code ready

abbrev Profile (r : Elaboration.Rules) (D : TypeModel) :=
  ∀ (w : World), w.rules = some r → w.types = D → ∀ ns ps, Expressions w ns ps

variable {inc f s d p} (x : Header inc f s d p)

abbrev Header.q := qualified x.sig x.needs
abbrev Header.expr (P : Profile r D) := P w x.on x.types s.visible x.sig.params

/-- Reconstruct the entire RHS, with all dictionary parameters in
their original slots. Its abstraction must be the actual added term. -/
structure Body (P : Profile r D) (x : Header inc f s d p) where
  term : Term w.frag x.q.ctx x.sig.result
  added : Adds w x.key x.q.lower (abstractArgs (x.q.domains Ty.param) term) f
  result : Read.Result w s.visible (x.expr P).code (x.expr P).ready
    (Adapter.slots x.q) (locals x.q) x.rhs.val (namedTerm x.q term)

variable {P : Profile r D} {x} (b : Body P x)

def Body.focus := Binding.focus (x.expr P).exposes x.binding x.wrap b.result.tree

def Body.context : Context :=
  ⟨x.sig.params, b.focus.body.locals, b.focus.body.ctx, b.focus.body.type, (x.expr P).forms⟩

/-- A single open rank-one tree ranges over *all* type assignments
and local values. There is no numeric assignment to choose here. -/
def Body.plan : Plan d := fun _ => Family.single b.context

theorem Header.operand (x : Header inc f s d p) (i : Fin (operands d.val).length) :
    (operands d.val).get i = x.binding.body := by
  have h := List.get_mem (operands d.val) i
  simpa only [x.written.sites, List.mem_singleton] using h

def Body.trees : b.plan.Trees w s := fun i _ =>
  (congrArg (fun e : Surface.Expr => b.context.Tree w s.visible e.val) (x.operand i)).symm.mp b.focus.body.tree

def contractWith (inc : Component (Adapter.rules t) r D) (P : Profile r D) : Contract :=
  fun f s d p plan => ∃ (x : Header inc f s d p) (b : Body P x), plan = b.plan

def Body.installation : Lem.Reconstruction.Whole.Installation (contractWith inc P) f s d p :=
  ⟨b.plan, ⟨x, b, rfl⟩, b.trees⟩

/-- Identify the chosen trees of the installation. -/
def lawWith (inc : Component (Adapter.rules t) r D) (P : Profile r D) : Contract.Law (contractWith inc P) :=
  fun {_ _ f s d p} i => ∃ (x : Header inc f s d p) (b : Body P x), i = b.installation

theorem Body.matches : lawWith inc P b.installation := ⟨x, b, rfl⟩

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole
