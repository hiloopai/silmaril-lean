module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Formals
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Signature

/-! # Record field directives in the source linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target}

/-- The subject is a field descriptor. Neither an ordinary value at the
same path nor its replacement participates in the lock. -/
def locked (t : Surface.Target) (ns : Namespace) (p : Surface.Path) (k : Key) : Bool :=
  (sources ns p k).any fun
    | .directive (.termRep dst .field ..) => t == dst
    | _ => false

def inputs (g : Shape.Binding) (sig : Signature) (xs : List Surface.Name) :=
  (g.at? sig.scheme).bind (openFormals xs (.start sig.result) (.empty _))

/-- A complete selector, including the record argument, anchored in
the allocated datatype and its source grouping. -/
structure Subject (P : Datatype.Adapter.Prepared) (t : Surface.Target) (s : Scope)
    (p : Surface.Path) (xs : List Surface.Name) (rep : Surface.TermRep) where
  key : Key
  found : s.visible.fieldAt (components p) = some key
  selector : Datatype.Adapter.FieldSignature P s.visible p
  shape : Shape.Binding
  source : s.visible.HasSelector p shape
  sig : Signature
  scheme : sig.scheme = selector.scheme
  grouped : shape.scheme = sig.scheme
  operands : operandsOK .field (arity sig.result) xs rep
  formals : formalsOK s.visible (xs.map variablePattern)
  args : Opened xs (.start sig.result)
  opening : inputs shape sig xs = some args
  free : locked t s.visible p key = false

/-- These forms carry no Lem body. In particular, an empty field slot
cannot turn an unrelated value into an unavailable signature. -/
def tokenOnly : Surface.TermRep → Bool
  | .operator .. | .undefined | .replacement ⟨_, .backend _⟩ => true
  | _ => false

inductive IsDirective : Surface.DeclNode → Prop where
  | ascii {ts p name} : IsDirective (.directive (.asciiRep ts .field p name))
  | term {dst p xs rep} : IsDirective (.directive (.termRep dst .field p xs rep))

/-- All three jobs preserve the frame. For an expression the declaration
step requires the common checker to lower the uncurried RHS beneath its written formals. -/
inductive Step (P : Datatype.Adapter.Prepared) (t : Surface.Target) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Frame → List (DeclPremise w.frag) → Prop where
  | ascii {ts p name k} : active t (.directive (.asciiRep ts .field p name)) →
      s.visible.fieldAt (components p) = some k → simpleAscii name →
      Step P t w s (.directive (.asciiRep ts .field p name)) (annotateKey k) w []
  | external {dst p xs rep} (q : Subject P t s p xs rep) : (t == dst) → tokenOnly rep →
      Step P t w s (.directive (.termRep dst .field p xs rep)) (annotateKey q.key) w []
  | typed {dst p xs rhs} (q : Subject P t s p xs (.replacement rhs)) (b : q.args.input.Code w.frag) :
      (t == dst) → tokenOnly (.replacement rhs) = false → Step P t w s (.directive (.termRep dst .field p xs (.replacement rhs)))
        (annotateKey q.key) w [q.args.input.premise s.visible rhs b]

theorem Step.frame_eq {w s node pub v cs} (h : Step P t w s node pub v cs) : v = w :=
  by cases h <;> rfl

/-- Change only declaration steps. In particular the original function
replacement policy and the primitive signature stay intact. -/
def rules (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Rules :=
  { Linker.rules t with
    declarationStep := fun w s d p v cs =>
      Installs t w s d p v cs ∨ Step P t w s d.val p v cs }

def functions (P : Datatype.Adapter.Prepared) (t : Surface.Target) :
    Component (Linker.rules t) (rules P t) P.types :=
  { Component.refl (Linker.rules t) with declarationStep := fun _ _ _ _ _ _ h => Or.inl h }

end Silmaril.Logic.Lem.Directives.Linker.Field
