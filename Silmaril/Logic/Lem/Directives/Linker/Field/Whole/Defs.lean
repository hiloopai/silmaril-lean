module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching
public import Silmaril.Logic.Lem.Reconstruction.Expression.Installed

/-! # Original field declarations at an actual Lem installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole
open Core Elaboration Reconstruction
open Reconstruction.Whole (Plan Contract operands)
variable {t : Surface.Target} {P : Datatype.Adapter.Prepared} {w v : World} {s : Scope}
    {d : Surface.Decl} {p : Publication} {ps : List String} {text : String} {n : Nat}

/-- At this transition no direct rule can skip the field check. Every
step must justify the field with the very premises lowered by the linker. -/
def OwnsAt (P : Datatype.Adapter.Prepared) (r : Rules) (w : Frame) (s : Scope)
    (d : Surface.Decl) (p : Publication) (v : Frame) : Prop :=
  ¬ r.declaration w s d p v ∧
    ∀ cs, r.declarationStep w s d p v cs → Step P r.target w s d.val p v cs

/-- A mixed policy may freely handle other declarations. -/
def Owns (P : Datatype.Adapter.Prepared) (r : Rules) : Prop :=
  ∀ w s d p v, IsDirective d.val → OwnsAt P r w s d p v

/-- A backend literal can name one instantiated symbol in the preceding
fragment. Local formals do not affect this assignment. -/
abbrev Assignment := (w : World) → Surface.Target → String → (n : Nat) → Option (Ref w.frag n)

def unassigned : Assignment := fun _ _ _ _ => none

structure Assigned (A : Assignment) (w : World) (t : Surface.Target) (text : String) (a : Ty n) where
  ref : Ref w.frag n
  found : A w t text n = some ref
  typed : ref.type = a

def assign? (A : Assignment) (w : World) (t : Surface.Target) (text : String) (a : Ty n) :
    Option (Assigned A w t text a) :=
  match h : A w t text n with
  | none => none
  | some r => if eq : r.type = a then some ⟨r, h, eq⟩ else none

variable {A : Assignment}

inductive Quoted (A : Assignment) (w : World) (t : Surface.Target) (ps : List String) :
    Expression.Site ps → {n : Nat} → (Fin n → Expression.Site ps) → Type 1 where
  | token {ls Γ text a} : Assigned A w t text a → Quoted A w t ps ⟨ls, Γ, .backend text, a⟩ Fin.elim0

def Assigned.term {a : Ty n} {m} {Γ : Ctx n m} (b : Assigned A w t text a) : Term w.frag Γ a :=
  b.typed ▸ .global b.ref

/-- Transport one literal when the later table chooses the image of
the same symbol and the same type arguments. -/
def Assigned.map {a : Ty n} (b : Assigned A w t text a) (f : Extension w v)
    (same : A v t text n = some (b.ref.map f.hom)) : Assigned A v t text a :=
  ⟨b.ref.map f.hom, same, b.typed⟩

def Quoted.code : Expression.Handler (Quoted A w t ps) (Expression.Site.Code w.frag)
  | _, _, _, .token b, _ => b.term

def Quoted.meaning {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv ps.length) :
    Expression.Handler (Quoted A w t ps) (@Expression.Site.Value _ D δ)
  | _, _, _, .token b, _ => fun _ => letI := D; b.typed ▸ b.ref.eval M δ

def Assigned.tree {ns ls Γ} {a : Ty ps.length} (b : Assigned A w t text a) :
    Expression.Tree w.lookup ns ps (Quoted A w t ps) ls Γ (.backend text) a :=
  .form (.token b) fun i => i.elim0

def family {path xs rep} (q : Subject P t s path xs rep) (X : Expression.Forms q.sig.params) :
    Reconstruction.Whole.Family :=
  let i := q.args.input
  .single ⟨q.sig.params, i.locals, i.ctx, i.result, X⟩

/-- The site fixes the operand, all formals, the full selector scheme
and the checked term or explicitly supplied foreign interpretation. -/
inductive Origin (P : Datatype.Adapter.Prepared) (t : Surface.Target) (A : Assignment)
    (w : World) (s : Scope) : Surface.Decl → Publication → Type 1 where
  | empty {d : Surface.Decl} {p : Publication} : operands d.val = [] →
      Step P t w.frame s d.val p w.frame [] → Origin P t A w s d p
  | quoted {l dst path xs loc text} (q : Subject P t s path xs (.replacement ⟨loc, .backend text⟩)) :
      (t == dst) → Assigned A w t text q.args.input.result →
      Origin P t A w s ⟨l, .directive (.termRep dst .field path xs (.replacement ⟨loc, .backend text⟩))⟩
        (annotateKey q.key)
  | body {l dst path xs rhs} (q : Subject P t s path xs (.replacement rhs)) :
      (t == dst) → tokenOnly (.replacement rhs) = false →
      Checked w s.visible q.sig.params q.args.input.locals q.args.input.ctx rhs.val q.args.input.result →
      Origin P t A w s ⟨l, .directive (.termRep dst .field path xs (.replacement rhs))⟩ (annotateKey q.key)

def Origin.premises : Origin P t A w s d p → List (DeclPremise w.frag)
  | .empty .. | .quoted .. => []
  | .body _ _ _ b => [b.declPremise]

def Origin.plan : Origin P t A w s d p → Plan d
  | .empty h _ => fun i => (Fin.cast (congrArg List.length h) i).elim0
  | .quoted q .. => fun _ => family q (Quoted A w t q.sig.params)
  | .body q .. => fun _ => family q (Expression.Installed w s.visible q.sig.params)

/-- Field jobs preserve the frame. Evaluations in later worlds must use
the homomorphism of the supplied extension, even for a presentation job. -/
def contract (P : Datatype.Adapter.Prepared) (t : Surface.Target) (A : Assignment) : Contract :=
  fun {w v} _ s d p plan => Authorized w v s d p ∧ v.frame = w.frame ∧
    ∃ c : Origin P t A w s d p, c.plan = plan

def Origin.Matches : (c : Origin P t A w s d p) → c.plan.Trees w s → Prop
  | .empty .., _ => True
  | .quoted _ _ b, trees => trees (0 : Fin 1) () = b.tree
  | .body _ _ _ b, trees =>
    let e := trees (0 : Fin 1) ()
    Expression.Derivation.Valid e ∧ e.emit Expression.Installed.code = b.term

def law (P : Datatype.Adapter.Prepared) (t : Surface.Target) (A : Assignment) :
    Contract.Law (contract P t A) :=
  fun {w _ _ s d p} x => ∃ (c : Origin P t A w s d p) (h : x.plan = c.plan), c.Matches (h ▸ x.trees)

/-- Only a written backend expression needs an assignment for whole-source
typing. Infix notation and an unavailable slot have no expression site. -/
def Supplied (P : Datatype.Adapter.Prepared) (t : Surface.Target) (A : Assignment)
    (w : World) (s : Scope) (node : Surface.DeclNode) (p : Publication) : Prop :=
  match node with
  | .directive (.termRep _ .field path xs (.replacement ⟨loc, .backend text⟩)) =>
    ∃ q : Subject P t s path xs (.replacement ⟨loc, .backend text⟩),
      p = annotateKey q.key ∧ Nonempty (Assigned A w t text q.args.input.result)
  | _ => True

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole
