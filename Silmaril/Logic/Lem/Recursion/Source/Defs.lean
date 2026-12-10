module

public import Silmaril.Logic.Lem.Elaboration.Layout.Defs
public import Silmaril.Logic.Lem.Recursion.Demand.Thms
public import Silmaril.Logic.Lem.Recursion.Thms

/-! # A recursive declaration at a Lem linker scope

The declarations share a namespace. Ordinary expression elaboration sees
their types before the implementation of any of the functions is installed.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core
open Elaboration (Scope World Entry)

abbrev Binding := Surface.Binding Surface.Expr

def name (b : Binding) : String :=
  match b.head with
  | .function x _ => x.val
  | .value _ => ""

def index (s : Scope) (xs : List String) (key : Elaboration.Key) : Option (Fin xs.length) :=
  (List.finRange xs.length).find? fun i => s.key (xs.get i) == key

/-- Consume the existing monomorphic arrow signature of each fresh name.
The index check also excludes duplicate identities. -/
structure Member (w : World) (s : Scope) (xs : List String) (i : Fin xs.length) where
  dom : Ty 0
  cod : Ty 0
  spec : s.pending.lookup (xs.get i) = some ⟨[], .arr dom cod⟩
  fresh : w.lookup (s.key (xs.get i)) = none
  unbound : xs.get i ∉ s.defined ∧ xs.get i ∉ s.aliases
  slot : index s xs (s.key (xs.get i)) = some i
  visible : s.visible.values.lookup (xs.get i) = some (s.key (xs.get i))

structure Header (w : World) (s : Scope) (bs : List Binding) where
  names : List String
  nonempty : names ≠ []
  covers : ∀ b ∈ bs, name b ∈ names
  member : ∀ i, Member w s names i

variable {w : World} {s : Scope} {bs : List Binding}

namespace Header

variable (h : Header w s bs)

def sig : Signature 0 h.names.length := ⟨fun i => (h.member i).dom, fun i => (h.member i).cod⟩

def bindings (i : Fin h.names.length) : List Binding :=
  bs.filter fun b => name b == h.names.get i

def symbol (i : Fin h.names.length) : Entry h.sig.fragment :=
  ⟨h.sig.scheme i, .fn i⟩

def entry (i : Fin h.names.length) : Entry (w.frag.sum h.sig.fragment) :=
  (h.symbol i).map Hom.right

def lookup (key : Elaboration.Key) : Option (Entry h.sig.fragment) :=
  (index s h.names key).map h.symbol

/-- Retain reservations during rank-one inference, but authorize no
external expression rules on a provisional recursive table. -/
def restricted (r : Elaboration.Rules) : Elaboration.Rules :=
  {target := r.target, reserved := r.reserved}

/-- Used only to typecheck expressions. Group values are replaced
after termination checking. -/
def declarations : World where
  frag := w.frag.sum h.sig.fragment
  data := w.data.comp Hom.left
  lists := w.lists.comp Hom.left
  lookup key := match h.lookup key with
    | some c => some (c.map Hom.right)
    | none => (w.lookup key).map (Entry.map Hom.left)
  model := fun [_] => w.model.sum (fun ty _ δ => (ty.body.denote δ).point)
  types := w.types
  runtime := @Model.sum w.types _ _ w.runtime (fun ty _ δ => (@Ty.denote _ w.types δ ty.body).point)
  rules := w.rules.map restricted
  dataLaw on := w.dataLaw (by simpa using on)
  listsLaw on := w.listsLaw (by simpa using on)
  basis r hr := by
    have eq : r.basis w.types = Elaboration.Basis.empty w.types := by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
      rfl
    rw [eq]
    let _ := w.types
    exact ⟨fun _ c => Empty.elim c, by funext _ c; exact Empty.elim c⟩

end Header

/-- Only the four disjoint patterns already implemented by `Rules`. -/
inductive Pattern : Ty 0 → Type where
  | zero : Pattern .nat
  | succ (x : String) : Pattern .nat
  | nil {a : Ty 0} : Pattern (.list a)
  | cons {a : Ty 0} (head tail : String) : Pattern (.list a)

namespace Pattern

variable {a : Ty 0}

inductive Reads (ns : Elaboration.Namespace) : {a : Ty 0} → Surface.PatternNode → Pattern a → Prop where
  | zero (text) : Reads ns (.lit (.num text 0)) .zero
  | succ (x) : Reads ns (.add x 1) (.succ x.val)
  | nil {a : Ty 0} : Reads ns (.list []) (.nil (a := a))
  | cons {a : Ty 0} {h t x y} : Elaboration.simple h = some (x, none) →
      Elaboration.simple t = some (y, none) → x.val ≠ y.val →
      Reads ns (.cons h t) (.cons (a := a) x.val y.val)
  | paren {a : Ty 0} {r : Pattern a} {p} : Reads ns p.val r → Reads ns (.paren p) r
  | typed {a : Ty 0} {r : Pattern a} {p ty} : Elaboration.TypeIn ns [] ty.val a →
      Reads ns p.val r → Reads ns (.typed p ty) r

def locals : Pattern a → List String
  | .zero | .nil => []
  | .succ x => [x]
  | .cons x y => [y, x]

def ctx (p : Pattern a) : Ctx 0 p.locals.length :=
  match p with
  | .zero | .nil => Fin.elim0
  | .succ _ => one .nat
  | .cons (a := t) .. => (one t).push (.list t)

def term (p : Pattern a) : Term builtins p.ctx a :=
  match p with
  | .zero => (Data.numeral 0).map Hom.left
  | .succ _ => show Term builtins (one .nat) .nat from .app (Data.succ.map Hom.left) (.var 0)
  | .nil => (Lists.nil _).map Hom.right
  | .cons (a := t) .. =>
      show Term builtins ((one t).push (.list t)) (.list t) from
        .app (.app ((Lists.cons t).map Hom.right) (.var 1)) (.var 0)

def Head (ns : Elaboration.Namespace) (b : Binding) (p : Pattern a) : Prop :=
  ∃ x arg, b.head = .function x [arg] ∧ Reads ns arg.val p

end Pattern

variable {a b : Ty 0}

/-- The original annotated RHS has a derivation in the ordinary linker.
The recursive body is a certified reification of exactly that Core term. -/
structure Row (h : Header w s bs) (src : Binding) (p : Pattern a) (b : Ty 0) where
  head : p.Head s.visible src
  binders : ∀ x ∈ p.locals, s.visible.constructorAt [x] = none
  rhs : Elaboration.Checked h.declarations s.visible [] p.locals p.ctx
    (Elaboration.annotate src.annotation src.body).val b
  body : Body w.frag h.sig p.ctx b
  demand : Demand w.data h.sig rhs.term body

def Row.clause {h : Header w s bs} {src : Binding} {p : Pattern a} (r : Row h src p b) :
    Clause w.frag h.sig a b :=
  ⟨_, p.ctx, p.term, r.body⟩

def Corresponds (h : Header w s bs) (src : Binding) (c : Clause w.frag h.sig a b) : Prop :=
  ∃ (p : Pattern a) (r : Row h src p b), r.clause = c

/-- The source clauses for each name correspond one-for-one, in order,
to the static clause list. Installation requires the structural proof. -/
structure Accepted (w : World) (s : Scope) (bs : List Binding) where
  header : Header w s bs
  group : Group w.frag header.sig
  source : ∀ i, List.Forall₂ (Corresponds header) (header.bindings i) (group.rules i).clauses
  checked : group.structural = true

def Accepted.world (q : Accepted w s bs) : World :=
  {q.header.declarations with
    model := fun [_] => q.group.checkedExtend q.checked w.model
    runtime := @Group.checkedExtend w.types _ _ _ _ q.group q.checked w.runtime
    rules := w.rules
    dataLaw := w.dataLaw
    listsLaw := w.listsLaw
    basis := fun r hr =>
      letI := w.types
      Elaboration.includeThrough (N := w.runtime) ⟨Hom.left, rfl⟩ (w.basis r hr)}

/-- A source clause gives an equation for its own named symbol in the
installed world. The RHS is the linker's original term, before reification. -/
def Accepted.Defines (q : Accepted w s bs) (src : Binding) : Prop :=
  ∃ (i : Fin q.header.names.length) (p : Pattern (q.header.sig.dom i))
    (r : Row q.header src p (q.header.sig.cod i)),
    name src = q.header.names.get i ∧
    q.world.lookup (s.key (name src)) = some (q.header.entry i) ∧
    r.clause ∈ (q.group.rules i).clauses ∧
    Elaboration.Lowers q.world s.visible [] p.locals p.ctx
      (Elaboration.annotate src.annotation src.body).val (q.header.sig.cod i) r.rhs.term.erase ∧
    ∀ (I : TypeModel) (δ : TyEnv 0),
      letI := I
      ∀ (old : Model w.frag), old.reduct w.data = Data.model → ∀ ρ : Env δ p.ctx,
        let N := q.group.checkedExtend q.checked old
        N _ (.inr (.fn i)) δ (p.term.eval builtinModel δ ρ) = r.rhs.term.eval N δ ρ

end Silmaril.Logic.Lem.Recursion.Source
