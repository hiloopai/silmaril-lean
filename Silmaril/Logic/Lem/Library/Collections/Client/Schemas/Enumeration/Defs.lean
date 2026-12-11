module

public import Mathlib.Data.List.Permutation
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Equations.Thms
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Lex.Thms
public import Silmaril.Logic.Lem.Library.Lists.Equality.Saved.Thms
public import Silmaril.Logic.Lem.Library.Lists.Sorting.Check.Thms

/-! # Actual order dictionaries and operands of finite collection claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
open Core Elaboration Literals Equations Ordered.Consumer
open Lists.Inline.Literal (ident)
open Standard.VerifiedTargets.Emitted.Comparison (cond Match match?)

variable {w : World} {d n : Nat} {Γ : Ctx n d}

abbrev Inputs := Standard.VerifiedTargets.Emitted.Order.Inputs
abbrev triple {n} (a : Ty n) := a.arr (a.arr result)
abbrev fields {n} (a : Ty n) : Fin 5 → Ty n := Fin.cases (triple a) (fun _ => Basic.cmpTy a)
abbrev ord {n} (a : Ty n) := Classes.Dictionary.type (fields a)
abbrev ordinaryTy := Ty.bool.arr ((ord Var).arr (Pred.arr Var.list))
abbrev sortTy := (ord Var).arr (Var.list.arr Var.list)
abbrev setCmpTy := Ty.bool.arr ((ord Var).arr (triple Pred))
abbrev genericTy := (Basic.cmpTy Var).arr ((Basic.cmpTy Var).arr (triple Var))

def first {a : Ty n} (D : Term w.frag Γ (ord a)) : Term w.frag Γ (triple a) :=
  Classes.Dictionary.project (ts := fields a) w.data D 0

def weak {a : Ty n} (D : Term w.frag Γ (ord a)) : Term w.frag Γ (Basic.cmpTy a) :=
  Classes.Dictionary.project (ts := fields a) w.data D 2

def generic (T : Inputs w) : Body w.frag ⟨1, genericTy⟩ :=
  .lam (.lam (.lam (.lam (cond (lem_app% (.var 3) [.var 1, .var 0]) (Ordered.Lex.tag T .lt)
    (cond (lem_app% (.var 2) [.var 1, .var 0]) (Ordered.Lex.tag T .eq) (Ordered.Lex.tag T .gt))))))

def setCmp {key} (q : Ordered.Consumer.Checked w key) : Body w.frag ⟨1, setCmpTy⟩ :=
  .lam (.lam (.app (ident _ q.consumer.sym) (first (a := Var) (.var 0))))

abbrev Generic (T : Inputs w) := Match ["Basic_classes", "genericCompare"] (generic T)
abbrev Selected {key} (q : Ordered.Consumer.Checked w key) := Match ["Set_extra", "setCompare"] (setCmp q)

def selected? {key} (q : Ordered.Consumer.Checked w key) : Option (Selected q) :=
  match? _ (setCmp q)

def applied {T : Inputs w} (g : Generic T) (lt eq : Closed w (Basic.cmpTy .nat)) : Closed w (triple .nat) :=
  lem_app% (Term.global ⟨_, g.sym, fun _ => .nat⟩) [lt, eq]

def sort (f : Lists.Sorting.Check.SortingRef w "insertSortBy") : Body w.frag ⟨1, sortTy⟩ :=
  .lam (.app (ident _ f.val.sym) (weak (a := Var) (.var 0)))

def holBody (s : Lists.Inline.Check.Symbol w ["Sorting", "sort"] sortTy)
    (u : Symbol w .toList) : Body w.frag ⟨1, ordinaryTy⟩ :=
  .lam (.lam (.lam (lem_app% (ident _ s.sym) [.var 1, lem_app% (inst u) [.var 2, .var 0]])))

def isaBody (u : Symbol w .ordered) : Body w.frag ⟨1, ordinaryTy⟩ :=
  .lam (.lam (.app (inst u) (weak (a := Var) (.var 0))))

abbrev nums : TyEnv 1 := fun _ => ⟨Nat, 0⟩
abbrev natLe (x y : Nat) := decide (x ≤ y)
abbrev natCmp := compare (α := Nat)
abbrev toOrd := ["Set_extra", "toOrderedList"]

def unordered (u : Symbol w .toList) (z : Closed w .bool) (x : SetTerm w) : Closed w (.list .nat) :=
  lem_app% ((ref u .nat).term rfl) [z, x]

def size (u : Symbol w .size) (z : Closed w .bool) (x : SetTerm w) : Closed w .nat :=
  lem_app% ((ref u .nat).term rfl) [z, x]

def orderedList (u : Lists.Inline.Check.Symbol w toOrd ordinaryTy) (z : Closed w .bool)
    (D : Closed w (ord .nat)) (x : SetTerm w) : Closed w (.list .nat) :=
  let f : Ref w.frag 0 := ⟨_, u.sym, fun _ => .nat⟩
  lem_app% (f.term rfl) [z, D, x]

def literal (L : LogicLib w) (xs : Items w) : Closed w (.list .nat) :=
  letI := w.types; L.literal .nat xs

abbrev ListBasis (w : World) := @Pattern.Includes w.types _ _ w.runtime (@Pattern.Primitives.model w.types)

def alternatives (L : LogicLib w) (k : Codec w) (P : ListBasis w) (xss : List (Items w)) :
    Closed w (set (.list .nat)) :=
  letI := w.types
  .app k.write (L.setLiteral (.list P k.naturals) (xss.map (literal L)))

def numbers (xs : Items w) : List Nat := xs.map value

/-- Finiteness belongs to the operand. The order is the third method
of the actual dictionary and is required to be a weak linear order. -/
def Ordinary (h : Carriers w.types) (u : Lists.Inline.Check.Symbol w toOrd ordinaryTy) : Prop :=
  ∀ (δ : TyEnv 1) (z : Bool) (D : @Val 1 w.types δ (ord Var)) (x : @Val 1 w.types δ Pred)
    (fin : (h.elts δ Var x).Finite) (le : (δ 0).carrier → (δ 0).carrier → Bool),
    D.2.2.1 = le → Std.Total (Lists.Sorting.R le) → IsTrans _ (Lists.Sorting.R le) →
      Std.Antisymm (Lists.Sorting.R le) → u.value δ z D x = Sets.ordered fin le

abbrev Conversion (h : Carriers w.types) := {u : Lists.Inline.Check.Symbol w toOrd ordinaryTy // Ordinary h u}

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
