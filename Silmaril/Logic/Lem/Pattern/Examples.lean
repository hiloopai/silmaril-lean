module

public import Silmaril.Logic.Lem.Pattern.Resolver.Thms
public import Silmaril.Logic.Lem.Surface.Thms
public import Silmaril.Logic.Lem.Core.Families.Examples

/-! # A nominal two-constructor family and positional operations on Core's example vectors -/

@[expose] public section

namespace Silmaril.Logic.Lem.Pattern.Examples

open Core
open Core.Examples.Families (vec vectors)

abbrev stringHead : TypeCtor := ⟨[], "string", 0, 0⟩
abbrev packet : TypeCtor := ⟨["Demo"], "packet", 0, 0⟩

@[instance_reducible] def types : TypeModel :=
  (vectors.bind stringHead (fun _ _ => ⟨String, ""⟩)).bind packet
    (fun _ _ => ⟨Option (Nat × Bool), none⟩)

attribute [local instance] types

variable {n d : Nat} {Γ : Ctx n d}

-- A constant function on the empty type-argument vector makes substitution reduce directly.
abbrev text : Ty n := .named stringHead Fin.elim0 (fun _ => .bool)
abbrev pkt : Ty n := .named packet Fin.elim0 (fun _ => .bool)
abbrev payload : Ty n := .prod .nat .bool
abbrev vector (a : Ty n) (k : Nat) : Ty n := .named vec (fun _ => k) (fun _ => a)

inductive Sym : Scheme → Type where
  | str (s : String) : Sym ⟨0, text⟩
  | textEq (s : String) : Sym ⟨0, .arr text .bool⟩
  | empty : Sym ⟨0, pkt⟩
  | tag : Sym ⟨0, .arr payload pkt⟩
  | isEmpty : Sym ⟨0, .arr pkt .bool⟩
  | isTag : Sym ⟨0, .arr pkt .bool⟩
  | args : Sym ⟨0, .arr pkt payload⟩
  | index (k : Nat) (i : Fin k) : Sym ⟨1, .arr (vector (.param 0) k) (.param 0)⟩
  | slice (k start width : Nat) (fits : start + width ≤ k) :
      Sym ⟨1, .arr (vector (.param 0) k) (vector (.param 0) width)⟩

def extra : Fragment := ⟨Sym⟩

def extraModel : Model extra
  | _, .str s, _ => s
  | _, .textEq s, _ => fun (x : String) => decide (x = s)
  | _, .empty, _ => none
  | _, .tag, _ => some
  | _, .isEmpty, _ => Option.isNone
  | _, .isTag, _ => Option.isSome
  | _, .args, _ => fun x => Option.getD x (Nat.zero, false)
  | _, .index _ i, _ => fun xs => xs i
  | _, .slice _ start width fits, _ => fun xs i => xs (sliceIndex start width fits i)

def base := (Data.fragment.sum Primitives.fragment).sum extra

def model : Model base := (Data.model.sum Primitives.model).sum extraModel

def data : Includes model Data.model := ⟨Hom.left.comp Hom.left, rfl⟩
def primitives : Includes model Primitives.model := ⟨Hom.right.comp Hom.left, rfl⟩

def op {s : Scheme} (v : Sym s) (args : Fin s.arity → Ty n) :
    Term base Γ (s.body.subst args) :=
  .global ⟨s, Sum.inr v, args⟩

def stringLiteral (s : String) : Constant model (text : Ty n) where
  value := op (Sym.str s) Fin.elim0
  test u := .app (op (Sym.textEq s) Fin.elim0) u
  law δ ρ u := decide_eq_true_iff (p := (show String from u.eval model δ ρ) = s)

def empty : Constant model (pkt : Ty n) where
  value := op Sym.empty Fin.elim0
  test u := .app (op Sym.isEmpty Fin.elim0) u
  law _ _ _ := Option.isNone_iff_eq_none

def tag : Closed base (.arr payload (pkt : Ty n)) := op Sym.tag Fin.elim0

theorem tag_iff (x : Option (Nat × Bool)) (y : Nat × Bool) :
    x = some y ↔ x.isSome = true ∧ x.getD (0, false) = y :=
  ctor_iff some Option.isSome (fun z => z.getD (0, false))
    (fun _ => ⟨rfl, rfl⟩) (by intro z; cases z <;> simp) x y

def tagView : View model (.ctor (tag (n := n))) where
  test u := .app (op Sym.isTag Fin.elim0) u
  select u := .app (op Sym.args Fin.elim0) u
  law δ ρ u y := tag_iff (u.eval model δ ρ) y

def index (a : Ty n) (k : Nat) (i : Fin k) : Term base Γ (.arr (vector a k) a) :=
  op (Sym.index k i) (fun _ => a)

def slice (a : Ty n) (k start width : Nat) (fits : start + width ≤ k) :
    Term base Γ (.arr (vector a k) (vector a width)) :=
  op (Sym.slice k start width fits) (fun _ => a)

def family (a : Ty n) : VectorFamily model n where
  elem := a
  ty := vector a
  index k i := ⟨index a k i, fun u => .app (index a k i) u, fun _ _ _ => rfl, none⟩
  slice k start width fits :=
    ⟨slice a k start width fits, fun u => .app (slice a k start width fits) u, fun _ _ _ => rfl, none⟩
  ext _ _ _ _ h := funext h
  slice_index _ _ _ _ _ _ _ := rfl

/-- No row is syntactically irrefutable. The two constructor images cover the type. -/
abbrev outer : Locals 0 := [("packet", pkt), ("missing", .nat)]

def tagRow : Clause model outer pkt .nat :=
  ⟨.via tagView (.bind "fields"), by decide, .app ((Data.fst .nat .bool).map data.hom) (.var (0 : Fin 3))⟩

def emptyRow : Clause model outer pkt .nat := ⟨empty.pat, by decide, .var (1 : Fin 2)⟩

example : hasCatchAll [tagRow, emptyRow] = false := rfl

theorem packetCoverage : Covers [tagRow, emptyRow] := fun δ ρ x =>
  (first_exists_iff δ ρ x _).mpr (match x with
    | none => ⟨emptyRow, .tail _ (.head _), ρ, none, ⟨rfl, rfl⟩, rfl⟩
    | some p => ⟨tagRow, .head _, ρ.push (a := payload) p, p, rfl, rfl⟩)

def count : Closed base (.arr (.nat : Ty 0) (.arr pkt .nat)) :=
  .lam (.lam (compileTotal data (.var 0) [tagRow, emptyRow] packetCoverage))

example (k x : Nat) (b : Bool) : count.value model Fin.elim0 k (some (x, b)) = x := rfl

example (k : Nat) : count.value model Fin.elim0 k none = k := rfl

/-- A polymorphic list function. The second row reads the outer default. -/
def headOr (a : Ty n) : Closed base (.arr a (.arr (.list a) a)) :=
  let l : Locals n := [("xs", .list a), ("default", a)]
  let first : Clause model l (.list a) a :=
    ⟨.cons data primitives (.bind "x") .wild, by simp [Pat.Linear, Pat.scope, Pat.cons, Pat.pair],
      .var (0 : Fin 3)⟩
  let last : Clause model l (.list a) a := ⟨.wild, by simp [Pat.Linear, Pat.scope], .var (1 : Fin 2)⟩
  .lam (.lam (compileTotal data (.var 0) [first, last] (covers_of_hasCatchAll rfl)))

theorem headOr_eq (a : Ty n) (δ : TyEnv n) (v : Val δ a) (xs : List (Val δ a)) :
    (headOr a).value model δ v xs = xs.headD v := by
  cases xs <;> rfl

/-- A small resolved name table. The example record uses the product representation. -/
def resolver : Resolver model 0 where
  data := data
  primitives := primitives
  head? path :=
    match path.root.val :: path.rest.map (·.val) with
    | ["Empty"] | ["Demo", "Empty"] =>
      some ⟨0, fun t => if h : pkt = t then some (h ▸ .constant empty) else none⟩
    | ["Tag"] | ["Demo", "Tag"] =>
      some ⟨2, fun t =>
        if h : pkt = t then some (h ▸ .applied 1 payload tag tagView) else none⟩
    | _ => none
  member? path t :=
    match t with
    | .prod .nat .bool =>
      match path.root.val :: path.rest.map (·.val) with
      | ["count"] | ["Demo", "count"] => some ⟨["count"], .nat, Field.fst data .nat .bool⟩
      | ["flag"] => some ⟨["flag"], .bool, Field.snd data .nat .bool⟩
      | _ => none
    | _ => none
  annotation? ty :=
    match ty.val with
    | .app ⟨name, []⟩ [] =>
      match name.val with
      | "nat" => some .nat
      | "bool" => some .bool
      | _ => none
    | _ => none
  constant? lit t :=
    match lit with
    | .str _ s => if h : text = t then some (h ▸ stringLiteral s) else none
    | _ => none
  vector? t := do
    let .named head sizes args := t | none
    if h : head = vec then
      let k := sizes (h.symm ▸ (0 : Fin vec.numArity))
      let a := args (h.symm ▸ (0 : Fin vec.arity))
      if e : vector a k = t then return ⟨family a, k, e⟩
    none

/-- A test client for the expression elaborator slot of `Resolver.arms`. -/
def natBody (l : Locals 0) (rhs : Surface.Expr) : Result (Term base l.ctx .nat) := do
  match rhs.val with
  | .ident ⟨name, []⟩ =>
    let some i := l.lookup name.val | throw ⟨name.span, "out of scope"⟩
    let some t := (Linked.var i : Linked base 0 _).check l.ctx .nat
      | throw ⟨name.span, "expected nat"⟩
    return t
  | .lit (.num _ k) => return (Data.numeral k).map data.hom
  | _ => throw ⟨rhs.span, "expected a local or a numeral"⟩

/-- Parse and evaluate a match with a known scrutinee type. A miss is `.ok none`. -/
def run (t : Ty 0) (rows : String) (x : Val Fin.elim0 t) (name := "input") :
    Result (Option Nat) := do
  let file ← Surface.parseFile s!"let demo {name} = match {name} with {rows} end"
  let [⟨_, .value (.plain _ binding)⟩] := file.decls | throw ⟨default, "expected a definition"⟩
  let .cases (some _) arms := binding.body.val | throw ⟨binding.body.span, "expected a match"⟩
  let l : Locals 0 := [(name, t)]
  let cs ← resolver.arms l t .nat natBody arms
  let z := compile data (.var (0 : Fin 1)) ((Data.numeral 0).map data.hom) cs
  return z.run model Fin.elim0 (Env.push (fun i => i.elim0) x)

end Silmaril.Logic.Lem.Pattern.Examples
