module

/-!
# Simple stack types for Forsp

Stack shapes are written top first. A block consumes a whole stack and returns
a whole stack. The declaration of a block fixes the types of both.
-/

@[expose] public section

namespace Silmaril.Calculi.ForspTyped

mutual
  /-- A closure has an input and an output shape. Pairs may contain closures. -/
  inductive Ty where
    | num
    | atom
    | bool
    | nil
    | pair (left right : Ty)
    | fn (input output : Shape)
    deriving Repr

  /-- A finite, top-first stack. -/
  inductive Shape where
    | nil
    | cons (head : Ty) (tail : Shape)
    deriving Repr
end

mutual
  /-- Closures denote total functions. There is no code or environment in the
  semantic function space. -/
  abbrev Ty.Meaning : Ty → Type
    | .num => Int64
    | .atom => String
    | .bool => Bool
    | .nil => Unit
    | .pair a b => a.Meaning × b.Meaning
    | .fn i o => i.Meaning → o.Meaning

  /-- Ordered products interpret stacks, including the empty product. -/
  abbrev Shape.Meaning : Shape → Type
    | .nil => Unit
    | .cons a s => a.Meaning × s.Meaning
end

/-- Newer bindings precede older ones. -/
abbrev Ctx := List (String × Ty)

/-- A semantic environment assigns a value to each binding. -/
def Env : Ctx → Type
  | [] => Unit
  | (_, a) :: Γ => a.Meaning × Env Γ

/-- Only the first binding of a name is in scope, even when an older one
has the desired type. -/
inductive Ref : Ctx → String → Ty → Type where
  | here {Γ : Ctx} {x : String} {a : Ty} : Ref ((x, a) :: Γ) x a
  | there {Γ : Ctx} {x y : String} {a b : Ty} (ne : x ≠ y) (r : Ref Γ x a) :
      Ref ((y, b) :: Γ) x a

/-- Projection from the current lexical environment. -/
def Ref.read {Γ : Ctx} {x : String} {a : Ty} : Ref Γ x a → Env Γ → a.Meaning
  | .here, ρ => ρ.1
  | .there _ r, ρ => r.read ρ.2

/-- Static quotation contains only data. In particular there is no literal
whose type is a function type. -/
inductive Literal : Ty → Type where
  | num (n : Int64) : Literal .num
  | atom (name : String) : Literal .atom
  | bool (truth : Bool) : Literal .bool
  | nil : Literal .nil
  | pair {a b : Ty} (left : Literal a) (right : Literal b) : Literal (.pair a b)

def Literal.denote {a : Ty} : Literal a → a.Meaning
  | .num n => n
  | .atom name => name
  | .bool truth => truth
  | .nil => ()
  | .pair l r => (l.denote, r.denote)

/-- Pure primitive signatures. `cswap` requires two values of the same
type, which can itself be a function type. -/
inductive Op : Shape → Shape → Type where
  | sub {s : Shape} : Op (.cons .num (.cons .num s)) (.cons .num s)
  | mul {s : Shape} : Op (.cons .num (.cons .num s)) (.cons .num s)
  | nand {s : Shape} : Op (.cons .num (.cons .num s)) (.cons .num s)
  | lsh {s : Shape} : Op (.cons .num (.cons .num s)) (.cons .num s)
  | rsh {s : Shape} : Op (.cons .num (.cons .num s)) (.cons .num s)
  | eq {s : Shape} : Op (.cons .num (.cons .num s)) (.cons .bool s)
  | cons {s : Shape} {a b : Ty} : Op (.cons a (.cons b s)) (.cons (.pair a b) s)
  | car {s : Shape} {a b : Ty} : Op (.cons (.pair a b) s) (.cons a s)
  | cdr {s : Shape} {a b : Ty} : Op (.cons (.pair a b) s) (.cons b s)
  | cswap {s : Shape} {a : Ty} : Op (.cons .bool (.cons a (.cons a s))) (.cons a (.cons a s))

/-- Subtraction takes the second value minus the top value. -/
def Op.denote {s t : Shape} : Op s t → s.Meaning → t.Meaning
  | .sub, (x, y, rest) => (y - x, rest)
  | .mul, (x, y, rest) => (y * x, rest)
  | .nand, (x, y, rest) => (~~~(y &&& x), rest)
  | .lsh, (x, y, rest) => (y <<< x, rest)
  | .rsh, (x, y, rest) => (y >>> x, rest)
  | .eq, (x, y, rest) => (x == y, rest)
  | .cons, (x, y, rest) => ((x, y), rest)
  | .car, ((x, _), rest) => (x, rest)
  | .cdr, ((_, y), rest) => (y, rest)
  | .cswap, (flag, x, y, rest) => if flag then (y, x, rest) else (x, y, rest)

/-- The typed fragment keeps these words at their reference meanings. -/
def reserved : List String :=
  ["quote", "push", "pop", "-", "*", "nand", "<<", ">>", "eq", "cons", "car", "cdr", "cswap"]

/-- Evaluating a name bound to such a value simply pushes the value. -/
def Ty.passive : Ty → Bool
  | .fn .. => false
  | _ => true

/-- An intrinsic typing derivation from context `Γ` and stack `s` to context
`Δ` and stack `t`. A call discards the body's local bindings. -/
inductive Code : Ctx → Shape → Ctx → Shape → Type where
  | skip {Γ : Ctx} {s : Shape} : Code Γ s Γ s
  | seq {Γ Δ Θ : Ctx} {s t u : Shape} (first : Code Γ s Δ t) (second : Code Δ t Θ u) :
      Code Γ s Θ u
  | num {Γ : Ctx} {s : Shape} (n : Int64) : Code Γ s Γ (.cons .num s)
  | quote {Γ : Ctx} {s : Shape} {a : Ty} (lit : Literal a) : Code Γ s Γ (.cons a s)
  | bind {Γ : Ctx} {s : Shape} {a : Ty} (name : String) (ok : name ∉ reserved) :
      Code Γ (.cons a s) ((name, a) :: Γ) s
  | get {Γ : Ctx} {s : Shape} {x : String} {a : Ty} (ref : Ref Γ x a) : Code Γ s Γ (.cons a s)
  | word {Γ : Ctx} {s : Shape} {x : String} {a : Ty}
      (ref : Ref Γ x a) (ok : a.passive) : Code Γ s Γ (.cons a s)
  | thunk {Γ Δ : Ctx} {s i o : Shape} (body : Code Γ i Δ o) : Code Γ s Γ (.cons (.fn i o) s)
  | call {Γ : Ctx} {i o : Shape} {x : String} (ref : Ref Γ x (.fn i o)) : Code Γ i Γ o
  | op {Γ : Ctx} {s t : Shape} (prim : Op s t) : Code Γ s Γ t

/-- Structural, total denotation. Thunk introduction closes over the semantic
environment at the definition site. Sequencing is function composition. -/
def Code.denote {Γ Δ : Ctx} {s t : Shape} : Code Γ s Δ t → Env Γ × s.Meaning → Env Δ × t.Meaning
  | .skip => id
  | .seq f g => g.denote ∘ f.denote
  | .num n => fun (ρ, v) => (ρ, n, v)
  | .quote lit => fun (ρ, v) => (ρ, lit.denote, v)
  | .bind _ _ => fun (ρ, v) => ((v.1, ρ), v.2)
  | .get ref => fun (ρ, v) => (ρ, ref.read ρ, v)
  | .word ref _ => fun (ρ, v) => (ρ, ref.read ρ, v)
  | .thunk body => fun (ρ, v) => (ρ, (fun input => (body.denote (ρ, input)).2), v)
  | .call ref => fun (ρ, v) => (ρ, ref.read ρ v)
  | .op prim => fun (ρ, v) => (ρ, prim.denote v)

end Silmaril.Calculi.ForspTyped
