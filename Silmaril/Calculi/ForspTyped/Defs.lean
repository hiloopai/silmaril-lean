module

public import Silmaril.Calculi.Forsp.Reference
public import Silmaril.Calculi.ForspTyped.Partial.Defs
public import Silmaril.Calculi.ForspTyped.Model.Defs

/-!
# Erasure and the Forsp logical relation
-/

@[expose] public section

namespace Silmaril.Calculi.ForspTyped

open Forsp.Reference

/-- Reference truth values use the atom `t` and nil. -/
def truth (b : Bool) : Value := if b then .sym "t" else .nil

/-- A statically quoted datum. Pair labels are immaterial to the typed operations. -/
def Literal.erase {a : Ty} : Literal a → Value
  | .num n => .data n
  | .atom name => .sym name
  | .bool flag => truth flag
  | .nil => .nil
  | .pair l r => .pair l.erase r.erase

def Op.name {s t : Shape} : Op s t → String
  | .sub => "-"
  | .mul => "*"
  | .nand => "nand"
  | .lsh => "<<"
  | .rsh => ">>"
  | .eq => "eq"
  | .cons => "cons"
  | .car => "car"
  | .cdr => "cdr"
  | .cswap => "cswap"

/-- Prepend the erased instructions to a suffix. Both binding and fetching
use ordinary symbol dispatch after quotation. -/
def Code.emit {Γ Δ : Ctx} {s t : Shape} : Code Γ s Δ t → Value → Value
  | .skip, k => k
  | .seq f g, k => f.emit (g.emit k)
  | .num n, k => .pair (.data n) k
  | .quote lit, k => .pair (.sym "quote") (.pair lit.erase k)
  | .bind x _, k => .pair (.sym "quote") (.pair (.sym x) (.pair (.sym "pop") k))
  | .get (x := x) _, k => .pair (.sym "quote") (.pair (.sym x) (.pair (.sym "push") k))
  | .word (x := x) _ _, k => .pair (.sym x) k
  | .thunk body, k => .pair (body.emit .nil) k
  | .call (x := x) _, k => .pair (.sym x) k
  | .op prim, k => .pair (.sym prim.name) k

variable {Γ Δ : Ctx} {s t : Shape}

/-- The closed instruction spine of a derivation. -/
def Code.erase (p : Code Γ s Δ t) : Value := p.emit .nil

/-- Pair occurrence labels in syntax may change independently. Raw runtime
primitives and closure objects do not occur in typed source. -/
inductive Relabel : Value → Value → Prop where
  | nil : Relabel .nil .nil
  | sym {x} : Relabel (.sym x) (.sym x)
  | data {n} : Relabel (.data n) (.data n)
  | prim {p} : Relabel (.prim p) (.prim p)
  | closure {b e i} : Relabel (.closure b e i) (.closure b e i)
  | pair {a a' b b' i j} : Relabel a a' → Relabel b b' → Relabel (.pair a b i) (.pair a' b' j)

/-- Extrinsic typing of core syntax, including labelled reader trees. -/
def WellTyped (Γ : Ctx) (s : Shape) (body : Value) (Δ : Ctx) (t : Shape) : Prop :=
  ∃ p : Code Γ s Δ t, Relabel p.erase body

/-- Input and output are unchanged. Allocation can advance the counter. -/
def Silent (w w' : World) : Prop :=
  w'.input = w.input ∧ w'.output = w.output ∧ w.fresh ≤ w'.fresh

mutual
  /-- Logical relation between an abstract value and a runtime representative.
  A closure works on *every* related argument stack, in any world. -/
  def Ty.Rel : (a : Ty) → a.Meaning → Value → Prop
    | .num, n, v => v = .data n
    | .atom, x, v => v = .sym x
    | .bool, b, v => v = truth b
    | .nil, _, v => v = .nil
    | .pair a b, p, v =>
      ∃ l r i, v = .pair l r i ∧ a.Rel p.1 l ∧ b.Rel p.2 r
    | .fn i o, f, v =>
      ∃ body captured label, v = .closure body captured label ∧
        ∀ args stack w, i.Rel args stack →
          ∃ out, Partial.denote rules (Forsp.graph handler) body ⟨captured, stack, w⟩ (.ok out) ∧
            Silent w out.world ∧ o.Rel (f args) out.stack

  /-- The stack must have exactly the declared shape, top first. -/
  def Shape.Rel : (s : Shape) → s.Meaning → List Value → Prop
    | .nil, _, stack => stack = []
    | .cons a rest, p, stack =>
      ∃ v vs, stack = v :: vs ∧ a.Rel p.1 v ∧ rest.Rel p.2 vs
end

/-- The binding history extends the primitive base with related values. -/
def EnvRel : (Γ : Ctx) → Env Γ → List (String × Value) → Prop
  | [], _, e => e = env
  | (x, a) :: Γ, ρ, e =>
    x ∉ reserved ∧ ∃ v es, e = (x, v) :: es ∧ a.Rel ρ.1 v ∧ EnvRel Γ ρ.2 es

/-- Representation of the typed input or output of a program. -/
def Related (Γ : Ctx) (s : Shape) (x : Env Γ × s.Meaning) (st : State) : Prop :=
  EnvRel Γ x.1 st.env ∧ s.Rel x.2 st.stack

/-- Semantic typing for arbitrary runtime stores, including higher-order inputs. -/
def HasShape (Γ : Ctx) (s : Shape) (st : State) : Prop := ∃ x, Related Γ s x st

/-- Ground types can be observed without further applications. -/
def Ty.Ground : Ty → Prop
  | .fn .. => False
  | .pair a b => a.Ground ∧ b.Ground
  | _ => True

def Shape.Ground : Shape → Prop
  | .nil => True
  | .cons a s => a.Ground ∧ s.Ground

end Silmaril.Calculi.ForspTyped
