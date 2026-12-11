module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Agreement

/-! # Decomposing the exact applications of installed Core constructors -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read
open Core Elaboration

variable {F : Fragment} {n m : Nat} {Γ : Ctx n m} {a b : Ty n}

structure Argument (a : Ty n) (t : Term F Γ b) where
  fn : Term F Γ (a.arr b)
  arg : Term F Γ a
  eq : fn.app arg = t

def argument? (a : Ty n) : (t : Term F Γ b) → Option (Argument a t)
  | .app (a := x) f u => if h : x = a then
      some ⟨h ▸ f, h ▸ u, by cases h; rfl⟩ else none
  | _ => none

theorem Argument.assemble {t : Term F Γ b} (s : Argument a t)
    {f u} (h : f = s.fn) (e : u = s.arg) : Term.app f u = t :=
  (congr (congrArg Term.app h) e).trans s.eq

/-- Check the whole installed head, including the substitution at silent
type parameters. No unfolding or beta conversion is permitted here. -/
def same? (w : World) (x y : Term w.frag Γ a) : Option (PLift (x = y)) :=
  (Directives.Linker.sameSyntaxWith w.symbolEq x.erase y.erase).map
    fun h => ⟨Term.erase_injective h.down⟩

variable {w : World} {ns : Namespace} {ps : List String} {X : Forms ps}
    {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}

def constructors (go : Reader w ns code ok) : Reader w ns code ok
  | ls, Γ, .ite c u v, a, t => do
    let some z := argument? a t | none
    let some y := argument? a z.fn | none
    let some x := argument? .bool y.fn | none
    let some ⟨h⟩ := same? w ((Data.cond a).map w.data) x.fn | none
    let i ← go ls Γ c.val x.arg
    let j ← go ls Γ u.val y.arg
    let k ← go ls Γ v.val z.arg
    return ⟨.ite i.tree j.tree k.tree, z.assemble (y.assemble (x.assemble h i.emits) j.emits) k.emits,
      i.meets, j.meets, k.meets⟩
  | ls, Γ, .tuple (l :: r :: xs), .prod a b, t => do
    let some y := argument? b t | none
    let some x := argument? a y.fn | none
    let some ⟨h⟩ := same? w ((Data.pair a b).map w.data) x.fn | none
    let i ← go ls Γ l.val x.arg
    match (dependent := true) xs with
    | [] =>
      let j ← go ls Γ r.val y.arg
      return ⟨.pair i.tree j.tree, y.assemble (x.assemble h i.emits) j.emits, i.meets, j.meets⟩
    | z :: zs =>
      let j ← go ls Γ (.tuple (r :: z :: zs)) y.arg
      return ⟨.tuple i.tree j.tree, y.assemble (x.assemble h i.emits) j.emits, i.meets, j.meets⟩
  | _, _, .list [], .list a, t => do
    let some ⟨h⟩ := same? w ((Lists.nil a).map w.lists) t | none
    return ⟨.nil, h, trivial⟩
  | ls, Γ, .list (l :: rest), .list a, t => do
    let some y := argument? (.list a) t | none
    let some x := argument? a y.fn | none
    let some ⟨h⟩ := same? w ((Lists.cons a).map w.lists) x.fn | none
    let i ← go ls Γ l.val x.arg
    let j ← go ls Γ (.list rest) y.arg
    return ⟨.list i.tree j.tree, y.assemble (x.assemble h i.emits) j.emits, i.meets, j.meets⟩
  | _, _, _, _, _ => none
end Silmaril.Logic.Lem.Reconstruction.Expression.Read
