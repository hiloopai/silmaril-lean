module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Thms
public import Silmaril.Logic.Lem.Recursion.NatMatch.Retained

/-! # Observe ordinary word powers using the installed curried recursion

The zero test and the test in the recursion use structural equality.
Observe their two natural operands without running a quantifier.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Square
open Core Recursion Standard.VerifiedTargets
open Directives.Linker (beta)

variable {t ss} (d : Standard.Linked t ss) {a : Ty 0}

abbrev Expr (a : Ty 0) := Closed d.development.world.frag a
abbrev V (a : Ty 0) := @Val 0 (Source.D d) Fin.elim0 a
abbrev Result (x : Expr d a) := {v : V d a // Source.eval d x = v}

def key : Elaboration.Key := ["Num","gen_pow_aux"]
abbrev Aux := NatMatch.Installed d.development.world key .square

def inst (a : Ty 0) : Fin 1 → Ty 0 := fun _ => a
abbrev ty (a : Ty 0) := (binary a).arr (a.arr (power a))

def ref (p : Aux d) (a : Ty 0) : Ref d.development.world.frag 0 := ⟨_,p.sym,inst a⟩
def term (p : Aux d) (a : Ty 0) : Expr d (ty a) := (ref d p a).term rfl

def test (p : Aux d) : NatMatch.Input d.development.world.frag .bool :=
  match p.program with | .square x => x

def guardFn (p : Aux d) (a : Ty 0) : Expr d (.arr .nat .bool) :=
  Directives.Inline.instantiate (inst a) (fun i => i.elim0) (.lam (test d p))

def guardAt (p : Aux d) (a : Ty 0) (n : Nat) :=
  beta (Term.app (guardFn d p a) ((Data.numeral n).map d.development.world.data))

def retain (k : Elaboration.Key) : Bool :=
  !(k.getLastD "").startsWith "#instance" && !(["int32Pow","int64Pow","gen_pow"].contains (k.getLastD ""))

def field (f : Expr d (power a)) : Expr d (power a) :=
  let v := unfoldTerm d.development.files.extension retain f
  (Ranked.projections d.development.world (by rw [d.development.files.extension.rules_eq]; rfl) 8 v).val

def expand (u : Expr d a) : Expr d a :=
  match u with
  | .app (a := .nat) (.app (a := b) f x) n =>
      if h : b = a then
        let g := cast (congrArg (fun c => Expr d (c.arr (.arr .nat a))) h) f
        beta (.app (.app (field d g) (cast (congrArg (Expr d) h) x)) n)
      else u
  | _ => u

structure Branch (u : Expr d a) where
  cond : Expr d .bool
  yes : Expr d a
  no : Expr d a
  form : u = .app (.app (.app ((Data.cond a).map d.development.world.data) cond) yes) no

def branch? (u : Expr d a) : Option (Branch d u) :=
  match e : u.erase with
  | .app (.app (.app c b) x) y => do
    let ⟨hc⟩ ← Directives.Linker.sameSyntaxWith d.development.world.symbolEq c
      ((Data.cond (Γ := Fin.elim0) a).map d.development.world.data).erase
    let ⟨cond,hb⟩ ← Ranked.recover (Γ := Fin.elim0) b .bool
    let ⟨yes,hx⟩ ← Ranked.recover (Γ := Fin.elim0) x a
    let ⟨no,hy⟩ ← Ranked.recover (Γ := Fin.elim0) y a
    return ⟨cond,yes,no,Term.erase_injective (by simp only [e,Term.erase,hc,hb,hx,hy])⟩
  | _ => none

structure Call (u : Expr d a) where
  aux : Aux d
  mul : Expr d (binary a)
  acc : Expr d a
  base : Expr d a
  n : Expr d .nat
  form : u = .app (.app (.app (.app (term d aux a) mul) acc) base) n

def call? (u : Expr d a) : Option (Call d u) :=
  match e : u.erase with
  | .app (.app (.app (.app f m) x) y) n => do
    let p ← NatMatch.retained? key .square d.development.files.extension
    let ⟨hf⟩ ← Directives.Linker.sameSyntaxWith d.development.world.symbolEq f (term d p a).erase
    let ⟨mul,hm⟩ ← Ranked.recover (Γ := Fin.elim0) m (binary a)
    let ⟨acc,hx⟩ ← Ranked.recover (Γ := Fin.elim0) x a
    let ⟨base,hy⟩ ← Ranked.recover (Γ := Fin.elim0) y a
    let ⟨exponent,hn⟩ ← Ranked.recover (Γ := Fin.elim0) n .nat
    return ⟨p,mul,acc,base,exponent,Term.erase_injective (by simp only [e,Term.erase,hf,hm,hx,hy,hn])⟩
  | _ => none

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Square
