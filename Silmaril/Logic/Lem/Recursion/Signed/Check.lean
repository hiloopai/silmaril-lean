module

public import Silmaril.Logic.Lem.Recursion.Signed.Terms
import Silmaril.Proofs.Logic.Lem.Recursion.Signed.Template

/-! # Authenticate both recursive calls and the operations controlling descent -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Signed
open Core Indreln.Binders Directives
open Elaboration (IntOp World)

variable {F : Fragment} {a i t : Ty 0} {D : TypeModel} (w : World) (on : w.rules.isSome)

theorem Template.validates (q : Template F a i) (M : Model F) (h : @V D i = Int)
    (g : Hom Data.fragment F) (std : M.reduct g = Data.model) (u : Body F a i)
    (eq : Linker.beta u = q.term g) (ok : q.Correct M h) : q.toProgram.Validates M h u :=
  Proofs.validates M h q g std u eq ok

def Implements (i : Ty 0) (op : IntOp) (u : Closed w.frag t) : Prop :=
  @V w.types i = Int ∧ HEq (@Term.value _ w.types _ _ w.runtime u Fin.elim0) op.run

def primitive (i : Ty 0) (op : IntOp) (u : Closed w.frag t) : Option (PLift (Implements w i op u)) := do
  let _ := w.types
  match e : u.erase with
  | .global r => do
    let .integer arg method _ carrier law := w.observe r.scheme r.sym | none
    if h : arg = i ∧ method = op ∧ r.type = t then
      have eu : u = r.term h.2.2 := Term.erase_injective (e.trans (Ref.erase_term _ _).symm)
      return ⟨h.1 ▸ carrier, by rw [← h.2.1, eu]; exact (r.eval_term _ _ _ _).trans (law _)⟩
    else none
  | _ => none

def method (i : Ty 0) (op : IntOp) :
    Nat → (u : Closed w.frag t) → Option (PLift (Implements w i op u))
  | 0, u => primitive w i op u
  | k+1, u => primitive w i op u <|> do
    let v := Ranked.field w on u
    let ⟨h, law⟩ ← method i op k v.val
    return ⟨h, (heq_of_eq v.property.symm).trans law⟩

/-- Narrowing rules out hidden dependence on the oracle or its arguments. -/
def closed (a i t : Ty 0) (u : Linked F 0 3) :
    Option {v : Closed F t // (rename (embed a i) v).erase = u} := do
  let ⟨f, hf⟩ ← Ranked.recover (Γ := inputs a i) u t
  let ⟨v, hv⟩ ← Ranked.narrow (embed a i) f
  return ⟨v, hv ▸ hf⟩

def operand (a i t : Ty 0) (u : Linked F 0 3) :
    Option {v : Operand F i t // (v.term (a := a)).erase = u} :=
  match u with
  | .app (.app f x) y => do
    let ⟨op, hf⟩ ← closed a i (.arr i (.arr i t)) f
    let ⟨arg, hy⟩ ← closed a i i y
    let ⟨hx⟩ ← Linker.sameSyntax x (.var 0)
    return ⟨⟨op, arg⟩, by simp only [Operand.term, Term.erase, hf, hx, hy]⟩
  | _ => none

def recursiveCall (a i : Ty 0) (u : Linked F 0 3) :
    Option {v : Closed F (type a a) × Operand F i i // (branch v.1 v.2).erase = u} :=
  match u with
  | .app (.app f (.app self k)) b => do
    let ⟨op, hf⟩ ← closed a i (type a a) f
    let ⟨key, hk⟩ ← operand a i i k
    let ⟨hr⟩ ← Linker.sameSyntax self (.app (.var 2) (.var 1))
    let ⟨hb⟩ ← Linker.sameSyntax b (.var 1)
    return ⟨(op, key), by simp only [branch, Term.erase, hf, hr, hk, hb]⟩
  | _ => none

def template (u : Body w.frag a i) : Option {q : Template w.frag a i // u = q.term w.data} :=
  match e : u.erase with
  | .lam b (.lam j (.app (.app (.app c z) v) (.app (.app (.app d p) x) y))) => do
    if args : b = a ∧ j = i then
      let cond := ((Data.cond (Γ := inputs a i) a).map w.data).erase
      let ⟨hc⟩ ← Linker.sameSyntaxWith w.symbolEq c cond
      let ⟨hd⟩ ← Linker.sameSyntaxWith w.symbolEq d cond
      let ⟨zero, hz⟩ ← operand a i .bool z
      let ⟨pos, hp⟩ ← operand a i .bool p
      let ⟨initial, hv⟩ ← closed a i a v
      let ⟨(mul, prev), hx⟩ ← recursiveCall a i x
      let ⟨(div, next), hy⟩ ← recursiveCall a i y
      return ⟨⟨⟨initial, mul, div⟩, zero, pos, prev, next⟩, Term.erase_injective (by
        simp only [Template.term, Term.erase, args.1, args.2, e, hc, hd, cond, hz, hp, hv, hx, hy])⟩
    else none
  | _ => none

structure Checked (u : Body w.frag a i) where
  program : Program w.frag a
  carrier : @V w.types i = Int
  validates : @Program.Validates _ _ _ w.types w.runtime carrier program u

/-- Only the four closed integer constants are evaluated. The base
operations and classical predicate model need no evaluator. -/
def compile (u : Body w.frag a i) : Option (Checked w u) := do
  let _ := w.types
  let ⟨q, eq⟩ ← template w (Linker.beta u)
  let ⟨zero⟩ ← Ranked.equality w on 4 q.zero.op
  let ⟨h, pos⟩ ← method w on i .gt 4 q.pos.op
  let ⟨_, sub⟩ ← method w on i .sub 4 q.prev.op
  let ⟨_, add⟩ ← method w on i .add 4 q.next.op
  let val := fun (x : Closed w.frag i) => cast h (x.value w.runtime Fin.elim0)
  if ok : val q.zero.arg = 0 ∧ val q.pos.arg = 0 ∧ val q.prev.arg = 1 ∧ val q.next.arg = 1 then
    return ⟨q.toProgram, h, q.validates w.runtime h w.data (w.dataLaw on) u eq ⟨zero, pos, sub, add, ok⟩⟩
  else none

end Silmaril.Logic.Lem.Recursion.Signed
