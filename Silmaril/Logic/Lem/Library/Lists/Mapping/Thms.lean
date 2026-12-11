module

public import Silmaril.Logic.Lem.Library.Lists.Mapping.Defs
import Silmaril.Proofs.Logic.Lem.Library.Lists.Mapping.Bodies

/-! # Checking actual saved bodies. No interpreted dictionary is evaluated. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Mapping
open Core Elaboration Recursion.Spine Inline.Check
variable {w : World} (on : w.rules.isSome)

include on in
theorem tail_value (c : ConsLaw w) (r : Reverse w) (q : Compiled (tailArms c r)) (δ : TyEnv 2) :
    letI := w.types; (q.body w.data w.lists).value w.runtime δ = (fun acc f xs => acc.reverse ++ xs.map f) :=
  Proofs.tail_value on c r q δ

include on in
theorem count_value (c : ConsLaw w) (tr : TailLaw w) (z : Control w.frag)
    (q : Compiled (countArms c tr z)) (δ : TyEnv 2) :
    letI := w.types; (q.body w.data w.lists).value w.runtime δ = (fun f xs _ => xs.map f) :=
  Proofs.count_value on c tr z q δ

theorem map_value (g : CountLaw w) (i : Term w.frag mapScope .nat) (δ : TyEnv 2) :
    letI := w.types; (mapBody g i).value w.runtime δ = List.map :=
  Proofs.map_value g i δ

include on in
theorem concat_value (f : Fold.Resolved w .right) (ap : Binary w .append) (δ : TyEnv 1) :
    letI := w.types; (concatBody f ap).value w.runtime δ = List.flatten :=
  Proofs.concat_value on f ap δ

namespace Proposal

/-- Recover a proposed control under the inner binders. It is checked
at its exact type and reinserted before comparing the entire body. -/
def restrict {F : Fragment} {d k} : Linked F 2 d → Option (Linked F 2 k)
  | .global r => some (.global r)
  | .bool b => some (.bool b)
  | .var i => if h : i.val < k then some (.var ⟨i.val, h⟩) else none
  | .app x y => do return .app (← restrict x) (← restrict y)
  | .lam t x => do return .lam t (← restrict x)

def controlAt {F : Fragment} {d} (u : Linked F 2 d) : Option (Control F) := do
  let .app (.app (.app _ p) (.app _ inc)) _ := u | none
  return ⟨← (← restrict p).check stepScope .bool, ← (← restrict inc).check stepScope .nat⟩

def controls {F : Fragment} {d} (u : Linked F 2 d) : List (Control F) :=
  match u with
  | .app x y => (controlAt u).toList ++ controls x ++ controls y
  | .lam _ b => controls b
  | _ => []

def expansion (w : World) (key : Key) : Option (Linked w.frag 2 0) := do
  let x ← w.bodyAt key
  if h : x.scheme.arity = 2 then some (h ▸ x.term.erase) else none

end Proposal

def cons? (w : World) (on : w.rules.isSome) : Option (ConsLaw w) := do
  let c ← resolve w Cons.key Cons.scheme.body
  let ⟨eq⟩ ← c.check w.symbolEq (Cons.body w)
  return ⟨c, fun δ => (congrFun eq.symm δ).trans (Cons.value w w.runtime (w.listsLaw on) δ)⟩

def tail? (w : World) (on : w.rules.isSome) (c : ConsLaw w) : Option (TailLaw w) := do
  let g ← resolve w ["List","map_tr"] tailTy
  let r ← reverse? w.symbolEq on (← binary? w.symbolEq on .reverse)
  let q ← compile (tailArms c r)
  let ⟨eq⟩ ← g.check w.symbolEq (q.body w.data w.lists)
  return ⟨g, fun δ => (congrFun eq.symm δ).trans (tail_value on c r q δ)⟩

def count? (w : World) (on : w.rules.isSome) : Option (CountLaw w) := do
  let k := ["List","count_map"]
  let g ← resolve w k countTy
  let c ← cons? w on
  let t ← tail? w on c
  (Proposal.controls (← Proposal.expansion w k)).findSome? fun z => do
    let q ← compile (countArms c t z)
    let ⟨eq⟩ ← g.check w.symbolEq (q.body w.data w.lists)
    return ⟨g, fun δ => (congrFun eq.symm δ).trans (count_value on c t z q δ)⟩

/-- Compare the two binders and the applied function. Recovering the
seed proves it re-erases to the original operand. Its symbols need no
comparator, since every well-typed seed gives the same result. -/
def mapSeed? (f : CountLaw w) (u : Inline.Closed w.frag mapTy) :
    Option {i : Term w.frag mapScope .nat // u = mapBody f i} :=
  match e : u.erase with
  | .lam a (.lam b (.app g l)) => do
    let ⟨i, hi⟩ ← (l.check mapScope .nat).attach
    let head : Term w.frag mapScope (.arr .nat dst.list) :=
      .app (.app (Indreln.Binders.global f.val.sym) (.var 1)) (.var 0)
    let ⟨hg⟩ ← Directives.Linker.sameSyntaxWith w.symbolEq g head.erase
    if h : a = fn ∧ b = src.list then
      return ⟨i, Term.erase_injective (by
        rw [e, h.1, h.2, hg, ← (Linked.check_eq_some_iff i).mp hi]
        rfl)⟩
    else none
  | _ => none

def map? (w : World) (on : w.rules.isSome) : Option (MapLaw w) := do
  let ⟨s, sym, found, u, law⟩ ← w.bodyAt ["List","map"]
  if h : s = ⟨2, mapTy⟩ then
    let f ← count? w on
    let ⟨i, same⟩ ← mapSeed? f (h ▸ u : Body w.frag ⟨2, mapTy⟩)
    return ⟨⟨h ▸ sym, by cases h; exact found⟩, by
      cases h
      exact fun δ => (law δ).trans ((congrArg (fun z => @Term.value _ w.types _ _ w.runtime z δ)
        same).trans (map_value f i δ))⟩
  else none

def concat? (w : World) (on : w.rules.isSome) (ap : Binary w .append) : Option (ConcatLaw w) := do
  let g ← resolve w ["List","concat"] flatTy
  let f ← Fold.check? w on .right
  let ⟨eq⟩ ← g.check w.symbolEq (concatBody f ap)
  return ⟨g, fun δ => (congrFun eq.symm δ).trans (concat_value on f ap δ)⟩

/-- The original symbol and its entire polymorphic value survive further files. -/
theorem Certified.after {v : World} {name : String} {n : Nat} {a : Ty n} {expected}
    (g : Certified w name a expected) (ext : Extension w v) :
    v.lookup ["List", name] = some ⟨_, ext.hom _ g.val.sym⟩ ∧
      v.runtimeAt ext.types_eq _ (ext.hom _ g.val.sym) = expected :=
  ⟨ext.lookup g.val.found, (congrFun (congrFun ext.runtime_reduct _) g.val.sym).trans (funext g.property)⟩

end Silmaril.Logic.Lem.Library.Lists.Mapping
