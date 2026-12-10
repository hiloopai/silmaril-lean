module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Spine.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Hooks

/-! # Checking the stored meanings of the dependencies of list inlines -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Check
open Core Elaboration Recursion.Spine Literal

variable {w : World} {n : Nat} {a : Ty n} {k : Key}

structure Symbol (w : World) (k : Key) (a : Ty n) where
  sym : w.frag.Const ⟨n, a⟩
  found : w.lookup k = some ⟨⟨n, a⟩, sym⟩

def resolve (w : World) (k : Key) (a : Ty n) : Option (Symbol w k a) :=
  match h : w.lookup k with
  | some ⟨s, c⟩ =>
    if e : s = ⟨n, a⟩ then some ⟨e ▸ c, by cases e; exact h⟩ else none
  | none => none

def Symbol.term (x : Symbol w k a) : Closed w.frag a := ident a x.sym

def Symbol.value (x : Symbol w k a) := w.runtime _ x.sym

def matchBody (cmp : Directives.Linker.SymbolEq w.frag) {s : Scheme} {c : w.frag.Const s}
    (hc : w.lookup k = some ⟨s, c⟩) (b : Body w.frag s) (old : SavedBody w.runtime w.lookup k) :
    Option (PLift (@Term.value _ w.types _ _ w.runtime b = w.runtime s c)) := by
  rcases old with ⟨t, y, found, u, agrees⟩
  cases Option.some.inj (found.symm.trans hc)
  exact (Directives.Linker.compareBodiesWith cmp b u).map
    fun eq => ⟨(eq.down w.types w.runtime).trans (funext agrees).symm⟩

def Symbol.check (x : Symbol w k a) (cmp : Directives.Linker.SymbolEq w.frag) (b : Closed w.frag a) :
    Option (PLift (@Term.value _ w.types _ _ w.runtime b = x.value)) := do
  let prev ← w.bodyAt k
  matchBody cmp x.found b prev

def Symbol.save (x : Symbol w k a) (u : Closed w.frag a)
    (h : @Term.value _ w.types _ _ w.runtime u = x.value) : SavedBody w.runtime w.lookup k :=
  ⟨⟨n, a⟩, x.sym, x.found, u, congrFun h.symm⟩

abbrev revTy := elt.list.arr elt.list

def ordinaryReverse (g : Closed w.frag ty) : Closed w.frag revTy :=
  .lam (.app (.app (lift g) (.var 0)) ((Core.Lists.nil elt).map w.lists))

abbrev Binary (w : World) (d : Op) :=
  {x : Symbol w ["List", d.name] ty // ∀ δ, x.value δ = expected d}

abbrev Reverse (w : World) :=
  {r : Symbol w ["List", "reverse"] revTy // ∀ δ, r.value δ = List.reverse}

abbrev Part (w : World) (name : String) := Symbol w ["List", name] (partTy elt)

def binary? (cmp : Directives.Linker.SymbolEq w.frag) (hw : w.rules.isSome) (d : Op) : Option (Binary w d) := do
  let c ← resolve w Cons.key Cons.scheme.body
  let ⟨hc⟩ ← c.check cmp (Cons.body w)
  let x ← resolve w ["List", d.name] ty
  let q ← compile (armsIn d c.sym)
  let ⟨hx⟩ ← x.check cmp (q.body w.data w.lists)
  letI := w.types
  have hc' := fun δ => (congrFun hc.symm δ).trans (Cons.value w w.runtime (w.listsLaw hw) δ)
  return ⟨x, fun δ => (congrFun hx.symm δ).trans
    (valueIn w.runtime w.data w.lists (w.dataLaw hw) (w.listsLaw hw) hc' rfl q δ)⟩

abbrev pairTy : Ty 2 := .prod (.param 0) (.param 1)
abbrev pickTy (snd : Bool) : Ty 2 := pairTy.arr (.param (if snd then 1 else 0))
abbrev Project (w : World) (second : Bool) :=
  Symbol w ["Tuple", if second then "snd" else "fst"] (pickTy second)
abbrev Split (w : World) := Symbol w ["List", "splitAt"] (splitTy elt)
abbrev Select (w : World) (second : Bool) :=
  Symbol w ["List", if second then "drop" else "take"] (select elt)

/-- The ordinary pair pattern. Both the successful and fallback clauses
project the same component. -/
def pairBody (w : World) (hw : w.rules.isSome) {r : Ty 2}
    (p : Term Data.fragment (Ctx.push Fin.elim0 pairTy) (pairTy.arr r)) :
    Closed w.frag (pairTy.arr r) :=
  letI := w.types
  let D : Pattern.Includes w.runtime Data.model := ⟨w.data, w.dataLaw hw⟩
  let ok : Term _ (Ctx.push Fin.elim0 pairTy) .bool := Pattern.branch D (.bool true) (.bool true) (.bool false)
  let x := Term.app (p.map w.data) (.var 0)
  .lam (Pattern.branch D (Pattern.branch D ok ok (.bool false)) x x)

def projection (w : World) (hw : w.rules.isSome) : (snd : Bool) → Closed w.frag (pickTy snd)
  | false => pairBody w hw (Data.fst (.param 0) (.param 1))
  | true => pairBody w hw (Data.snd (.param 0) (.param 1))

def withProjection (g : Split w) {snd : Bool} (p : Project w snd) : Closed w.frag (select elt) :=
  let ref : Ref w.frag 1 := ⟨⟨2, pickTy snd⟩, p.sym, fun _ => elt.list⟩
  .lam (.lam (.app (ref.term (a := (elt.list.prod elt.list).arr elt.list) rfl)
    (.app (.app (lift g.term) (.var 1)) (.var 0))))

def component {α : Type} (snd : Bool) (pair : α × α) := if snd then pair.2 else pair.1

abbrev Projection (g : Split w) (snd : Bool) :=
  {x : Select w snd // ∀ δ i xs, x.value δ i xs = component snd (g.value δ i xs)}

end Silmaril.Logic.Lem.Library.Lists.Inline.Check
