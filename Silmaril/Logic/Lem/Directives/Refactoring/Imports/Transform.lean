module

public import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Defs
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Defs

/-! # Equations for the migration definitions in Lem 3802cb0, library/transform.lem

The five nontrivial templates use explicit Core dictionaries and type arguments.
The other names denote the entire imported function at its own scheme.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Imports.Transform
open Core Elaboration
open Library.Collections (mapTy eqType)

inductive Rule where
  | alias (key : Key)
  | choose | lfp | exist | bindings | foldRight
  deriving DecidableEq, Repr

/-- Line 213 uses the unbound spelling `find_non_pure`. The checked
migration substitutes the exported `List_extra.findNonPure` there. -/
def migrations : List (Key × Rule) :=
  let aliases (ns : Key) (src : String) (xs : List (String × String)) : List (Key × Rule) :=
    xs.map fun (x, y) => (["Transform"] ++ ns ++ [x], Rule.alias [src, y])
  aliases [] "List" [("@", "++")] ++ aliases [] "Maybe" [("None", "Nothing"), ("Some", "Just")] ++
  aliases [] "Num" [("SUC", "natSucc")] ++
  aliases ["Set"] "Set" [("add", "insert"), ("for_all", "all"), ("exist", "any"), ("cardinal", "size"),
    ("from_list", "fromList"), ("is_empty", "null"), ("image", "map"), ("set_sigma", "sigma"),
    ("equal", "setEqual"), ("finite", "finite")] ++
  aliases ["Set"] "Set_helpers" [("fold", "fold")] ++ aliases ["Set"] "Set_extra" [("to_list", "toList")] ++
  aliases ["Pmap"] "Map" [("add", "insert"), ("mem", "member"), ("for_all", "all"), ("remove", "delete")] ++
  aliases ["Pmap"] "Map_extra" [("find", "find")] ++
  aliases ["List"] "List_extra" [("hd", "head"), ("tl", "tail"), ("find", "findNonPure"), ("nth", "nth")] ++
  aliases ["List"] "List" [("rev", "reverse"), ("rev_append", "reverseAppend"), ("flatten", "concat"),
    ("rev_map", "reverseMap"), ("fold_left", "foldl"), ("for_all", "all"), ("exist", "any"), ("mem", "elem"),
    ("find_all", "filter"), ("assoc", "lookup"), ("split", "unzip"), ("combine", "zip"),
    ("length", "length"), ("append", "++")] ++
  aliases ["List"] "Sorting" [("sort", "sort"), ("stable_sort", "sort"), ("fast_sort", "sort")] ++
  [(["Transform", "Set", "choose"], Rule.choose), (["Transform", "Set", "lfp"], Rule.lfp),
   (["Transform", "Pmap", "exist"], Rule.exist), (["Transform", "Pmap", "bindings"], Rule.bindings),
   (["Transform", "List", "fold_right"], Rule.foldRight)]

variable {w : World} {n m : Nat} {k : Key}

/-- Canonical lookup with all type parameters accounted for. -/
structure Import (w : World) (key : Key) (arity : Nat) where
  ty : Ty arity
  symbol : w.frag.Const ⟨arity, ty⟩
  found : w.lookup key = some ⟨_, symbol⟩

def Import.at (i : Import w k m) (args : Fin m → Ty n) {d} : Linked w.frag n d :=
  .global ⟨_, i.symbol, args⟩

def import? (w : World) (k : Key) (n : Nat) : Option (Import w k n) :=
  match found : w.lookup k with
  | some ⟨⟨m, a⟩, c⟩ => if h : m = n then by subst m; exact some ⟨a, c, found⟩ else none
  | none => none

local infixr:60 " ⇒ " => Ty.arr
local notation "A" => Ty.param 0
local notation "B" => Ty.param 1
local notation "SetA" => Sugar.Sets.ty A
local notation "F" => (A ⇒ B ⇒ B)

def chooseType : Ty 2 := .bool ⇒ SetA ⇒ B ⇒ A
def lfpType : Ty 1 := .bool ⇒ SetA ⇒ (SetA ⇒ SetA) ⇒ SetA
def existType : Ty 4 := .bool ⇒ eqType.dict (.param 3) ⇒ A ⇒ B ⇒
  (.param 2 ⇒ .param 3 ⇒ .bool) ⇒ mapTy (.param 2) (.param 3) ⇒ .bool
def bindingsType : Ty 2 := .bool ⇒ .bool ⇒ .bool ⇒ mapTy A B ⇒ .list (.prod A B)
def foldType : Ty 2 := F ⇒ .list A ⇒ B ⇒ B

def choose (f : Import w ["Set_extra", "choose"] 1) : Linked w.frag 2 0 :=
  .lam .bool (.lam SetA (.lam B (.app (.app (f.at (fun _ => A)) (.var 2)) (.var 1))))

def lfp (f : Import w ["Set_extra", "leastFixedPointUnbounded"] 1) : Linked w.frag 1 0 :=
  .lam .bool (.lam SetA (.lam (SetA ⇒ SetA) (.app (.app (.app (f.at Ty.param) (.var 2)) (.var 0)) (.var 1))))

/-- The first two source arguments are unused. The result still expects
a predicate and a map, with independently quantified key and value types. -/
def exist (f : Import w ["Map", "any"] 2) : Linked w.frag 4 0 :=
  .lam .bool (.lam (eqType.dict (.param 3)) (.lam A (.lam B
    (.app (.app (f.at (fun i => if i.val = 0 then .param 2 else .param 3)) (.var 3)) (.var 2)))))

/-- SetType on pairs from the pinned Basic_classes instance at byte 13901. -/
def bindings (ls : Import w ["Set_extra", "toList"] 1) (pairs : Import w ["Basic_classes", "#instance:13901"] 2)
    (graph : Import w ["Map", "toSet"] 2) : Linked w.frag 2 0 :=
  let dict := .app (.app (pairs.at Ty.param) (.var 3)) (.var 2)
  let entries := .app (.app (.app (.app (graph.at Ty.param) (.var 1)) (.var 3)) (.var 2)) (.var 0)
  .lam .bool (.lam .bool (.lam .bool (.lam (mapTy A B)
    (.app (.app (ls.at fun _ => .prod A B) dict) entries))))

def foldRight (f : Import w ["List", "foldr"] 2) : Linked w.frag 2 0 :=
  .lam F (.lam (.list A) (.lam B (.app (.app (.app (f.at Ty.param) (.var 2)) (.var 0)) (.var 1))))

/-- Independent of the migration source, its elaborator and the resulting world. -/
inductive Meaning (w : World) : Rule → Expansion w.frag → Prop where
  | alias {k : Key} {n : Nat} (i : Import w k n) :
      Meaning w (.alias k) ⟨⟨n, i.ty⟩, Indreln.Binders.global i.symbol⟩
  | choose {t : Term w.frag Fin.elim0 chooseType} (f : _) : t.erase = Transform.choose f →
      Meaning w .choose ⟨⟨_, chooseType⟩, t⟩
  | lfp {t : Term w.frag Fin.elim0 lfpType} (f : _) : t.erase = Transform.lfp f →
      Meaning w .lfp ⟨⟨_, lfpType⟩, t⟩
  | exist {t : Term w.frag Fin.elim0 existType} (f : _) : t.erase = Transform.exist f →
      Meaning w .exist ⟨⟨_, existType⟩, t⟩
  | bindings {t : Term w.frag Fin.elim0 bindingsType} (f g h : _) : t.erase = Transform.bindings f g h →
      Meaning w .bindings ⟨⟨_, bindingsType⟩, t⟩
  | foldRight {t : Term w.frag Fin.elim0 foldType} (f : _) : t.erase = Transform.foldRight f →
      Meaning w .foldRight ⟨⟨_, foldType⟩, t⟩

def expected? (w : World) (r : Rule) : Option {x : Expansion w.frag // Meaning w r x} :=
  match r with
  | .alias key =>
    match found : w.lookup key with
    | some ⟨⟨n, a⟩, c⟩ => some ⟨_, .alias (⟨a, c, found⟩ : Import w key n)⟩
    | none => none
  | .choose => do
    let i ← import? w ["Set_extra", "choose"] 1
    let ⟨_, h⟩ ← Recursion.Ranked.recover (choose i) chooseType
    return ⟨_, .choose i h⟩
  | .lfp => do
    let i ← import? w ["Set_extra", "leastFixedPointUnbounded"] 1
    let ⟨_, h⟩ ← Recursion.Ranked.recover (lfp i) lfpType
    return ⟨_, .lfp i h⟩
  | .exist => do
    let i ← import? w ["Map", "any"] 2
    let ⟨_, h⟩ ← Recursion.Ranked.recover (exist i) existType
    return ⟨_, .exist i h⟩
  | .bindings => do
    let i ← import? w ["Set_extra", "toList"] 1
    let j ← import? w ["Basic_classes", "#instance:13901"] 2
    let k ← import? w ["Map", "toSet"] 2
    let ⟨_, h⟩ ← Recursion.Ranked.recover (bindings i j k) bindingsType
    return ⟨_, .bindings i j k h⟩
  | .foldRight => do
    let i ← import? w ["List", "foldr"] 2
    let ⟨_, h⟩ ← Recursion.Ranked.recover (foldRight i) foldType
    return ⟨_, .foldRight i h⟩

end Silmaril.Logic.Lem.Directives.Refactoring.Imports.Transform
