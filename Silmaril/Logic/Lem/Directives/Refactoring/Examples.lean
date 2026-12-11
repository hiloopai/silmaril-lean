module

public import Silmaril.Logic.Lem.Directives.Refactoring.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Directives.Refactoring.Thms

/-! # Five outputs of Lem's refactoring backend

The function example removes a stale rename. The set, datatype, sized packet and
partial application examples use the emitted bytes unchanged.
`tests/lem/refactoring.py` runs the command, re-checks the output
upstream and replays both prover selections.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Examples
open Shallow

set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

namespace Rename

def src := lem_files% ["example.lem" => "let my_fun x y z = z
declare {lem} rename function my_fun = my_fun'
declare lem target_rep function my_fun x y z = `my_fun'` (x, y) true z
let test a b c = my_fun a b c
assert yes : test false false true
"]

def dst := lem_files% ["example.lem" => "let my_fun' x y z=  z
declare lem target_rep function my_fun' x y z = `my_fun'` (x, y) true z
let test a b c=  my_fun' (a, b) true c
assert yes : test false false true
"]

def linked := Relinked.parsed src dst
  (success (Standard.prepare .hol src.val) (by lem_rfl)) (by lem_rfl) (by lem_rfl)
abbrev b := linked.val

/-- Both polymorphic functions and the assertion agree after re-linking. -/
theorem validated : b.Validated (renames src.val) :=
  ((b.validate (renames src.val)).toOption.get (by lem_rfl)).down

end Rename

namespace Box

def src := lem_files% ["example.lem" => "type box 'a = Empty | Box of 'a
val wrap : forall 'a. 'a -> box 'a
let lem_transform wrap x = Box x
val make : forall 'a. 'a -> box 'a
let make x = wrap x
"]

def dst := lem_files% ["example.lem" => "type box 'a = Empty | Box of 'a
val wrap : forall 'a. 'a -> box 'a
let inline wrap x = Box x
val make : forall 'a. 'a -> box 'a
let make x=  Box x
"]

def linked := Relinked.parsed src dst
  (success (Standard.prepare .hol src.val) (by lem_rfl)) (by lem_rfl) (by lem_rfl)
abbrev b := linked.val

/-- The same allocated variant is present on both sides of the inline edit.
The two constructor functions, wrap and make agree at every instance. -/
theorem validated : b.Validated [] := ((b.validate []).toOption.get (by lem_rfl)).down

end Box

namespace Packet

def src := lem_files% ["example.lem" => "type packet ''n 'a = Pack of vector 'a ''n
val relay : forall 'a. packet 2 'a -> packet 2 'a
let lem_transform relay xs = xs
val emit : forall 'a. packet 2 'a -> packet 2 'a
let emit xs = relay xs
"]

def dst := lem_files% ["example.lem" => "type packet ''n 'a = Pack of vector 'a ''n
val relay : forall 'a. packet 2 'a -> packet 2 'a
let inline relay xs = xs
val emit : forall 'a. packet 2 'a -> packet 2 'a
let emit xs=  xs
"]

def plan := success (Standard.prepare .hol src.val) (by lem_rfl)
def linked := Relinked.parsed src dst plan (by lem_rfl) (by lem_rfl)
abbrev b := linked.val

theorem validated : b.Validated [] := ((b.validate []).toOption.get (by lem_rfl)).down

/-- The two functions use width two. The exported Pack constructor
agrees for every width, including zero, and every element type. -/
theorem pack : Families.Agrees b.before.world b.after.world ["Example", "Pack"] ["Example", "Pack"] :=
  validated.family (p := ["Example", "Pack"]) (of_decide_eq_true (by lem_rfl))

def wider := lem_files% ["example.lem" => "type packet ''n 'a = Pack of vector 'a ''n
val relay : forall 'a. packet 2 'a -> packet 2 'a
let inline relay xs = xs
val emit : forall 'a. packet 3 'a -> packet 3 'a
let emit xs=  xs
"]
def wrong := (Relinked.parsed src wider plan (by lem_rfl) (by lem_rfl)).val
def key := ["Example", "emit"]

theorem different : (wrong.before.world.lookup key).map Sigma.fst ≠
    (wrong.after.world.lookup (valueName [] key)).map Sigma.fst := by
  let _ := Library.Adapter.sameScheme
  exact of_decide_eq_false (by lem_rfl)

/-- Both identity functions still link and the datatype layout is
unchanged. Their different widths refute the observation contract. -/
theorem incompatible : ¬ wrong.Validated [] :=
  fun h => different (h.scheme (p := key) (of_decide_eq_true (by lem_rfl)))

end Packet

namespace SetAlias

def src := lem_files% ["prelude.lem" => "type NAT = nat\ntype SET 'a 'b = set 'a\n",
  "example.lem" => "open import Prelude
declare {lem} rename type nat = NAT
declare lem target_rep type set 'a = `SET` 'a 'a
val copy : set nat -> set nat
let copy x = x
"]

def dst := lem_files% ["prelude.lem" => "type NAT = nat\ntype SET 'a 'b = set 'a\n",
  "example.lem" => "open import Prelude
declare {lem} rename type nat = NAT
declare lem target_rep type set 'a =`SET` 'a 'a
val copy : SET NAT NAT -> SET NAT NAT
let copy x=  x
"]

def plan := success (Standard.prepare .hol src.val) (by lem_rfl)
def linked := Relinked.parsed src dst plan (by lem_rfl) (by lem_rfl)
abbrev b := linked.val
def names := renames src.val

/-- With the explicit aliases in Prelude, the emitted declaration of
`copy` preserves its type, source grouping and meaning. -/
theorem validated : b.Validated names := ((b.validate names).toOption.get (by lem_rfl)).down

def bad := lem_files% ["prelude.lem" => "type NAT = nat\ntype SET 'a 'b = set 'a\n",
  "example.lem" => "open import Prelude
declare {lem} rename type nat = NAT
declare lem target_rep type set 'a =`SET` 'a 'a
val copy : SET bool NAT -> SET bool NAT
let copy x=  x
"]
def wrong := (Relinked.parsed src bad plan (by lem_rfl) (by lem_rfl)).val
def key := ["Example", "copy"]

theorem different : (wrong.before.world.lookup key).map Sigma.fst ≠
    (wrong.after.world.lookup (valueName names key)).map Sigma.fst := by
  let _ := Library.Adapter.sameScheme
  exact of_decide_eq_false (by lem_rfl)

/-- Changing the first actual parameter changes the element type.
Both files still link, but they cannot satisfy the observation contract. -/
theorem incompatible : ¬ wrong.Validated names :=
  fun h => different (h.scheme (p := key) (of_decide_eq_true (by lem_rfl)))

example : (wrong.validate names).isOk = false := by lem_rfl

end SetAlias

namespace Capture

def src := lem_files% ["example.lem" => "val choose : bool -> bool -> bool
let choose a b = a
val first : bool -> bool -> bool
let lem_transform first x y = choose x y
val partial : bool -> bool -> bool
let partial y = first y
assert positive : partial true false
assert negative : partial false true
"]

def dst := lem_files% ["example.lem" => "val choose : bool -> bool -> bool
let choose a b=  a
val first : bool -> bool -> bool
let inline first x y = choose x y
val partial : bool -> bool -> bool
let partial y=  (fun y->choose y y)
assert positive : partial true false
assert negative : partial false true
"]

def linked := Relinked.parsed src dst
  (success (Standard.prepare .hol src.val) (by lem_rfl)) (by lem_rfl) (by lem_rfl)
abbrev b := linked.val

def left := lem_claim% b.before ["Example", "positive"]
def right := lem_claim% b.after ["Example", "positive"]

theorem flipped : left.claim.run = true ∧ right.claim.run = false :=
  ⟨by lem_rfl, by lem_rfl⟩

def x := lem_goal% b.before ["Example", "positive"]
def y := lem_goal% b.after ["Example", "positive"]

/-- Both texts typecheck. No proof of semantic correspondence exists
for the indicated observations, irrespective of the comparison algorithm. -/
theorem captured : ¬ b.Validated (renames src.val) := by
  rw [show renames src.val = [] by lem_rfl]
  exact fun h => Bool.noConfusion (flipped.1.symm.trans
    ((h.concrete x y (c := left.claim) (d := right.claim) (by lem_rfl) (by lem_rfl)).trans flipped.2))

example : (b.validate (renames src.val)).isOk = false := by lem_rfl

end Capture
end Silmaril.Logic.Lem.Directives.Refactoring.Examples
