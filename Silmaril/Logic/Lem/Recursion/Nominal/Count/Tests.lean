module

public import Silmaril.Logic.Lem.Recursion.Nominal.Count.Thms
public import Silmaril.Logic.Lem.Recursion.Source.StandardTests
meta import Silmaril.Logic.Lem.Recursion.Nominal.Count.Thms
meta import Silmaril.Logic.Lem.Recursion.Source.StandardTests

/-! # Specializing the certified traversal on Standard's own carriers -/

namespace Silmaril.Logic.Lem.Recursion.Nominal.Count.Tests

open Core

-- Pinned tests/backends/classes2.lem, lines 3–20. See NOTICES/Lem/LICENSE.
-- Num supplies the required numeral and addition instances.
@[expose] public def defs := "open import Num
class ( Count 'a )
  val to_num : 'a -> nat
end
instance (Count nat)
  let to_num x = x
end
instance (Count bool)
  let to_num x = if x then 0 else 1
end
type bintree 'a =
 | Leaf of 'a
 | Node of bintree 'a * bintree 'a"

@[expose] public def client := "open import Classes2 Num
val boolMethod : bool -> nat
let boolMethod x = to_num x
val natMethod : nat -> nat
let natMethod x = to_num x
val plus : nat -> nat -> nat
let plus a b = a + b
val example : bintree bool
let example = Node (Leaf true) (Node (Leaf false) (Leaf false))
val integers : bintree nat
let integers = Node (Node (Leaf 2) (Leaf 5)) (Leaf 8)"

def input (src : String) : Elaboration.Sources :=
  [("client.lem", client), ("classes2.lem", src), ("num.lem", Source.StandardTests.numbers)]

/-- Require the actual declaration, including both ordered layouts.
The same-spelled type in a different program might have no children. -/
public def realized {t ss} (d : Lem.Standard.Linked t ss) :
    Elaboration.Check {old : List TypeCtor // (family old).Realizes d.development.world.types} := do
  let b := d.development
  let P := d.prepared.groups
  match fs : P.families with
  | [] => Elaboration.reject default "missing bintree"
  | g :: _ =>
    let old := g.schema.header.old
    if same : g.schema = ⟨header old, family old⟩ then
      have real := P.realizes g (by rw [fs]; exact List.mem_cons_self)
      have h : (family old).Realizes b.world.types := by
        rw [same] at real
        rw [b.files.extension.types_eq]
        exact real
      return ⟨old, h⟩
    else Elaboration.reject default "unexpected bintree schema"

public def evalCounts {t ss} (d : Lem.Standard.Linked t ss) : Elaboration.Check (Nat × Nat) := do
  let b := d.development
  let ⟨old, h⟩ ← realized d
  let _ := b.world.types
  let read := Spine.Tests.readValue b
  let (m : Bool → Nat) ← read "boolMethod" (.arr .bool .nat)
  let (n : Nat → Nat) ← read "natMethod" (.arr .nat .nat)
  let (plus : Nat → Nat → Nat) ← read "plus" (.arr .nat (.arr .nat .nat))
  let xs ← read "example" (.named ((header old).head root) Fin.elim0 (fun _ => .bool))
  let ys ← read "integers" (.named ((header old).head root) Fin.elim0 (fun _ => .nat))
  return (compute h (fun _ => ⟨Bool, false⟩) xs m plus, compute h (fun _ => ⟨Nat, 0⟩) ys n plus)

private def integrate (t : Surface.Target) (src : String) : Elaboration.Check (Nat × Nat) :=
  (Lem.Standard.linkSources t (input src)).bind evalCounts

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (integrate t defs).toOption == some (2, 15)

-- An additional nullary constructor invalidates the two-clause certificate.
#guard match integrate .hol (defs ++ " | Other") with
  | .error e => e.message == "unexpected bintree schema"
  | .ok _ => false

-- The automatic source checker has no evidence for this descent.
private def body := "val count : bintree nat -> nat
let rec count t = match t with
   Leaf v -> v
 | Node t1 t2 -> count t1 + count t2
end
declare termination_argument count = automatic"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let sources := input (defs ++ "\n" ++ body)
  (Elaboration.parseSources sources).isOk && !(Lem.Standard.linkSources t sources).isOk

end Silmaril.Logic.Lem.Recursion.Nominal.Count.Tests
