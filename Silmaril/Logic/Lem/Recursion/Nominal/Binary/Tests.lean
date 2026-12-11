module

meta import Lean.Util.CollectAxioms

import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Read
meta import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Read

import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Sum
import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2.Input
meta import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Sum
meta import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2.Input

namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Tests
open Elaboration
open Classes2 (client observe)

private def sources : Sources := Classes2.inputs.val.map fun f => (f.filename, f.source)
private def batch : Sources := sources ++ [("client.lem", client)]
private def edit (ss : Sources) (before after : String) : Sources :=
  ss.map fun (name, text) => (name, text.replace before after)

private def run (ss : Sources) (t : Surface.Target) (k : Elaboration.Key := ["Classes2","to_num_bintree"]) :
    Check (Bool × List Nat) :=
  (parseSources ss).bind fun fs =>
  (Standard.prepare t fs).bind fun p =>
  (linkFilesWith _ _ (adapter p).hooks fs).bind fun b => do
    let part := Component.left (a := rules p.groups t) (b := p.rules) (D := p.types) rfl
    let std := Component.right (a := rules p.groups t) (b := p.rules) (D := p.types) rfl
    let some x := check? part (p.classes.trans std) b k | reject default "missing count equation"
    let read := Written.bundle part (p.classes.trans std)
    unless (CrossTarget.Scheduled.sites b.files).any (fun a =>
        (a.pub.values.map a.scope.key).contains k &&
        (read.install (a.through.rules_eq.symm.trans b.files.extension.rules_eq)
          (a.through.types_eq.symm.trans b.files.extension.types_eq) a.install).isSome) do
      reject default "missing original operand or equation"
    return ((x.sum? std).isSome, ← observe b)

private def signed := edit batch "let rec to_num_bintree"
  "val to_num_bintree : forall 'a. Count 'a => bintree 'a -> nat\nlet rec to_num_bintree"
private def alternate := edit batch "let (+) = natAdd" "let (+) x y = y"
private def later := edit batch "instance forall 'a. Count 'a =>" "instance (NumAdd nat)
  let (+) x y = y
end
instance forall 'a. Count 'a =>"

private def targets := [Surface.Target.hol, .isabelle]

private def accepts (ss : Sources) (out := [2,15,2,15,10,9]) (k := ["Classes2","to_num_bintree"]) (sum := true) :=
  targets.all fun t => (run ss t k).toOption == some (sum, (out : List Nat))

private def rejects (ss : Sources) :=
  targets.all fun t => match run ss t with
    | .error e => e.span.start.file == "classes2.lem"
    | .ok _ => false

#guard accepts batch
#guard accepts signed
#guard accepts (edit signed "(t : bintree 'a) = match" "t : nat = match")
#guard accepts alternate [1,8,1,8,1,0] (sum := false)
-- A later instance affects the product instances but cannot change the fold or its sum certificate.
#guard accepts later [2,15,2,15,1,0]
#guard accepts (edit batch "to_num_bintree t1 + to_num_bintree t2"
  "Num.numAdd (to_num_bintree t1) (to_num_bintree t2)")

-- Vary the primary, nominal family, both constructors, class and method.
private def renamed : Sources :=
  [("bintree","rose"),("Leaf","Tip"),("Node","Fork"),("Count","Weight"),("to_num","weigh")].foldl
    (fun ss p => edit ss p.1 p.2) batch

#guard accepts renamed (k := ["Classes2","weigh_rose"])

#guard rejects (edit batch "to_num_bintree t1 +" "to_num_bintree t +")
#guard rejects (edit batch "to_num_bintree t2" "to_num_bintree t1")
#guard rejects (edit batch "Leaf v -> to_num v" "Leaf to_num -> to_num to_num")
#guard rejects (edit batch "Node t1 t2 ->" "Node t1 to_num_bintree ->")
#guard rejects (edit batch " | Node of" " | Empty\n | Node of")
#guard rejects (edit batch "Node of bintree 'a * bintree 'a" "Node of bintree 'a * 'a")
#guard rejects (edit batch "t : bintree 'a" "t : bintree nat")
#guard rejects (edit signed "bintree 'a -> nat" "bintree 'a -> bool")
#guard rejects (edit signed "val to_num_bintree : forall 'a. Count 'a" "class (Size 'a)
  val size_of : 'a -> nat
end
val to_num_bintree : forall 'a. Size 'a")

-- A different return type, a second method and an ordinary local combiner.
private def choice : Sources := [("choice.lem", "class (Test 'v)
  val first : 'v -> bool
  val second : 'v -> bool
end
instance (Test bool)
  let first b = false
  let second b = b
end
type shape 'v = At of 'v | Both of shape 'v * shape 'v
let prefer (p : bool) (q : bool) = p
val inspect : forall 'v. Test 'v => shape 'v -> bool
let rec inspect t = match t with
  At b -> second b
| Both p q -> prefer (inspect p) (inspect q)
end
val t : shape bool
let t = Both (At true) (At false)
let observed = inspect t")]

private def pick (t : Surface.Target) (ss : Sources) : Check Bool :=
  (parseSources ss).bind fun fs =>
  (Standard.prepare t fs).bind fun p =>
  (linkFilesWith _ _ (adapter p).hooks fs).bind fun b => do
    let part := Component.left (a := rules p.groups t) (b := p.rules) (D := p.types) rfl
    let cls := p.classes.trans (Component.right (a := rules p.groups t) (b := p.rules) rfl)
    let some x := check? part cls b ["Choice","inspect"] | reject default "missing choice equation"
    unless x.ops.profile.index.val == 1 do reject default "wrong class method"
    let _ := b.world.types
    let z ← b.exported ⟨⟨default, "Choice"⟩, [⟨default, "observed"⟩]⟩ .bool
    return z.term.value b.world.runtime Fin.elim0

#guard targets.all fun t => (pick t choice).toOption == some true &&
  (pick t (edit choice "(q : bool) = p" "(q : bool) = q")).toOption == some false

run_elab do
  for name in [``Written.equation_iff, ``Written.Reading.runtime, ``Written.Reading.valid, ``Written.reader] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Tests
