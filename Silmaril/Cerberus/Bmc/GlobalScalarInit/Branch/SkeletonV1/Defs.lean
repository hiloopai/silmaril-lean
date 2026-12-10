module

public import Silmaril.Logic.Smt.SExpr.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.SkeletonV1

open Silmaril.Logic.Smt

inductive Kind where
  | load | store | ptrValidForDeref
  deriving DecidableEq, Repr

structure Row where
  id : Nat
  thread : Int
  kind : Kind
  positive : Bool
  guard : SE

abbrev Edges := List (Nat × Nat)

structure Capture where
  functionKey : Nat
  initialThread : Int
  rows : List Row
  initial : List Nat
  ordinary : List Nat
  rawPo : Edges
  rawCtrl : Edges
  po : Edges
  asw : Edges
  ctrl : Edges

private def hexName (s : String) : Bool :=
  match s.toList with
  | 'h' :: digits => !digits.isEmpty && digits.length % 2 == 0 &&
    digits.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))
  | _ => false

private def guardShape : Nat → SE → Bool
  | _ + 1, .atom "true" | _ + 1, .atom "false" => true
  | _ + 1, .list [.atom "const", .atom s, .atom "bool"] => hexName s
  | _ + 1, .list [.atom "is", .atom ctor,
      .list [.atom "const", .atom s, .list [.atom "datatype", .atom ty]]] =>
    hexName ctor && hexName s && hexName ty
  | fuel + 1, .list [.atom "not", x] => guardShape fuel x
  | fuel + 1, .list (.atom op :: xs) => (op == "and" || op == "or") && xs.all (guardShape fuel)
  | _, _ => false

private def nat : SE → Option Nat
  | .atom s => do
    let n ← s.toNat?
    if toString n == s then some n else none
  | _ => none

private def row : SE → Option Row
  | .list [i, .atom t, .atom k, .atom pol, g] => do
    let tid ← t.toInt?
    if toString tid != t || !guardShape 64 g then none else
      let kind ← match k with
        | "load-int-na" => some Kind.load
        | "store-int-na" => some Kind.store
        | "ptr-valid-for-deref" => some Kind.ptrValidForDeref
        | _ => none
      let positive ← match pol with
        | "pos" => some true
        | "neg" => some false
        | _ => none
      return ⟨← nat i, tid, kind, positive, g⟩
  | _ => none

private def edges (xs : List SE) : Option Edges := xs.mapM fun
  | .list [a, b] => do return (← nat a, ← nat b)
  | _ => none

private def require (b : Bool) (message : String) : Except String Unit :=
  if b then .ok () else .error message

/-- Unmasked carrier and relation checks. The raw lists are never replaced by
these projections. V1 admits only one ordinary thread and no parent edges. -/
def Capture.validate (c : Capture) : Except String Unit := do
  let ids := c.rows.map Row.id
  require (ids.length == ids.eraseDups.length) "duplicate action ID"
  require (c.rows.all fun a => a.thread == c.initialThread || a.thread ≥ 0) "thread tag"
  require ((c.rows.filterMap fun a => if a.thread == c.initialThread then some a.id else none) == c.initial &&
    (c.rows.filterMap fun a => if a.thread != c.initialThread then some a.id else none) == c.ordinary)
    "initial/ordinary partition"
  let ordinaryThreads := (c.rows.filterMap fun a => if a.thread == c.initialThread then none else some a.thread).eraseDups
  require (ordinaryThreads.length == 1 && !c.initial.isEmpty) "thread profile"
  let tid i := (c.rows.find? fun a => a.id == i).map Row.thread
  require ([c.rawPo, c.rawCtrl, c.po, c.asw, c.ctrl].all fun es =>
    es.all fun (a,b) => a != b && ids.contains a && ids.contains b) "relation endpoints"
  require (c.po == c.rawPo.filter (fun (a,b) => tid a == tid b) && c.asw.isEmpty) "po/asw projection"
  require (c.ctrl == c.rawCtrl.filter c.po.contains) "ctrl projection"

/-- Parse the recorded fields without enforcing projection equations. This
allows independent comparison to a prediction from the pre-stage input.
The capture is one versioned generator-stage observation, not an execution
or a SMT model. Guards are structured Z3 Boolean applications; named atoms are
opaque, hex-encoded symbol bytes, not interpreted source conditions. -/
def parse (input : String) : Except String Capture := do
  require (input.utf8ByteSize ≤ 128 * 1024) "skeleton size"
  let some [.list [.atom "skeleton-v1",
    .list [.atom "stage", .atom "conc-actions-after-mk-preexec-before-memory"],
    .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
    .list [.atom "function-key", fn], .list [.atom "initial-tid", .atom "-1"],
    .list [.atom "rows", .list rs], .list [.atom "initial", .list is], .list [.atom "ordinary", .list os],
    .list [.atom "raw-po", .list rp], .list [.atom "raw-ctrl", .list rc],
    .list [.atom "po", .list p], .list [.atom "asw", .list a], .list [.atom "ctrl", .list ctrl]]] :=
      readForms input.toUTF8.data.toList | .error "skeleton envelope"
  let some c := (do
    return ⟨← nat fn, -1, ← rs.mapM row, ← is.mapM nat, ← os.mapM nat,
      ← edges rp, ← edges rc, ← edges p, ← edges a, ← edges ctrl⟩ : Option Capture)
    | .error "skeleton row, guard or edge syntax"
  return c

/-- Parse and enforce the original V1 structural and projection checks. -/
def decode (input : String) : Except String Capture := do
  let c ← parse input
  c.validate
  return c

end Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.SkeletonV1
