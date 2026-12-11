module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Defs

/-! # Reading exact qualified Machine_word constants in their native order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
open Core Elaboration CrossTarget Observations
open Standard.VerifiedTargets.Emitted (Fields)
open Assertions (isa)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
  (c : Linked.Certificate d) {a : Ty 0}

abbrev ref (x : Symbol d ⟨0, a⟩) : Ref (F d) 0 := ⟨_, x, Ty.param⟩
def embed (x : Symbol d ⟨0, a⟩) : Closed (F d) a :=
  (ref d x).term a.subst_id

theorem embed_eq (x : Symbol d ⟨0, a⟩) :
    value d c (embed d x) = model d c _ x Fin.elim0 := by
  let _ := D d
  unfold value embed Term.value; exact eq_of_heq (Ref.eval_term _ _ _ _ _)

def orders : List Compare := [.signedLess, .signedLessEq, .unsignedLess, .unsignedLessEq]
def order? (o : Compare) (w : Width d) : Option (Rel d (ty w.n)) := do
  let u ← Schemas.lookup d (Word.Symbol.compare o).key (Word.Symbol.compare o).scheme
  if h : Agreement.supplied d (.compare o) then return .order o w u h else none

def instances : List (Ref (F d) 0) :=
  let ws := sizes d
  let ops := (operations d).attach.map fun s => ref d (.op s.val s.property)
  let eqs := ([Ty.bool, .nat, int, bits] ++ ws.map (fun (w : Width d) => ty w.n)).filterMap fun a =>
    (dec? d c.shapes a).map fun i => ref d (.rel (.eq a i))
  let cmps := ws.flatMap fun w =>
    orders.filterMap fun o => (order? d o w).map (fun q => ref d (.rel q))
  ref d .neg :: ops ++ eqs ++ cmps ++ ws.map (fun w => ref d (.bind (ty w.n)))

def reference (r : Ref (F d) 0) := "const" :: key d r.sym ++ fieldTy r.type

def render : {m : Nat} → Core.Linked (F d) 0 m → Fields
  | _, .bool b => [if b then "true" else "false"]
  | _, .app f x => "app" :: render f ++ render x
  | _, .global r => reference d r
  | _, .var i => ["bound", toString i.val]
  | _, .lam a x => "abs" :: fieldTy a ++ render x

def row (k : String) (u : Closed (F d) .bool) :=
  [if isa t then "isabelle" else "hol", "claim", machine t ++ "Auxiliary", k, "bool"] ++ render d u.erase

abbrev Table := List (Fields × Ref (F d) 0)
def table : Table d := (instances d c).map fun r => (reference d r, r)

/-- The shared ground type reader only knows the fixed 32- and 64-bit
types. Here every accepted constant has its complete monomorphic type
in the lookup key. The only bound variables are words. -/
def read (xs : Table d) : (fuel m : Nat) → Fields → Option (Core.Linked (F d) 0 m × Fields)
  | 0, _, _ => none
  | _ + 1, _, "true" :: rest => some (.bool true, rest)
  | _ + 1, _, "false" :: rest => some (.bool false, rest)
  | _ + 1, m, "bound" :: k :: rest => do
    let j ← (List.finRange m).find? (fun j => k == toString j.val)
    return (.var j, rest)
  | n + 1, m, "abs" :: a :: rest => do
    let w ← (sizes d).find? fun w => fieldTy (ty w.n) == [a]
    let (x, ys) ← read xs n (m + 1) rest
    return (.lam (ty w.n) x, ys)
  | n + 1, m, "app" :: rest => do
    let (f, ys) ← read xs n m rest
    let (x, zs) ← read xs n m ys
    return (.app f x, zs)
  | _ + 1, _, rest => do
    let [(pre, r)] := xs.filter (fun (pre, _) => pre.isPrefixOf rest) | none
    return (.global r, rest.drop pre.length)

def decode (xs : Table d) (k : String) (fs : Fields) :
    Option {p : Closed (F d) .bool // row d k p = fs} := do
  guard (t == .hol || t == .isabelle)
  guard (!fs.contains "unsupported")
  let (e, []) ← read d xs fs.length 0 (fs.drop 5) | none
  let v ← e.check Fin.elim0 .bool
  if h : row d k v = fs then some ⟨v, h⟩ else none

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
