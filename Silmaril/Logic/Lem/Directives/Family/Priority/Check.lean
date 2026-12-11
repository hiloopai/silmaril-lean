module

public import Silmaril.Logic.Lem.Directives.Family.Priority.Defs

/-! # Resolve a constructor column and check its most recent matching declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family.Priority
open Elaboration
open CrossTarget.Scheduled (Site sites)

def readHeads (ns : Namespace) (names : List String) : (ps : List Surface.Pattern) → Check {ks // Heads ns names ps ks}
  | [] => return ⟨[], .nil⟩
  | ⟨_, .wild⟩ :: ps => do
    let tail ← readHeads ns names ps
    return ⟨tail.val, .wild tail.property⟩
  | ⟨_, .app p args⟩ :: ps => do
    let k ← Linker.address ns .function p
    let tail ← readHeads ns names ps
    if free : p.rest = [] → p.root.val ∉ names then
      return ⟨⟨p, k.val, args.length⟩ :: tail.val, .app free k.property tail.property⟩
    else reject p.root.span "pattern head shadowed by a local"
  | p :: _ => reject p.span "expected a constructor head or wildcard"

def column (ns : Namespace) (names : List String) (ty : Surface.Path)
    (ps : List Surface.Pattern) : Check (Column ns names ty ps) :=
  match eq : Linker.address ns .ty ty with
  | .error err => .error err
  | .ok k => do
    let r ← readHeads ns names ps
    if h : r.val ≠ [] then return ⟨k.val, k.property, eq, r.val, r.property, h⟩
    else reject ty.root.span "no constructor heads in column"

variable {ns names ty ps} (c : Column ns names ty ps) (t : Surface.Target)

/-- `ok none` leaves ordinary datatype lookup available. An explicit
registration disabling that default without covering the column is an error. -/
def choose {z} (hist : List (Site z)) : Check (Option (Winner c t hist)) :=
  match first : latest c t hist with
  | none =>
    if permitsDefault c t hist then .ok none
    else reject ty.root.span "no explicit family contains the entire column"
  | some a =>
    if eligible : status c t a = .eligible then
      match h : checkSite t a with
      | .error err => .error err
      | .ok q =>
        if ok : q.key = c.key ∧ c.requests.map Request.signature ⊆ signatures t q then
          .ok (some ⟨a, first, eligible, q, h, ok.1, ok.2⟩)
        else reject a.decl.span "winner does not match constructor arities"
    else reject a.decl.span "unresolved pattern family header"

def registered {z} (a : Site z) : List (Key × Nat) :=
  match checkSite t a with
  | .ok q => if q.key = c.key then signatures t q else []
  | .error _ => []

/-- Check the declarations at their original cuts, once per family. -/
def recognized {z} (prior : List (Site z)) : Bool :=
  let keys := prior.flatMap (registered c t)
  c.requests.all fun r =>
    decide (ns.constructorAt (components r.path) = some r.key ∨ r.signature ∈ keys)

/-- Freeze recognition at the use. Later sites may affect the split
but may never turn a previously unregistered bare name into a constructor. -/
def chooseAt {z} (prior later : List (Site z)) : Check (Option (Winner c t (prior ++ later))) :=
  if recognized c t prior then choose c t (prior ++ later)
  else reject ty.root.span "pattern head not established before this match"

/-- All actual selected installation sites, in the order of this link. -/
def linked {reg w fs} (b : Build t reg w fs) := choose c t (sites b.files)

end Silmaril.Logic.Lem.Directives.Family.Priority
