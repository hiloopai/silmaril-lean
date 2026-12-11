module

public import Silmaril.Logic.Lem.Indreln.Generation.Mode.Defs
public import Silmaril.Logic.Lem.Elaboration.Signature.Defs

/-! # Witness, checker and function requests on a relation header -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source

open Generation
open Elaboration (components Check reject)

def direction (input : Bool) : String := if input then "input" else "output"

def choiceName : Choice → String
  | .list => "list"
  | .option => "option"
  | .unique => "unique"
  | .pure => "pure"

inductive Token : Surface.TypeNode → String → Prop where
  | mk {p s} : components p = [s] → Token (.app p []) s

def token (t : Surface.Ty) : Check {s // Token t.val s} :=
  match t with
  | ⟨_, .app ⟨x, []⟩ []⟩ => .ok ⟨x.val, .mk rfl⟩
  | _ => reject t.span "expected unqualified mode token"

def readDirection (t : Surface.Ty) : Check {b // Token t.val (direction b)} := do
  let ⟨s, hs⟩ ← token t
  if h : s = "input" then return ⟨true, show Token t.val "input" from h ▸ hs⟩
  else if h : s = "output" then return ⟨false, show Token t.val "output" from h ▸ hs⟩
  else reject t.span "expected one input or output per relation argument"

def noArgs (wit : Bool) (out : Choice) : Mode 0 := ⟨Fin.elim0, wit, out⟩

def addArg {d : Nat} (b : Bool) (rest : Mode d) : Mode (d+1) :=
  ⟨Fin.cons b rest.input, rest.witness, rest.choice⟩

/-- In the pinned converter bare pure and wrappers around unit have
inconsistent witness flags. Use the default or unit for plain pure. -/
inductive SpecifiesMode (wit : Option String) : {d : Nat} → Surface.TypeNode → Mode d → Prop where
  | arrow {a b v d} {m : Mode d} : Token a.val (direction v) → SpecifiesMode wit b.val m →
      SpecifiesMode wit (.arrow a b) (addArg v m)
  | last {t v} : Token t (direction v) → SpecifiesMode wit t (addArg v (noArgs false .pure))
  | unit {t} : Token t "unit" → SpecifiesMode wit t (noArgs false .pure)
  | witness {t s} : wit = some s → Token t s → SpecifiesMode wit t (noArgs true .pure)
  | simple {t out} : out ≠ .pure → Token t (choiceName out) → SpecifiesMode wit t (noArgs false out)
  | wrapped {p t out s} : components p = [choiceName out] → wit = some s → Token t.val s →
      SpecifiesMode wit (.app p [t]) (noArgs true out)

def readChoice (s : String) : Option {out // s = choiceName out} :=
  if h : s = "list" then some ⟨.list, h⟩
  else if h : s = "option" then some ⟨.option, h⟩
  else if h : s = "unique" then some ⟨.unique, h⟩
  else if h : s = "pure" then some ⟨.pure, h⟩
  else none

def readEnd (wit : Option String) (t : Surface.Ty) :
    Check {v : Mode 0 // SpecifiesMode wit t.val v} :=
  match t with
  | ⟨span, .app ⟨x, []⟩ [u]⟩ => do
    let some ⟨out, ho⟩ := readChoice x.val | reject span "unknown result mode"
    let ⟨s, hs⟩ ← token u
    if h : wit = some s then return ⟨noArgs true out, .wrapped (congrArg (fun z => [z]) ho) h hs⟩
    else reject u.span "expected the declared witness type"
  | other => do
    let ⟨s, hs⟩ ← token other
    if h : s = "unit" then return ⟨_, .unit (h ▸ hs)⟩
    else if h : wit = some s then return ⟨_, .witness h hs⟩
    else
      let some ⟨out, ho⟩ := readChoice s | reject other.span "unknown result mode or witness"
      if h : out ≠ .pure then return ⟨_, .simple h (ho ▸ hs)⟩
      else reject other.span "use unit or omit the tail for default pure choice"

def readMode (wit : Option String) :
    (d : Nat) → (t : Surface.Ty) → Check {v : Mode d // SpecifiesMode wit t.val v}
  | 0, t => readEnd wit t
  | d+1, ⟨_, .arrow a b⟩ => do
    let ⟨v, hv⟩ ← readDirection a
    let ⟨rest, hr⟩ ← readMode wit d b
    return ⟨addArg v rest, .arrow hv hr⟩
  | 1, t => do
    let ⟨v, hv⟩ ← readDirection t
    return ⟨addArg v (noArgs false .pure), .last hv⟩
  | _+2, t => reject t.span "missing mode arguments"

variable {n : Nat} {F : Core.Fragment} (rs : List Surface.Relation)
  {σ : Signature n rs.length} (B : Block F σ)

def witnessNames : List String := rs.filterMap fun r => r.witness.map (·.val)

def extras : List String :=
  (rs.flatMap fun r => (r.check.toList.map (·.val)) ++ r.functions.map (·.1.val)) ++
    B.rules.filterMap fun r =>
      if (rs.get r.head.rel).witness.isSome then some (constructorName r) else none

def generates : Bool :=
  rs.any fun r => r.witness.isSome || r.check.isSome || !r.functions.isEmpty

def Dependencies : Prop :=
  (∀ i, (rs.get i).check.isSome → (rs.get i).witness.isSome) ∧
  ∀ k : Slot B, ∀ j : Child (clause B k),
    let parent := rs.get (clause B k).head.rel
    let sub := rs.get (child (clause B k) j).rel
    (parent.witness.isSome → sub.witness.isSome) ∧ (parent.check.isSome → sub.check.isSome)

instance : Decidable (Dependencies rs B) := by
  unfold Dependencies Slot Child
  infer_instance

abbrev Functions (i : Fin rs.length) := Fin (rs.get i).functions.length

def functionName (i : Fin rs.length) (j : Functions rs i) : String :=
  ((rs.get i).functions.get j).1.val

abbrev Request (σ : Signature n rs.length) (i : Fin rs.length) (j : Functions rs i) :=
  {mode : Mode (σ i).arity // SpecifiesMode ((rs.get i).witness.map (·.val))
    ((rs.get i).functions.get j).2.val mode}

end Silmaril.Logic.Lem.Indreln.Source
