module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Basis
public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Digits.Thms
public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Injection.Thms
import Silmaril.Proofs.Logic.Lem.Library.Word.Agreement.Selected.Null
import Silmaril.Proofs.Logic.Lem.Library.Word.Agreement.Selected.Values

/-! # Agreement at actual selected Word bindings and obligations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected
open Core CrossTarget Elaboration
variable {l r : World} {ss : Sources} {hol : Standard.Linked .hol ss} {isa : Standard.Linked .isabelle ss}
  {types : (world hol).types = (world isa).types} {k : Key}

theorem Match.holds_iff (q : Match hol isa types k) : q.left.Holds ↔ q.right.Holds :=
  q.aligned.holds_iff

/-- Transfer in the two linked institutions. This does not invoke a printer. -/
theorem Match.targets (q : Match hol isa types k) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj hol.signature).Entails ∅ (HOL4.FromLem.Family.sentence V q.left.claim.sentence) ↔
      (Development.isabelle.I.obj isa.signature).Entails ∅ (ToIsabelle.translate q.right.claim.sentence) :=
  (Development.obligation_target_iff q.left ((Development.toHOL4 V).ρ.app _) (Development.hol4_expansive V _)).symm.trans
    (q.holds_iff.trans (Development.obligation_target_iff q.right (Development.toIsabelle.ρ.app _)
      (Development.isabelle_expansive _)))

theorem Match.source {path kind ts n e} (q : Match hol isa types (path ++ [n.val]))
    (src : InSources hol.source.inputs path (.claim kind ts n e))
    (h : selected .hol (claimTargets kind ts)) (i : selected .isabelle (claimTargets kind ts))
    (left : (hol.development.obligations.map (·.key)).Nodup)
    (right : (isa.development.obligations.map (·.key)).Nodup) :
    (q.left.claim.kind = kind ∧ q.left.claim.source = e) ∧
    (q.right.claim.kind = kind ∧ q.right.claim.source = e) :=
  ⟨Proofs.source src h left q.left,
    Proofs.source (Except.ok.inj (hol.source.parsed.symm.trans isa.source.parsed) ▸ src) i right q.right⟩

theorem null_aligned (types : l.types = r.types) (ps : List (Compound.Pair l r))
    (p : Sentence l.frag) (q : Sentence r.frag)
    (eq : nullForm l r (p.map (Compound.rename ps)) = nullForm l r (q.map Hom.right)) :
    Compound.Aligned types p q :=
  Proofs.null_aligned types ps p q eq


def null? (types : l.types = r.types) (pairs : List (Compound.Pair l r))
    (p : Sentence l.frag) (q : Sentence r.frag) : Option (PLift (Compound.Aligned types p q)) := do
  let ps := Compound.withUniversal pairs p.body q.body
  let ⟨ok⟩ ← ToIsabelle.Tuple.compareMatrix (l.symbolEq.sum r.symbolEq)
    (nullForm l r (p.map (Compound.rename ps))) (nullForm l r (q.map Hom.right))
  return ⟨null_aligned types ps p q ok⟩

def uses {n d} {Γ : Ctx n d} {a : Ty n} (w : World) (t : Term w.frag Γ a) : List Key :=
  ((ToHOL.refs t).filterMap fun c => match w.observe c.scheme c.sym with
    | .definition k => some k
    | _ => none).eraseDups

/-- Postorder over reachable saved definitions. Fuel, names and visitation
order can affect coverage only. Each inserted pair has its own proof. -/
def Table.visit (types : l.types = r.types) (t : Table l r) (fuel : Nat) (k : Key) : Table l r := Id.run do
  let fuel+1 := fuel | return t
  if t.keep.contains k then return t
  let some b := l.bodyAt k | return t
  let u := (uses l b.term).foldl (fun z j => z.visit types fuel j) t
  -- Isabelle inlines the min/max helpers whereas HOL4 retains calls.
  let next := method? types u.pairs k <|> if k.head? == some "Basic_classes" then
    method? types u.pairs k 1 else none
  match next with
  | some p => return ⟨k :: u.keep, p.val :: u.pairs⟩
  | none => return u

def Table.load (types : l.types = r.types) (t : Table l r) (keys : List Key) (depth := 40) :=
  keys.foldl (fun z k => z.visit types depth k) t

variable (hol isa types)

/-- Compare the full digit functional with the recursive oracle left
free. Uniqueness then identifies the two installed functions. -/
def Table.withDigits? (t : Table (world hol) (world isa)) (depth := 40) :
    Option (Table (world hol) (world isa)) := do
  let ⟨x, u, _⟩ ← Digits.digits? hol
  let ⟨y, v, _⟩ ← Digits.digits? isa
  let deps := t.load types (uses _ u.step) depth
  let ⟨eq⟩ ← Compound.term? deps.pairs types u.step v.step
  return ⟨Digits.key :: deps.keep, ⟨_, x, y, Digits.agree u v eq⟩ :: deps.pairs⟩

/-- Certify the two original typed statements. The fallback uses
the proved inline equation only after checking their symbols. -/
def compare? (t : Table (world hol) (world isa)) (p : Shallow.NamedObligation hol.development k)
    (q : Shallow.NamedObligation isa.development k) : Option (Match hol isa types k) := do
  let x := p.claim.sentence
  let y := q.claim.sentence
  let some ⟨eq⟩ := Compound.sentence? t.pairs types x y <|> null? types t.pairs x y | none
  return ⟨p, q, eq⟩

def claim? (t : Table (world hol) (world isa)) (k : Key) : Option (Match hol isa types k) :=
  match h : hol.development.obligation? k, i : isa.development.obligation? k with
  | some x, some y => compare? hol isa types t ⟨x,h⟩ ⟨y,i⟩
  | _, _ => none

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected
