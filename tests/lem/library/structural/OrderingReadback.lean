module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Thms

/-! # Ground kernel names for the ordering client

The declaration slices omit printer directives. This explicit table
specifies the allowed native names. Only occurrences in the linked
claim supply candidate instances. Decoding checks the whole term.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient
open Core Elaboration

def route (isa : Bool) (root : String) : Key → Key
  | ["Either", "Left"] => if isa then ["Sum_Type", "Inl"] else ["sum", "INL"]
  | ["Either", "Right"] => if isa then ["Sum_Type", "Inr"] else ["sum", "INR"]
  | ["Maybe", "Nothing"] => if isa then ["Option", "option.None"] else ["option", "NONE"]
  | ["Maybe", "Just"] => if isa then ["Option", "option.Some"] else ["option", "SOME"]
  | ["Function", "id"] => if isa then ["Fun", "id"] else ["combin", "I"]
  | ["Bool", "not"] => Boolean.name isa .neg
  | ["Bool", "<->"] => Boolean.name isa (.bin .equiv)
  | ["Either", "either_setElemCompare"] => [if isa then "Lem_either" else "lem_either", "either_setElemCompare"]
  | ["Maybe", "maybeCompare"] => [if isa then "Lem_maybe" else "lem_maybe", "maybeCompare"]
  | ["Basic_classes", "boolCompare"] => [if isa then "Lem_basic_classes" else "lem_basic_classes", "boolCompare"]
  | [m, f] => if m = root then [Directives.Linker.Output.moduleName (if isa then .isabelle else .hol) root, f] else []
  | _ => []

def constructors : List Key := [["Maybe", "Nothing"], ["Maybe", "Just"], ["Either", "Left"], ["Either", "Right"]]

def fromLookup (w : World) (k : Key) (s : Scheme) (z : w.frag.Const s) :
    Option {name // w.lookup name = some ⟨s, z⟩} :=
  match eq : w.lookup k with
  | some ⟨a, c⟩ =>
    if h : a = s then (w.symbolEq s (h ▸ c) z).map fun e => ⟨k, by cases h; cases e.down; exact eq⟩
    else none
  | none => none

variable {t ss} (d : Standard.Linked t ss)
def ids : d.development.world.Identities := fun s z =>
  d.development.files.extension.trackKeys (fun _ _ => none) s z <|>
  constructors.findSome? fun k => fromLookup _ k s z

def table (root : String) (c : Claim d.development.world) : ImportsTable d.development.world.frag :=
  let name := fun (r : Ref _ 0) => route (t == .isabelle) root (((ids d _ r.sym).map (·.val)).getD [])
  let rs := (Lem.ToHOL.refs c.term).eraseDupsBy fun x y =>
    (Directives.Linker.sameRef d.development.world.symbolEq x y).isSome
  ⟨name, rs⟩

def header (t : Surface.Target) (root label : String) : Fields :=
  [if t == .isabelle then "isabelle" else "hol", "claim",
   Directives.Linker.Output.moduleName t root ++ "Auxiliary", label]

def comparison (root : String) (c : Claim d.development.world) (xs : Fields) :
    Option (PLift (read (table d root c) (xs.take 4) .bool xs = some c.term)) := do
  guard (t == .hol || t == .isabelle)
  let label ← xs[3]?
  guard (c.key == [root, label] && xs.take 4 == header t root label)
  match h : read (table d root c) (xs.take 4) .bool xs with
  | none => none
  | some u =>
    let ⟨e⟩ ← Directives.Linker.sameSyntaxWith d.development.world.symbolEq u.erase c.term.erase
    return ⟨h.trans (congrArg some (Term.erase_injective e))⟩

/-- In shared coordinates the named sum comparator need only satisfy
the four constructor equations. Other operations must agree at the
instances actually used by this claim. -/
def laws {w : World} (L : Sums.Inputs w) (z : Sums.Saved L)
    (K : @Model w.types w.frag) (r : Ref w.frag 0) : Prop :=
  (∃ σ, r = ⟨Sums.sig, z.sym, σ⟩ ∧
    Sums.Equations L (Comparison.assign w σ) (K _ z.sym (Comparison.assign w σ))) ∨ AgreesAt K w.runtime r

theorem nativeValue (root : String) (c : Claim d.development.world) (xs : Fields)
    (ok : (comparison d root c xs).isSome)
    (L : Sums.Inputs d.development.world) (z : Sums.Saved L)
    (K : @Model d.development.world.types d.development.world.frag)
    (same : ∀ r ∈ Lem.ToHOL.refs c.term, laws L z K r) :
    (table d root c).truth? K xs = some c.run := by
  let _ := d.development.world.types
  have eq := ((comparison d root c xs).get ok).down
  erw [ImportsTable.truth?, eq, Option.map_some]
  apply congrArg some
  have h := eval_expansions (l := Term.global) (M := K) (r := Term.global) (N := d.development.world.runtime)
    c.term (by
      intro r hr
      rcases same r hr with ⟨σ, rfl, e⟩ | e
      · exact (Sums.instance_iff L (by rw [d.development.files.extension.rules_eq]; rfl) z K σ).mp e
      · exact e) (fun i => i.elim0)
  exact (Directives.Linker.eval_beta K _ _ _).symm.trans (h.trans (Directives.Linker.eval_beta _ _ _ _))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient
