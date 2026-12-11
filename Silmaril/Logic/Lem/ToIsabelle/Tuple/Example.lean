module

public import Silmaril.Logic.Lem.ToIsabelle.Tuple.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # An inline client of an Isabelle product import -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Tuple.Example

open Core Standard.VerifiedTargets
open scoped Shallow

/-- The three projection declarations from tuple.lem and a client of
the import. The second claim is deliberately false. -/
def files := lem_files% ["tuple.lem" =>
"val fst : forall 'a 'b. 'a * 'b -> 'a
let fst (v1, v2) = v1
declare isabelle target_rep function fst = `fst`
", "client.lem" =>
"open import Tuple
let inline keep (b : bool) = fst (b, false)
assert yes : keep true
assert no : keep false
"]

def corpus := files.standard .isabelle (by lem_rfl)

theorem linked : Standard.linkSources .isabelle _ = .ok corpus := files.standard_ok _

attribute [local irreducible] corpus

abbrev world := corpus.development.world
abbrev scheme : Scheme := ⟨2, .arr (.prod (.param 0) (.param 1)) (.param 0)⟩
def fst := (Shallow.value? corpus.development ["Tuple", "fst"] scheme).get (by lem_rfl)

theorem realized : Op.fst.Agrees world fst.symbol :=
  ⟨by lem_rfl, fun δ => by lem_rfl⟩

def yes := lem_claim% corpus.development ["Client", "yes"]
def no := lem_claim% corpus.development ["Client", "no"]

/-- Two symbols in the same frame. Both assertions unfold through
keep, stopping at the public fst and the intrinsic pair constructor. -/
def expected {w : Elaboration.World} (i : w.frag.Const scheme) (b : Bool) : Term w.frag (Fin.elim0 : Ctx 0 0) .bool :=
  .app (.global ⟨scheme, i, fun _ => .bool⟩)
    ((((Data.pair .bool .bool).map w.data).app (.bool b)).app (.bool false))

def selected (b : Bool) := if b then yes.claim else no.claim

theorem emitted (b : Bool) :
    unfoldTerm corpus.development.files.extension projections (selected b).term = expected (w := world) fst.symbol b :=
  ((Directives.Linker.sameSyntaxWith_iff world.symbolEq _ _).mp (by cases b <;> lem_rfl)).1

def ground (b : Bool) : Term fragment (Fin.elim0 : Ctx 0 0) .bool :=
  .app (.global (Op.fst.ref (fun _ => .bool)))
    (.app (.app (.global (Op.pair.ref (args₂ .bool .bool))) (.bool b)) (.bool false))

theorem expected_value {w : Elaboration.World} {i : w.frag.Const scheme}
    (h : Op.fst.Agrees w i) (rules : w.rules.isSome) (b : Bool) :
    letI := w.types
    (expected i b).value w.runtime Fin.elim0 = (ground b).value (operations w.types) Fin.elim0 := by
  let _ := w.types
  exact congrArg₂ (fun (f : Bool × Bool → Bool) (g : Bool → Bool → Bool × Bool) => f (g b false))
    (h.instance_eq (fun _ => .bool) Fin.elim0) ((agrees_pair rules).instance_eq (args₂ .bool .bool) Fin.elim0)

theorem result (b : Bool) :
    (selected b).run = @Term.value _ world.types _ _ (operations world.types) (ground b) Fin.elim0 :=
  ((unfold_eval _ (Development.adaptedModel corpus.development).property projections _ Fin.elim0 _).symm.trans
    (congrArg (fun t => @Term.value _ world.types _ _ world.runtime t Fin.elim0) (emitted b))).trans
      (expected_value realized (hasRules corpus) b)

theorem outcomes : yes.Holds ∧ ¬no.Holds :=
  ⟨result true, fun h => Bool.false_ne_true ((result false).symm.trans h)⟩

/-- The positive proposition in the shared ground readback format. -/
def header := ["isabelle", "claim", "ClientAuxiliary", "yes"]
def fields := header ++ ["bool", "app", "const", "Product_Type", "prod.fst", "arr", "prod", "bool", "bool", "bool",
  "app", "app", "const", "Product_Type", "Pair", "arr", "bool", "arr", "bool", "prod", "bool", "bool", "true", "false"]
def instances := Lem.ToHOL.refs (ground true)

theorem readBack : Emitted.read (table instances) header .bool fields = some (ground true) := by lem_rfl

theorem decoded : (Emitted.Subject.claim yes).decode (table instances) fields = some (ground true) := by
  unfold Emitted.Subject.decode
  rw [show (Emitted.Subject.claim yes).header = some header by lem_rfl]
  exact readBack

variable {ss} {p : Standard.Linked .isabelle ss} (I : Imports p.development.world)
  (q : Shallow.NamedClaim p.development ["Client", "yes"])

/-- The intrinsic pair constructor has no public Lem key. Use the
frame's symbol comparator for the source field of the shared certificate. -/
def client? : Option (Emitted.Checked (.claim q) projections (table instances) I.link fields) := do
  if h : (Emitted.Subject.claim q).header = some header then
    let term := ground true
    let unfolded := unfoldTerm p.development.files.extension projections q.claim.term
    let eq ← Directives.Linker.sameSyntaxWith p.development.world.symbolEq (term.map I.link).erase unfolded.erase
    return ⟨term, rfl, by unfold Emitted.Subject.decode; rw [h]; exact readBack,
      Term.erase_injective eq.down⟩
  else none

theorem transferred (c : Emitted.Checked (.claim q) projections (table instances) I.link fields) : q.Holds := by
  have h := Tuple.value_eq c
  rw [I.reduct, c.unique (by unfold Emitted.Subject.decode; rw [c.fields.1]; exact readBack)] at h
  exact h.symm

end Silmaril.Logic.Lem.ToIsabelle.Tuple.Example
