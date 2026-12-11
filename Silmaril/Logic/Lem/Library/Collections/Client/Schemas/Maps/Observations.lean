module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Views
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Maps.Views

/-! # Checking domain, range, graph, membership and finite size -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
local notation "ε" => (Fin.elim0 : TyEnv 0)
local notation "η " i:arg => (@Recursion.emptyEnv (types (Input.base i)) 0 ε)
local notation "E " i:arg u:arg => (@Term.eval _ (types (Input.base i)) _ (Input.model i) ε _ _ _ u (η i))
variable {w : World} (i : Input w) {a : Ty 0}

theorem graph_exact (m : Finite Bool) : Map.graph (Map.read m) = ↑(entries m) :=
  Proofs.graph_exact m

theorem keys_exact {V} (m : Finite V) : (fun k => (Map.read m k).isSome) = Sets.char ↑m.keys :=
  Proofs.keys_exact m

theorem char_inj {A : Type} : Function.Injective (fun s : Finset A => Sets.char (s : Set A)) :=
  Proofs.char_inj

theorem display_value [DecidableEq (i.val a)] (test : Test i a) (xs : List (Atom i a)) :
    i.v (displayTerm i test xs) = Sets.char (↑(xs.map Read.out).toFinset : Set (i.val a)) :=
  Proofs.display_value i test xs

theorem size_value (u : Slot i .size) (dict : Closed w .bool) (xs : View i .nat) :
    i.v (lem_app% (size u.val .nat) [dict, xs.term]) = xs.out.card :=
  Proofs.size_value i u dict xs

def keys (s : Slot i .domain) (d e : Closed w .bool) (m : Table i a) : View i .nat :=
  ⟨lem_app% (domain s.val .nat a) [d, e, m.term], m.out.keys, by
    change (E i (domain s.val .nat a)) (i.v d) (i.v e) (i.v m.term) = _
    erw [domain_eval ε (η i) .nat a s, m.law]
    exact keys_exact m.out⟩

def bindings (s : Slot i .graph) (d e f : Closed w .bool) (m : Table i .bool) : View i pairTy :=
  ⟨lem_app% (graph s.val .nat .bool) [d, e, f, m.term], entries m.out, by
    change (E i (graph s.val .nat .bool)) (i.v d) (i.v e) (i.v f) (i.v m.term) = _
    erw [graph_eval ε (η i) .nat .bool s, m.law]
    exact congrArg Sets.char (graph_exact m.out)⟩

def used (s : Slot i .range) (d e : Closed w .bool) (m : Table i .bool) : View i .bool :=
  letI : DecidableEq (i.val .bool) := Bool.decEq
  ⟨lem_app% (range s.val .nat .bool) [d, e, m.term], (entries m.out).image Prod.snd, by
    change (E i (range s.val .nat .bool)) (i.v d) (i.v e) (i.v m.term) = _
    erw [range_eval ε (η i) .nat .bool s, m.law]
    exact congrArg Sets.char ((congrArg (Set.image Prod.snd) (graph_exact m.out)).trans Finset.coe_image.symm)⟩

def contains (s : Slot i .member) (d : Closed w .bool) (k : Atom i .nat) (m : View i .nat) : Atom i .bool :=
  let x : Nat := k.out
  let xs : Finset Nat := m.out
  ⟨lem_app% (member s.val .nat) [d, k.term, m.term], decide (x ∈ xs), by
    change (E i (member s.val .nat)) (i.v d) (i.v k.term) (i.v m.term) = _
    erw [member_eval ε (η i) .nat s, k.law, m.law]
    exact Bool.eq_iff_iff.mpr ((Set.ext_iff.mp (Sets.elements_char (xs : Set Nat)) x).trans decide_eq_true_iff.symm)⟩

def cardinality (s : Slot i .size) (d : Closed w .bool) (xs : View i .nat) : Atom i .nat :=
  ⟨_, xs.out.card, size_value i s d xs⟩

def normalized {α : Type} {e : α → i.val a} (v : Read i e) : Read i e :=
  letI := types i.base
  ⟨Directives.Linker.beta v.term, v.out, (Directives.Linker.eval_beta i.model ε (η i) v.term).trans v.law⟩

def characteristic [DecidableEq (i.val a)] (s : Finset (i.val a)) (x : i.val a) : Bool :=
  decide (x ∈ s)

theorem characteristic_eq [DecidableEq (i.val a)] (s : Finset (i.val a)) :
    characteristic i s = Sets.char (s : Set (i.val a)) :=
  funext fun x => Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans
    (Set.ext_iff.mp (Sets.elements_char (s : Set (i.val a))) x).symm)

def finiteView [DecidableEq (i.val a)] (x : View i a) : Read i (a := set a) (characteristic i) :=
  ⟨x.term, x.out, x.law.trans (characteristic_eq i x.out).symm⟩

def displayEq? [DecidableEq (i.val a)] (op : Raw w) (x : View i a) (test : Test i a)
    (xs : List (Atom i a)) : Option (Atom i .bool) :=
  let v : View i a := ⟨_, _, display_value i test xs⟩
  have inj : Function.Injective (characteristic i (a := a)) :=
    fun s t h => char_inj ((characteristic_eq i s).symm.trans (h.trans (characteristic_eq i t)))
  compare? (a := set a) inj (finiteView i x) (normalized i (normalized i (normalized i (finiteView i v)))) op

def dict? (d : Raw w) := d.check Fin.elim0 .bool

variable (ks : List Nat) (read : Raw w → Option (Table i .bool))

def keys? (raw : Raw w) : Option (View i .nat) := do
  let .app (.app (.app _ d) e) m := raw | none
  let s ← slot? i .domain
  let d ← dict? d
  let e ← dict? e
  if let some t := read m then return keys i s d e t
  -- Map.singleton_size uses a natural value.
  let .app (.app (.app (.app _ f) x) y) (.app _ g) := m | none
  let z := zero (a := .nat) (← slot? i .mapEmpty) (← dict? g)
  let t := put (← slot? i .mapInsert) (← dict? f) (← number? i ks x) (← number? i ks y) z
  return keys i s d e t

def member? (u : Raw w) : Option (Atom i .bool) := do
  let .app (.app (.app _ d) k) m := u | none
  fit i u (contains i (← slot? i .member) (← dict? d) (← number? i ks k) (← keys? i ks read m))

def size? (u : Raw w) : Option (Atom i .bool) := do
  let .app (.app op (.app (.app _ d) m)) y := u | none
  let x := cardinality i (← slot? i .size) (← dict? d) (← keys? i ks read m)
  compare? (α := Nat) Function.injective_id x (← number? i ks y) op

def view? (orig u : Raw w) : Option (Atom i .bool) := do
  let _ := types i.base
  let .app _ y := orig | none
  let .app (.app op x) _ := u | none
  let k := box i.same i.sets
  let _ : DecidableEq (i.val pairTy) := inferInstanceAs (DecidableEq (Nat × Bool))
  let _ : DecidableEq (i.val .bool) := Bool.decEq
  let _ : DecidableEq (i.val .nat) := Nat.decEq
  match x with
  | .app (.app (.app (.app _ d) e) f) m =>
    let v := bindings i (← slot? i .graph) (← dict? d) (← dict? e) (← dict? f) (← read m)
    displayEq? i op v (.prod k.naturals .bool) (← candidates? i (pair? i ks) y)
  | .app (.app (.app _ d) e) m =>
    if (x.check Fin.elim0 (set .nat)).isSome then
      displayEq? i op (← keys? i ks read x) k.naturals (← candidates? i (number? i ks) y)
    else
      let v := used i (← slot? i .range) (← dict? d) (← dict? e) (← read m)
      displayEq? i op v .bool (← candidates? i (bit? i) y)
  | _ => none

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
