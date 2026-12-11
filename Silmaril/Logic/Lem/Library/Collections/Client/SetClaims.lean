module

public import Silmaril.Logic.Lem.Shallow.Focused
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Development.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.SetClaims

/-! # Set inclusion and universal membership in the Standard mathematical model

Selected definitions, signatures, printers and original claims from rems-project/lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd with reduced imports (NOTICES/Lem/LICENSE).
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.SetClaims
open Core Elaboration
open scoped Shallow

def booleans := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end
val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end
val (<->) [`equiv`] : bool -> bool -> bool
let (<->) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | (false, false) -> true
  | _ -> false
end"]

def files := booleans.append (lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
val defaultCompare   : forall 'a. 'a -> 'a -> ordering
declare hol      target_rep function defaultCompare =\x20
declare isabelle target_rep function defaultCompare =\x20
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
default_instance forall 'a. ( SetType 'a )\x20
  let setElemCompare = defaultCompare
end",
  "num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
val natFromNumeral : numeral -> nat
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end",
  "set.lem" => "open import Bool Basic_classes
val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool\x20
declare isabelle target_rep function member = infix `\\<in>`
declare hol      target_rep function member = infix `IN`
val isSubsetOf : forall 'a. SetType 'a => set 'a -> set 'a -> bool
val isProperSubsetOf : forall 'a. SetType 'a => set 'a -> set 'a -> bool
declare hol      target_rep function isSubsetOf = infix `SUBSET`
declare isabelle target_rep function isSubsetOf = infix `\\<subseteq>`
declare hol      target_rep function isProperSubsetOf = infix `PSUBSET`
declare isabelle target_rep function isProperSubsetOf = infix `\\<subset>`
lemma isSubsetOf_refl: (forall s. isSubsetOf s s)
lemma isProperSubsetOf_irrefl: (forall s. not (isProperSubsetOf s s))
lemma isProperSubsetOf_def: (forall s1 s2. isProperSubsetOf s1 s2 <-> ((isSubsetOf s1 s2) && not (isSubsetOf s2 s1)))",
  "set_extra.lem" => "open import Basic_classes Num Set
val universal : forall 'a. SetType 'a => set 'a
declare compile_message universal = \"universal sets are usually infinite and only available in HOL and Isabelle\"
declare hol      target_rep function universal = `UNIV`
declare isabelle target_rep function universal = `UNIV`
assert {hol} in_univ_0 : true IN universal
assert {hol} in_univ_1 : (1:nat) IN universal
lemma {hol} in_univ_thm : forall x. x IN universal"])

noncomputable section

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def prepared :=
  Shallow.success (Standard.prepare t files.val (profile := Standard.mathematical t))
    (by rcases on with rfl | rfl <;> lem_rfl)

theorem ready :
    let p := (prepared t on).val
    (linkFilesWith p.rules p.types p.hooks files.val).toOption.isSome := by
  rcases on with rfl | rfl <;> lem_rfl

def linked := files.start (prepared t on).val (ready t on)

theorem linked_ok : Standard.linkSources t _ (profile := Standard.mathematical t) = .ok (linked t on) :=
  files.start_standard_ok (prepared t on).property (ready t on)

attribute [local irreducible] linked prepared

/-- The Boolean prefix supplies the connectives. The view checks their use in both links. -/
def bools := lem_standard% booleans .hol with Standard.fullPredicates

def neg : Bool → Bool :=
  lem_at% (lem_export% bools.development ["Bool", "not"] ⟨0, .arr .bool .bool⟩) []

theorem neg_false : neg false = true := by lem_rfl

/-- The method-free SetType input and an arbitrary set. -/
def ctx : Ctx 1 2 := (show Ctx 1 1 from fun _ => set (.param 0)).push .bool

open Classical in
def inclusion {D : TypeModel} (h : Carriers D) : Prop :=
  ∀ (δ : TyEnv 1) (ρ : Env δ ctx),
    let s := h.elts δ (.param 0) (ρ 1)
    decide (s ⊆ s) = true

open Classical in
def proper {D : TypeModel} (h : Carriers D) : Prop :=
  ∀ (δ : TyEnv 1) (ρ : Env δ ctx),
    let s := h.elts δ (.param 0) (ρ 1)
    neg (decide (s ⊂ s)) = true

def conj : Bool → Bool → Bool :=
  lem_at% (lem_export% bools.development ["Bool", "&&"] ⟨0, .arr .bool (.arr .bool .bool)⟩) []

def equiv : Bool → Bool → Bool :=
  lem_at% (lem_export% bools.development ["Bool", "<->"] ⟨0, .arr .bool (.arr .bool .bool)⟩) []

private theorem logic (a b c : Bool) :
    equiv a (conj b (neg c)) = true ↔ (a = true ↔ b = true ∧ ¬ c = true) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- The hidden SetType and two sets of the same element type. -/
def TwoSets := {Γ : Ctx 1 3 // Γ 0 = .bool ∧ Γ 1 = set (.param 0) ∧ Γ 2 = set (.param 0)}

/-- Read the actual context. Inferred contexts need only agree at their finite indices. -/
def ctx2? : Option TwoSets := do
  let some q := (linked t on).development.obligation? ["Set", "isProperSubsetOf_def"] | none
  let ⟨1, 3, Γ, _⟩ := q.body.sentence | none
  if h : Γ 0 = .bool ∧ Γ 1 = set (.param 0) ∧ Γ 2 = set (.param 0) then
    some ⟨Γ, h⟩
  else none

def ctx2 : TwoSets := (ctx2? t on).get (by rcases on with rfl | rfl <;> lem_rfl)

open Classical in
def strict {D : TypeModel} (h : Carriers D) (γ : TwoSets) : Prop :=
  ∀ (δ : TyEnv 1) (ρ : Env δ γ.val),
    let s := h.elts δ (.param 0) (γ.property.2.1 ▸ ρ 1)
    let u := h.elts δ (.param 0) (γ.property.2.2 ▸ ρ 2)
    equiv (decide (s ⊂ u)) (conj (decide (s ⊆ u)) (neg (decide (u ⊆ s)))) = true

private theorem strict_valid {D : TypeModel} (h : Carriers D) (γ : TwoSets) : strict h γ := by
  intro δ ρ
  simp only [logic, decide_eq_true_eq]
  exact lt_iff_le_not_ge

/-- Include every selected obligation, with its actual context and declaration frame. -/
def views := Shallow.views (linked t on).development (fun _ => true)

/-- Expected sites in the reduced files. The last three are HOL4-only. -/
def sites (refl irrefl less closed univ : Prop) : List Shallow.ClaimView :=
  [⟨["Set", "isSubsetOf_refl"], 11, 1, 2, refl⟩,
   ⟨["Set", "isProperSubsetOf_irrefl"], 12, 1, 2, irrefl⟩,
   ⟨["Set", "isProperSubsetOf_def"], 13, 1, 3, less⟩] ++
  if t == .hol then
    [⟨["Set_extra", "in_univ_0"], 6, 0, 0, closed⟩,
     ⟨["Set_extra", "in_univ_1"], 7, 0, 0, closed⟩,
     ⟨["Set_extra", "in_univ_thm"], 8, 1, 2, univ⟩]
  else []

/-- Membership in the universal set reduces to true for *any* element.
The concrete clauses and the open clause have distinct contexts. -/
def concrete (D : TypeModel) : Prop :=
  ∀ (δ : TyEnv 0) (_ : @Env 0 0 D δ Fin.elim0), true = true

def universal (D : TypeModel) : Prop :=
  let Γ := (show Ctx 1 1 from fun _ => .param 0).push .bool
  ∀ (δ : TyEnv 1) (_ : @Env 1 2 D δ Γ), true = true

/-- The checked source statements before discharging them. -/
theorem view :
    let p := (linked t on).prepared
    views t on = sites t (inclusion p.carriers) (proper p.carriers)
      (strict p.carriers (ctx2 t on)) (concrete p.types) (universal p.types) := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem inclusion_valid {D : TypeModel} (h : Carriers D) : inclusion h :=
  fun _ _ => by simp

private theorem proper_valid {D : TypeModel} (h : Carriers D) : proper h :=
  fun _ _ => by simp [neg_false]

def keys := (sites t True True True True True).map Shallow.ClaimView.key

/-- The table contains exactly the selected statements. Each holds in its original frame. -/
theorem proved : views t on = sites t True True True True True := by
  rw [view]
  simp [inclusion_valid, proper_valid, strict_valid, concrete, universal]

/-- Lookup transfers the statement to the final frame. Inactive keys are absent. -/
theorem lookup_eq (k : Key) :
    Shallow.proposition? (linked t on).development k = if k ∈ keys t then some True else none := by
  rw [Shallow.views_lookup (fun _ => true) (fun _ _ => rfl), ← views, proved]
  apply Proofs.uniform; unfold sites; split <;> simp

theorem lookup {k} (h : k ∈ keys t) : Shallow.proposition? (linked t on).development k = some True :=
  (lookup_eq t on k).trans (ite_eq_left h)

def goal (k : Key) (h : k ∈ keys t) := Shallow.NamedObligation.ofEquation (lookup t on h)

theorem holds {k} (h : k ∈ keys t) : (goal t on k h).Holds :=
  ((goal t on k h).holds_eq (lookup t on h)).mpr trivial

example : (goal .hol (.inl rfl) ["Set_extra", "in_univ_thm"] (by decide)).Holds :=
  holds .hol (.inl rfl) _

example : Shallow.proposition? (linked .isabelle (.inr rfl)).development
    ["Set_extra", "in_univ_thm"] = none := by
  rw [lookup_eq]; rfl

open Development

/-- Transfer every selected sentence to the internal HOL4 family. -/
theorem hol4_holds (V : HOL4.FromLem.Family.Supply) {k} (h : k ∈ keys .hol) :
    ((hol4 V).I.obj (adapted (linked .hol (.inl rfl)).development)).Entails ∅
      (HOL4.FromLem.Family.sentence V (goal .hol (.inl rfl) k h).claim.sentence) :=
  (obligation_target_iff _ ((toHOL4 V).ρ.app _) (hol4_expansive V _)).mp (holds .hol (.inl rfl) h)

/-- Only the three inclusion claims belong to the Isabelle development. -/
theorem isabelle_holds {k} (h : k ∈ keys .isabelle) :
    (isabelle.I.obj (adapted (linked .isabelle (.inr rfl)).development)).Entails ∅
      (ToIsabelle.translate (goal .isabelle (.inr rfl) k h).claim.sentence) :=
  (obligation_target_iff _ (toIsabelle.ρ.app _) (isabelle_expansive _)).mp (holds .isabelle (.inr rfl) h)

end
end Silmaril.Logic.Lem.Library.Collections.Client.SetClaims
