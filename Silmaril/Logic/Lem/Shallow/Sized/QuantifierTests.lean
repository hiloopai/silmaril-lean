module

import all Silmaril.Logic.Lem.Shallow.Sized.History.Link
import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.History
import Silmaril.Logic.Lem.Numeric.Source.Quantifiers.Thms
meta import Lean.Util.CollectAxioms

/-! # Quantifier order, lexical imports and a claim whose truth changes with the width -/

namespace Silmaril.Logic.Lem.Shallow.Sized.QuantifierTests
open Core
open Numeric.Source.Quantifiers
set_option maxRecDepth 20000

def files := lem_files% ["chosen.lem" => "lemma p : exists f v. (f : vector bool ''n -> bool) v\n"]
def selection (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

noncomputable section
def d (isa : Bool) := (success (History.link files (selection isa) (some Standard.fullPredicates))
  (by cases isa <;> lem_rfl)).val
attribute [local irreducible] d
def goal (isa : Bool) := ((d isa).lookup ["Chosen","p"]).get (by cases isa <;> lem_rfl)
theorem complete (isa : Bool) : (d isa).files.goals = [goal isa] := by cases isa <;> lem_rfl

private abbrev V (n : Nat) := Fin n → Bool
private abbrev A : Numeric.Ty 0 1 := .vector .bool (.var 0)
private abbrev Γ : Numeric.Context 0 1 0 := fun _ => Fin.elim0
private abbrev F : Core.Fragment := ⟨Indreln.Compile.Quantifier⟩
private def call : Numeric.Expr F [] ((Γ.push (.arr A .bool)).push A) .bool :=
  .app (a := A) (.leaf fun _ _ => .var 1) (.leaf fun _ _ => .var 0)
private def quant (all : Bool) := bind (.id F) all A call
private def pair (all : Bool) := bind (.id F) false (.arr A .bool) (quant all)

variable (T : TypeModel)
private abbrev M := @Indreln.Compile.quantifierModel (Numeric.Vector.types T)
private def paired (all : Bool) (n : Nat) (δ : Core.TyEnv 0) : Prop :=
  (pair all).eval (M T) (fun _ => n) (unrestricted _) δ (fun i => i.elim0) = true

theorem witnesses (all : Bool) (n : Nat) (δ : Core.TyEnv 0) :
    paired T all n δ ↔ ∃ f : V n → Bool, holds all f := by
  unfold paired pair
  rw [eval_bind (q := .id F) (M := M T) rfl]
  apply exists_congr
  intro f
  exact eval_bind (q := .id F) (M := M T) rfl all A call _ _ _ _

theorem yes (all : Bool) (n : Nat) (δ : Core.TyEnv 0) : paired T all n δ := by
  refine (witnesses T all n δ).mpr ⟨fun _ => true, ?_⟩
  cases all with
  | false => exact ⟨fun _ => false, rfl⟩
  | true => exact fun _ => rfl

theorem original (isa : Bool) : (goal isa).curried (d isa) =
    (∀ n δ, paired (d isa).prepared.types false n δ) := by cases isa <;> lem_rfl

theorem proved (isa : Bool) : (goal isa).Holds (d isa) ∧ (d isa).Targets := by
  have hp := (goal isa).viaCurried (d isa) (yes _ false) (original isa)
  refine ⟨hp, ?_⟩
  rw [History.Linked.targets_iff, complete, List.forall_mem_singleton]
  exact hp

-- A type-correct universal symbol can make the same existential false.
private def bogus : @Model (Numeric.Vector.types T) F
  | _, .all, _ => fun _ => true

theorem primitiveMatters (n : Nat) (δ : Core.TyEnv 0) :
    (pair false).eval (bogus T) (fun _ => n) (unrestricted _) δ (fun i => i.elim0) = false ∧
      paired T false n δ := ⟨rfl, yes T false n δ⟩

-- The existential also occurs strictly inside a matrix, across an import and a later definition.
def cuts := lem_files% ["flags.lem" => "let ready = true",
  "client.lem" => "open import Flags
lemma before : if ready then (exists f v. (f : vector bool ''n -> bool) v) else false
let ready = false
lemma after : if ready then (exists f v. (f : vector bool ''n -> bool) v) else false"]
def history := lem_standard% cuts .hol with Standard.fullPredicates including_sizes
attribute [local irreducible] history
def earlier := lem_size_goal% history ["Client","before"]
def later := lem_size_goal% history ["Client","after"]

theorem lexical : history.files.goals = [earlier, later] ∧ earlier.Targets history ∧ ¬later.Targets history := by
  have hp := earlier.viaCurried history (yes history.prepared.types false) (by lem_rfl)
  refine ⟨by lem_rfl, (earlier.targets_iff _).mpr hp, ?_⟩
  have eq : later.curried history = (∀ (_ : Nat) (_ : TyEnv 0), false = true) := by lem_rfl
  exact fun h => Bool.noConfusion (eq.mp ((later.curried_eq _).mpr ((later.targets_iff _).mp h)) 0 Fin.elim0)

def more := lem_files% ["nested.lem" => "lemma p : exists f. forall v. (f : vector bool ''n -> bool) v
lemma r : forall f. exists v. (f : vector bool ''n -> bool) v"]
def base := lem_standard% (lem_files% []) .hol with Standard.fullPredicates
attribute [local irreducible] base
def file := lem_sizes% base more
def nested := lem_size_goal% file ["Nested","p"]
def reverse := lem_size_goal% file ["Nested","r"]

theorem retained : nested.body.locals = [] ∧ nested.body.matrix.val = nested.source.val :=
  nested.body.closes.retained (by lem_rfl)

theorem innerAll : nested.Targets base :=
  (nested.targets_iff base).mpr (nested.viaCurried base (yes base.prepared.types true) (by lem_rfl))

private def single (n : Nat) (δ : Core.TyEnv 0) (f : V n → Bool) : Prop :=
  letI := Numeric.Vector.types T
  let ρ : Core.Env δ (Γ (fun _ => n)) := fun i => i.elim0
  (quant false).eval (M T) (fun _ => n) (unrestricted _) δ
    (ρ.push (a := .arr (Numeric.Vector.vec .bool n) .bool) f) = true

theorem outerAll : ¬reverse.Targets base := by
  intro h
  have eq : reverse.curried base = (∀ n δ f, single base.prepared.types n δ f) := by lem_rfl
  have bad := eq.mp ((reverse.curried_eq base).mpr ((reverse.targets_iff base).mp h)) 0 Fin.elim0 (fun _ => false)
  obtain ⟨_, absurd⟩ := (eval_bind (q := .id F) (M := M base.prepared.types) rfl false A call _ _ _ _).mp bad
  exact Bool.noConfusion absurd

theorem noPolicy : (History.link files .hol).toOption.isSome = false := by lem_rfl

private def shadow := lem_files% ["bad.lem" =>
  "lemma p : exists f. exists f v. (f : vector bool ''n -> bool) v"]
private def duplicate := lem_files% ["bad.lem" =>
  "lemma p : exists f v v. (f : vector bool ''n -> bool) v"]
private def mismatch := lem_files% ["bad.lem" =>
  "lemma p : exists f v. (f : vector bool ''n -> bool) (v : vector bool 1)"]
theorem noCapture : (checkFile base shadow).toOption.isSome = false := by lem_rfl
theorem noDup : (checkFile base duplicate).toOption.isSome = false := by lem_rfl
theorem noNarrowing : (checkFile base mismatch).toOption.isSome = false := by lem_rfl

def two := lem_files% ["distinct.lem" => "lemma distinct : exists f v w.
  if (f : vector bool ''n -> bool) v then if (f : vector bool ''n -> bool) w then false else true else false"]
def twoFile := lem_sizes% base two
def sep := lem_size_goal% twoFile ["Distinct","distinct"]
attribute [local irreducible] sep

private abbrev locals := ((Γ.push (.arr A .bool)).push A).push A
private def distinguish : Numeric.Expr F [] locals .bool :=
  let f : Numeric.Expr F [] locals (.arr A .bool) := .leaf fun _ _ => .var 2
  let left := Numeric.Expr.app f (.leaf fun _ _ => .var 1)
  let right := Numeric.Expr.app f (.leaf fun _ _ => .var 0)
  .app (.app (.app (.cond .bool) left) (negate right)) (.leaf fun _ _ => .bool false)

private def triple :=
  bind (.id F) false (.arr A .bool) (bind (.id F) false A (bind (.id F) false A distinguish))

private theorem hd : base.development.world.types = Numeric.Vector.types base.prepared.types := (operations base).types
private abbrev ν (n : Nat) : Numeric.Assignment sep.body.params.sizes.length := fun _ => n

theorem different (n : Nat) (δ : TyEnv 0) (ρ : @Env _ _ (Numeric.Vector.types T) δ (Γ (fun _ => n))) :
    triple.eval (M T) (fun _ => n) (unrestricted _) δ ρ = true ↔ n ≠ 0 := by
  have equ : triple.eval (M T) (fun _ => n) (unrestricted _) δ ρ = true ↔
      ∃ (f : V n → Bool) (v w : V n), (if f v then if f w then false else true else false) = true := by
    unfold triple
    rw [eval_bind (q := .id F) (M := M T) rfl]
    apply exists_congr
    intro f
    refine (eval_bind (q := .id F) (M := M T) rfl false A _ _ _ _ _).trans ?_
    apply exists_congr
    intro v
    exact eval_bind (q := .id F) (M := M T) rfl false A distinguish _ _ _ _
  rw [equ]
  constructor
  · rintro ⟨f, v, w, val⟩ rfl
    have same : w = v := funext fun i => i.elim0
    subst w
    cases h : f v <;> simp [h] at val
  · intro h
    exact ⟨fun v => v ⟨0, Nat.pos_of_ne_zero h⟩, fun _ => true, fun _ => false, rfl⟩

theorem width (n : Nat) :
    sep.matrixHolds hd (ν n) base.development.world.runtime ↔ n ≠ 0 := by
  let w := base.development.world
  let _ := Numeric.Vector.types base.prepared.types
  refine (sep.matrixHolds_iff hd _ _ (Numeric.Source.Meaning.Varying.runtime_payloads (w := w.frame) _ _ _)).trans ?_
  change (∀ δ ρ, sep.body.checked.term.eval (w.runtimeAt hd) (ν n) (unrestricted _) δ ρ = true) ↔ _
  rw [← nativeModel_eq]
  lem_show ((∀ δ ρ, triple.eval (M base.prepared.types) (fun _ => n) (unrestricted _) δ ρ = true) ↔ n ≠ 0)
  exact ⟨fun h => (different _ n Fin.elim0 (fun i => i.elim0)).mp (h _ _), fun h δ ρ => (different _ n δ ρ).mpr h⟩

private abbrev ground (n : Nat) := sep.atSize base (ν n)
private abbrev model := Development.runtime base.development.world

/-- Each target rejects this same source claim at zero and accepts it at each positive length. -/
theorem rooms (n : Nat) (s : HOL4.FromLem.Family.Supply) :
    (ToHOL.family.holds model (ToHOL.sentence (ground n)) ↔ n ≠ 0) ∧
    (HOL4.FromLem.Family.family.holds model (HOL4.FromLem.Family.sentence s (ground n)) ↔ n ≠ 0) ∧
    ((ToIsabelle.translate (ground n)).holds (ToIsabelle.expand model) ↔ n ≠ 0) := by
  have h := (sep.matrixHolds_at (ν n) (operations base)).trans (width n)
  simp only [ToHOL.sat_iff, HOL4.FromLem.Family.sat_iff, ToIsabelle.satisfaction, ToIsabelle.restrict_expand]
  exact ⟨h, h, h⟩

end

run_cmd do
  for n in [``Closes.retained, ``eval_bind, ``Numeric.Source.Meaning.Varying.payloads_bind,
      ``Numeric.Source.Meaning.Varying.read_plain, ``Claim.matrixHolds_at, ``History.Goal.family_target_iff,
      ``witnesses, ``original, ``proved, ``innerAll, ``outerAll, ``noPolicy, ``noCapture, ``noDup, ``noNarrowing,
      ``width, ``rooms, ``lexical, ``primitiveMatters] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Shallow.Sized.QuantifierTests
