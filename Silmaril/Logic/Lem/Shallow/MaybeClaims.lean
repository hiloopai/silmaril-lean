module

public import Silmaril.Logic.Lem.Shallow.MaybeClaims.Source
public import Silmaril.Logic.Lem.Shallow.Manual
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The four polymorphic Maybe lemmas under both logical selections

Selected declarations of Bool, Basic_classes, Function and Maybe at
rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.MaybeClaims
open Core Library.Structural

noncomputable section
/-- Check the Boolean equations on the prefix alone. The statement
certificate below checks their use in each larger development. -/
def bools := lem_standard% booleans .hol with Standard.fullPredicates

def conj : Bool → Bool → Bool :=
  lem_at% (lem_export% bools.development ["Bool", "&&"] ⟨0, .arr .bool (.arr .bool .bool)⟩) []
def neg : Bool → Bool := lem_at% (lem_export% bools.development ["Bool", "not"] ⟨0, .arr .bool .bool⟩) []
def equiv : Bool → Bool → Bool :=
  lem_at% (lem_export% bools.development ["Bool", "<->"] ⟨0, .arr .bool (.arr .bool .bool)⟩) []

section
variable {D : TypeModel} {old : List TypeCtor}
  {G : Datatype.Group (Maybe.header old)} (e : G = Maybe.group old)
  (h : G.Realizes D) (A : HOL.Pointed)

abbrev opt (D : TypeModel) (A : HOL.Pointed) :=
  @Ty.denote _ D (fun _ => A) ((Maybe.header []).self Source.sizes 0)

abbrev Input (D : TypeModel) (A : HOL.Pointed) := (opt D A).carrier

def ctor (i : Fin 2) :=
  h.evalOp (G := G) (ν := Source.sizes) (i := 0) (c := Source.tag e 0 i) (fun _ => A) .ctor

def nothing : Input D A := cast (by subst G; rfl) (ctor e h A 0)
def just : A.carrier → Input D A := cast (by subst G; rfl) (ctor e h A 1)
def hit (i : Fin 2) (x : Input D A) : Bool :=
  if Source.test h e Source.sizes (fun _ => A) 0 i x then true else false

def payload (x : Input D A) : A.carrier :=
  Source.project h e Source.sizes (fun _ => A) 0 (1 : Fin 2) x (0 : Fin 1)

/-- Ordered match, including the compiler's first-row fallback. -/
def cases {B : Type} (d : B) (f : A.carrier → B) (x : Input D A) : B :=
  if hit e h A 1 x then f (payload e h A x)
  else if hit e h A 0 x then d else f (payload e h A x)

theorem cases_just {B : Type} (d : B) (f : A.carrier → B) (v : A.carrier) :
    cases e h A d f (just e h A v) = f v := by
  subst G
  unfold cases payload hit just ctor
  erw [Source.test_eq, h.test_make, Source.project_eq, h.select_make]; rfl

theorem cases_nothing {B : Type} (d : B) (f : A.carrier → B) :
    cases e h A d f (nothing e h A) = d := by
  subst G
  unfold cases hit nothing ctor
  erw [Source.test_eq, Source.test_eq, h.test_make, h.test_make]; rfl

def rows (present : Bool) (x : Input D A) : Bool :=
  cases e h A (!present) (fun _ => present) x

theorem opposite (x : Input D A) : rows e h A false x = !(rows e h A true x) := by
  unfold rows cases
  split <;> simp_all

open Classical in
def allT {α : Type} (f : α → Bool) := decide (∀ x, f x = true)

def tagNative : Prop :=
  let tag := rows e h
  ∀ (δ : TyEnv 3) (_ : @Env 3 0 D δ Fin.elim0),
    conj (allT fun x => equiv (tag (δ 0) false x) (neg (tag (δ 0) true x)))
      (conj (allT fun v => tag (δ 1) true (just e h (δ 1) v))
        (tag (δ 2) false (nothing e h (δ 2)))) = true

private theorem neg_eq : neg = Bool.not := by funext b; cases b <;> lem_rfl
private theorem equiv_self (b : Bool) : equiv b b = true := by cases b <;> lem_rfl
private theorem conj_true : conj true true = true := by lem_rfl

theorem tag_holds : tagNative e h := by
  intro δ _
  simp only [allT, neg_eq, opposite, equiv_self, implies_true, decide_true]
  simp only [rows, cases_nothing, cases_just, implies_true, decide_true, Bool.not_not, conj_true]

/-- The residual Eq inputs bind two comparators and the Boolean tail. -/
def dict {n : Nat} (i : Fin n) :=
  let a := Ty.param i
  let rel := a.arr (a.arr .bool)
  rel.prod (rel.prod .bool)

def dictionaries {n : Nat} (i j : Fin n) : Ctx n 2 :=
  ((show Ctx n 0 from Fin.elim0).push (dict j)).push (dict i)

def fromNative : Prop :=
  let fromOpt := fun A d => cases e h A d id
  ∀ (δ : TyEnv 2) (_ : @Env 2 2 D δ (dictionaries 0 1)),
    conj (allT fun d => allT fun v => Manual.cmp (δ 0) (fromOpt (δ 0) d (just e h (δ 0) v)) v)
      (allT fun d => Manual.cmp (δ 1) (fromOpt (δ 1) d (nothing e h (δ 1))) d) = true

private theorem cmp_self (T : HOL.Pointed) (v : T.carrier) : Manual.cmp T v v = true :=
  (Manual.cmp_iff _ _ _).mpr rfl

theorem from_holds : fromNative e h := by
  intro δ _
  simp only [allT, cases_just, cases_nothing, id_eq, cmp_self, implies_true, decide_true, conj_true]

/-- Map injects the function result. Bind accepts any nominal result.
The two conjuncts have independent argument and result types. -/
def laws (B : HOL.Pointed → HOL.Pointed)
    (lift : ∀ T, (B T).carrier → Input D T) : Prop :=
  let run := fun (A T : HOL.Pointed) (f : A.carrier → (B T).carrier) =>
    cases e h A (nothing e h T) (fun v => lift T (f v))
  ∀ (δ : TyEnv 4) (_ : @Env 4 2 D δ (dictionaries 1 3)),
    conj (allT fun f => Manual.cmp (opt D (δ 1))
      (run (δ 0) (δ 1) f (nothing e h (δ 0))) (nothing e h (δ 1)))
      (allT fun f => allT fun v => Manual.cmp (opt D (δ 3))
        (run (δ 2) (δ 3) f (just e h (δ 2) v)) (lift (δ 3) (f v))) = true

theorem laws_hold B lift : laws e h B lift := by
  intro δ _
  simp only [allT, cases_just, cases_nothing, cmp_self, implies_true, decide_true, conj_true]

def mapNative := laws e h id (just e h)
def bindNative := laws e h (opt D) (fun _ => id)

end

variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)

theorem successAt :
    let p := (prepared t ht).val
    (Elaboration.linkFilesWith p.rules p.types p.hooks files.val).toOption.isSome := by
  rcases ht with rfl | rfl <;> lem_rfl

def linked := files.start (prepared t ht).val (successAt t ht)

theorem replay : Standard.linkSources t _ (some Standard.fullPredicates) = .ok (linked t ht) :=
  files.start_standard_ok (prepared t ht).property (successAt t ht)

attribute [local irreducible] linked checked prepared

/-- Lookup and denotation, with all type assignments and dictionary inputs.
This conversion is independent of the proofs of the four propositions. -/
theorem statements :
    let b := (linked t ht).development
    let c := checked t ht
    let h := c.original c.law
    proposition? b ["Maybe", "isJustNothing"] = some (tagNative c.eq h) ∧
    proposition? b ["Maybe", "fromMaybe"] = some (fromNative c.eq h) ∧
    proposition? b ["Maybe", "maybe_map"] = some (mapNative c.eq h) ∧
    proposition? b ["Maybe", "maybe_bind"] = some (bindNative c.eq h) := by
  rcases ht with rfl | rfl <;> exact ⟨by lem_rfl, by lem_rfl, by lem_rfl, by lem_rfl⟩

def tagGoal := NamedObligation.ofEquation (statements t ht).1
def fromGoal := NamedObligation.ofEquation (statements t ht).2.1
def mapGoal := NamedObligation.ofEquation (statements t ht).2.2.1
def bindGoal := NamedObligation.ofEquation (statements t ht).2.2.2

theorem isJustNothing : (tagGoal t ht).Holds :=
  ((tagGoal t ht).holds_eq (statements t ht).1).mpr (tag_holds _ _)

theorem fromMaybe : (fromGoal t ht).Holds :=
  ((fromGoal t ht).holds_eq (statements t ht).2.1).mpr (from_holds _ _)

theorem maybe_map : (mapGoal t ht).Holds :=
  ((mapGoal t ht).holds_eq (statements t ht).2.2.1).mpr (laws_hold _ _ _ _)

theorem maybe_bind : (bindGoal t ht).Holds :=
  ((bindGoal t ht).holds_eq (statements t ht).2.2.2).mpr (laws_hold _ _ _ _)

-- A missing key and a present but refutable proposition are distinct.
example : proposition? bools.development ["Maybe", "maybe_map"] = none := by lem_rfl
example : proposition? Manual.linked.development ["Manual", "constant"] ≠ some True :=
  fun h => Manual.constant_false ((Manual.bad.holds_eq h).mpr True.intro)

end
end Silmaril.Logic.Lem.Shallow.MaybeClaims
