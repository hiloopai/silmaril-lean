module

public import Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend
public import Silmaril.Logic.Lem.Shallow.Targets
import Silmaril.Logic.Lem.Elaboration.Resolve.Instances.Thms
import Silmaril.Proofs.Logic.Lem.Sugar.Standard.Logical
import Silmaril.Proofs.Logic.Lem.Sugar.Standard.Naturals
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Sugar.Source.Names
import all Init.Data.List.Sort.Basic

/-! # Source equivalences for nested unrestricted and restricted quantifiers -/

public section
namespace Silmaril.Logic.Lem.Sugar.Standard.Logical
open scoped Silmaril.Logic.Lem.Shallow
open Core Elaboration

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : TypeModel) → Lem.Standard.Predicates D)

theorem linked_ok : Lem.Standard.linkSources t _ (some q) = .ok (linked t ok q) :=
  query.standardWith_ok (checked t ok q)

theorem continued_ok : Lem.Standard.linkAfter (linked t ok q) _ = .ok (continued t ok q) :=
  client.resume_ok _ (by rcases ok with rfl | rfl <;> lem_rfl)

include ok in
theorem requiresFull :
    (match Lem.Standard.linkFiles t query.val with
      | .ok _ => none | .error d => some d.message) =
      some "full quantification is unavailable at this type" := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem covers_spec (A B : HOL.Pointed) (r : A.carrier → B.carrier → Bool) :
    covers t ok q A B r = true ↔ ∀ x, ∃ y, r x y = true :=
  Proofs.covers_spec t ok q A B r

theorem inside_spec (p f : Nat → Bool) :
    inside t ok q p f = true ↔ ∀ n, p n = true → f n = true :=
  Proofs.inside_spec t ok q p f

theorem yes_eq :
    (yes t ok q).claim.run = covers t ok q ⟨Nat, 0⟩ ⟨Bool, false⟩ (fun _ y => y) := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem no_eq :
    (no t ok q).claim.run = covers t ok q ⟨Nat, 0⟩ ⟨Bool, false⟩ (fun _ _ => false) := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem proved : (yes t ok q).Holds := by
  rw [Shallow.NamedClaim.Holds, yes_eq, covers_spec]
  exact fun _ => ⟨true, rfl⟩

theorem refuted : ¬(no t ok q).Holds := by
  rw [Shallow.NamedClaim.Holds, no_eq, covers_spec]
  exact fun h => (h (0 : Nat)).elim fun _ e => Bool.noConfusion e

open Development

/-- Validity of the translated assertion in each target room, relative
to the single runtime of this development. -/
abbrev TargetResults {r D fs k} {d : DevelopmentWith r D fs}
    (n : Shallow.NamedClaim d k) (V : HOL4.FromLem.Family.Supply) (result : Bool) :=
  (((hol4 V).I.obj (adapted d)).Entails ∅
    (HOL4.FromLem.Family.sentence V (assertion n.claim)) ↔ result = true) ∧
  ((isabelle.I.obj (adapted d)).Entails ∅
    (ToIsabelle.translate (assertion n.claim)) ↔ result = true)

private theorem transfer {r D fs k} {d : DevelopmentWith r D fs}
    (n : Shallow.NamedClaim d k) (V : HOL4.FromLem.Family.Supply) {result : Bool}
    (h : n.Holds ↔ result = true) : TargetResults n V result :=
  ⟨(native_target_iff n ((toHOL4 V).ρ.app _) (hol4_expansive V _)).symm.trans h,
    (native_target_iff n (toIsabelle.ρ.app _) (isabelle_expansive _)).symm.trans h⟩

theorem targets (V : HOL4.FromLem.Family.Supply) :
    TargetResults (yes t ok q) V true ∧ TargetResults (no t ok q) V false :=
  ⟨transfer _ V (iff_of_true (proved t ok q) rfl),
    transfer _ V (iff_of_false (refuted t ok q) (by decide))⟩

namespace Rows

theorem linked_ok : Lem.Standard.linkSources t _ (some q) = .ok (linked t ok q) :=
  query.standardWith_ok (checked t ok q)

/-- Inactive rows impose no restriction. Each matching row requires
the predicate at both endpoints. -/
theorem bound_spec (p : Nat → Bool) (xs : List Row) :
    bound t ok q p xs = true ↔ ∀ a b, (true,a,b) ∈ xs → p a = true ∧ p b = true :=
  Proofs.Rows.bound_spec t ok q p xs

/-- Exact membership for any queried predicate, even one with infinite
support. Equality of the first components is extensional. -/
theorem graph_spec (p : Nat → Bool) (xs : List Row) (m : Nat → Bool) (n : Nat) :
    graph t ok q p xs m n = true ↔
      ∃ a b, (true,a,b) ∈ xs ∧ m = two a b ∧ (n = a ∨ n = b) ∧ p n = true :=
  Proofs.Rows.graph_spec t ok q p xs m n

end Rows

namespace Backend

/-- The inner value 5 in the last set violates the original strict bound. -/
theorem universal_false : (universal t ok q).apply Fin.elim0 = false :=
  Logical.Proofs.Backend.universal_false t ok q

/-- The four pairs of the original comprehension. No finite-support
assumption is needed on the queried inner set. -/
theorem contains_iff (m : Nat → Bool) (n : Nat) :
    contains t ok q m n = true ↔
      (m = Rows.two 1 2 ∧ (n = 1 ∨ n = 2)) ∨
      (m = Rows.two 3 4 ∧ (n = 3 ∨ n = 4)) :=
  Logical.Proofs.Backend.contains_iff t ok q m n

end Backend

/-- The later annotation determines the first numeral and all three
tail numerals. The installed operator preserves their order. -/
theorem Chain.test8_eq : (Chain.test8 t ok).apply Fin.elim0 = ([1,2,3,4,5] : List Nat) :=
  Chain.Proofs.test8_eq t ok

/-- Equality to the constructed record in the implicit guard forces
the selected field to be 2. Its constructor witnesses membership. -/
theorem Projection.contains_iff (n : Nat) : Projection.contains t ok q n = true ↔ n = 2 :=
  Logical.Proofs.Projection.contains_iff t ok q n

/-- The original existential has a witness at every pointed
instantiation of the type assigned to the unused second binder. -/
theorem Unused.holds_true (A : HOL.Pointed) : Unused.holds t ok q A = true :=
  Logical.Proofs.unused_true t ok q A

theorem Unused.independent (A B : HOL.Pointed) : Unused.holds t ok q A = Unused.holds t ok q B :=
  (Unused.holds_true t ok q A).trans (Unused.holds_true t ok q B).symm

theorem Unused.saved : ((Unused.linked t ok q).development.world.bodyAt (Unused.test58 t ok q).key).isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

/-- Forgetting lambda domains and global instances loses essential typing information. -/
theorem Unused.erased_rejected (m : Nat) :
    Inference.check (n := m) Fin.elim0
      (Inference.forget ((Unused.test58 t ok q).saved (Unused.saved t ok q)).erase) .bool = none := by
  apply QuantifiedProjection.erased_rejected
  rcases ok with rfl | rfl <;> lem_rfl

/-- Both induced models read the saved body with its type argument. -/
theorem Unused.targets_true (V : HOL4.FromLem.Family.Vocabulary 1) (A : HOL.Pointed) :
    (Unused.test58 t ok q).readHOL4 (Unused.saved t ok q) V "test58" (fun _ => A) = true ∧
    (Unused.test58 t ok q).readIsabelle (Unused.saved t ok q) (fun _ => A) = true :=
  ⟨((Unused.test58 t ok q).readHOL4_eq ..).trans (Unused.holds_true t ok q A),
   ((Unused.test58 t ok q).readIsabelle_eq ..).trans (Unused.holds_true t ok q A)⟩

theorem Unused.use_eq (δ : TyEnv 1) :
    (Unused.useRef t ok q).apply δ = (Unused.test58 t ok q).apply δ := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem Unused.alias_saved : ((Unused.aliased t ok q).development.world.bodyAt (Unused.another t ok q).key).isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

section
attribute [local irreducible] Unused.aliased

/-- The exported alias passes its parameter to the preceding symbol intact. -/
theorem Unused.alias_identity :
    ((Unused.another t ok q).saved (Unused.alias_saved t ok q)).erase =
      .global ⟨⟨1, .bool⟩, (Unused.useRef t ok q).symbol, Ty.param⟩ := by
  rcases ok with rfl | rfl <;> lem_rfl

end

theorem Unused.alias_eq (δ : TyEnv 1) :
    (Unused.another t ok q).apply δ = (Unused.test58 t ok q).apply δ := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem Unused.alias_true (A : HOL.Pointed) : (Unused.another t ok q).apply (fun _ => A) = true :=
  (Unused.alias_eq t ok q _).trans (Unused.holds_true t ok q A)

theorem Unused.alias_targets (V : HOL4.FromLem.Family.Vocabulary 1) (A : HOL.Pointed) :
    (Unused.another t ok q).readHOL4 (Unused.alias_saved t ok q) V "another" (fun _ => A) = true ∧
    (Unused.another t ok q).readIsabelle (Unused.alias_saved t ok q) (fun _ => A) = true :=
  ⟨((Unused.another t ok q).readHOL4_eq ..).trans (Unused.alias_true t ok q A),
   ((Unused.another t ok q).readIsabelle_eq ..).trans (Unused.alias_true t ok q A)⟩

namespace Basic

theorem full (A : HOL.Pointed) (x : A.carrier) :
    members t ok q (test48 t ok q) A x = true :=
  Logical.Proofs.Basic.full t ok q A x

theorem explicit_eq (A : HOL.Pointed) :
    members t ok q (test49 t ok q) A = members t ok q (test48 t ok q) A :=
  Logical.Proofs.Basic.explicit_eq t ok q A

theorem plane_full (A B : HOL.Pointed) (x : A.carrier) (y : B.carrier) :
    plane t ok q A B (x,y) = true :=
  Logical.Proofs.Basic.plane_full t ok q A B x y

/-- The logical image includes every such pair, even when the first
range has infinite support. Repetitions in the list do not affect membership. -/
theorem product_iff (A B : HOL.Pointed) (s : A.carrier → Bool) (xs : List B.carrier)
    (x : A.carrier) (y : B.carrier) :
    product t ok q A B s xs (x,y) = true ↔ s x = true ∧ y ∈ xs :=
  Logical.Proofs.Basic.product_iff t ok q A B s xs x y

theorem empty (A : HOL.Pointed) (x : A.carrier) :
    members t ok q (test53 t ok q) A x = false :=
  Logical.Proofs.Basic.empty t ok q A x

/-- List projection preserves the order and multiplicity of the second components. -/
theorem seconds_eq (X A B : HOL.Pointed) (x : X.carrier) (xs : List (A.carrier × B.carrier)) :
    seconds t ok q X A B x xs = xs.map Prod.snd :=
  Logical.Proofs.Basic.seconds_eq t ok q X A B x xs

end Basic

namespace Pats3

variable (A B : HOL.Pointed)

/-- The two list restrictions vary independently, even though both
read the same list. Test 54 uses both components of the second row. -/
theorem both_iff (p : A.carrier × B.carrier → A.carrier → B.carrier → Bool)
    (xs : List (A.carrier × B.carrier)) :
    both t ok A B p xs = true ↔ ∀ y ∈ xs, ∀ z ∈ xs, p y z.1 z.2 = true :=
  Logical.Proofs.Pats3.both_iff t ok A B p xs

/-- The wildcard in test 55 removes the second component from the
predicate's arguments. Both restrictions still range over every row. -/
theorem first_iff (p : A.carrier × B.carrier → A.carrier → Bool)
    (xs : List (A.carrier × B.carrier)) :
    first t ok A B p xs = true ↔ ∀ y ∈ xs, ∀ z ∈ xs, p y z.1 = true :=
  Logical.Proofs.Pats3.first_iff t ok A B p xs

end Pats3

-- Specializing a nominal type with two slots also changes the executable
-- representation of its argument vector. Both checks must still reduce.
private def maps := lem_files% ["map.lem" => "type map 'k 'v
let call (p:(map 'k 'v -> bool) -> bool) = forall (b MEM [true;false]). p (fun (m : map 'k 'v) -> b)
let mono = (call : ((map nat bool -> bool) -> bool) -> bool)
assert yes : mono (fun _ -> true)
assert no : mono (fun _ -> false)"]

private def checkMaps :=
  maps.standard t (by rcases ok with rfl | rfl <;> lem_rfl)

example : (checkMaps t ok).development.claims.map Claim.run = [true, false] := by
  rcases ok with rfl | rfl <;> lem_rfl

end Silmaril.Logic.Lem.Sugar.Standard.Logical
