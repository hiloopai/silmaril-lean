module

public import Mathlib.Data.List.Dedup
public import Silmaril.Semantics.Linking.Relational.Defs
import Silmaril.Proofs.Semantics.Linking.Relational.Basic

@[expose] public section
namespace Silmaril.Semantics.Linking.Relational

universe u v w x y z

section

variable {Left : Type u} {Right : Type v} {Out : Type w}
variable {Witness : Left → Right → Type x}

/-- Both raw triples and triples bounded by a fixed ceiling form complete lattices. -/
theorem linkRel_lattices (ceiling : LinkRel Left Right Out) :
    Nonempty (CompleteLattice (LinkRel Left Right Out) × CompleteLattice (Set.Iic ceiling)) :=
  ⟨⟨inferInstance, inferInstance⟩⟩

theorem witnessProposals_lattice (Witness : Left → Right → Type x) :
    Nonempty (CompleteLattice (WitnessProposals Witness)) := ⟨inferInstance⟩

theorem ofWitnesses_iff (proposals : WitnessProposals Witness)
    (output : ∀ left right, Witness left right → Out) (left : Left) (right : Right) (out : Out) :
    ((left, right), out) ∈ ofWitnesses proposals output ↔
      ∃ w ∈ proposals left right, out = output left right w := Iff.rfl

theorem ofWitnesses_mono (output : ∀ left right, Witness left right → Out) :
    Monotone (fun proposals => ofWitnesses proposals output) :=
  fun _ _ h p ⟨w, hw, eq⟩ => ⟨w, h p.1.1 p.1.2 hw, eq⟩

variable {LeftView : Type x} {RightView : Type y} {OutView : Type z}
variable (leftView : Left → LeftView) (rightView : Right → RightView) (outView : Out → OutView)

theorem comap_iff (link : LinkRel LeftView RightView OutView) (left : Left) (right : Right) (out : Out) :
    ((left, right), out) ∈ comap link leftView rightView outView ↔
      ((leftView left, rightView right), outView out) ∈ link := Iff.rfl

theorem comap_mono : Monotone (fun link => comap link leftView rightView outView) :=
  fun _ _ h _ hp => h hp

theorem comap_inf (link next : LinkRel LeftView RightView OutView) :
    comap (link ⊓ next) leftView rightView outView =
      comap link leftView rightView outView ⊓ comap next leftView rightView outView := rfl

end

variable {Item : Type u} {State : Type v}

theorem foldFrom_mono (seed : State) (items : List Item) :
    Monotone (fun step : LinkRel Item State State => foldFrom step seed items) :=
  fun _ _ h => Proofs.foldFrom_mono seed items h

variable {A : Type u} {link : BinaryLink A}

/-- The raw binary and collection relation spaces are powersets. -/
theorem relation_lattices (A : Type u) :
    Nonempty (CompleteLattice (BinaryLink A) × CompleteLattice (SetRel (List A) A) ×
      CompleteLattice (SetRel (Multiset A) A) × CompleteLattice (SetRel (Set A) A)) :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩⟩

theorem listFold_pair (a b out : A) : ([a, b], out) ∈ listLink link ↔ ((a, b), out) ∈ link := by
  change out ∈ listFold link [a, b] ↔ _
  simp [listFold]

/-- Enlarging the binary relation can only admit additional schedules and outcomes. -/
theorem listLink_mono : Monotone (listLink (A := A)) :=
  fun _ _ h p hp => Proofs.listFold_mono p.1 h hp

theorem multisetLink_mono : Monotone (multisetLink (A := A)) :=
  fun _ _ h _ ⟨xs, eq, hx⟩ => ⟨xs, eq, listLink_mono h hx⟩

theorem supportLink_mono : Monotone (supportLink (A := A)) :=
  fun _ _ h _ ⟨bag, eq, hb⟩ => ⟨bag, eq, multisetLink_mono h hb⟩

/-- Every permutation gives exactly the same outcomes under relational
associativity and commutativity. -/
theorem listFold_perm (assoc : Associative link) (comm : Commutative link)
    {xs ys : List A} (perm : xs.Perm ys) : listFold link xs = listFold link ys :=
  Proofs.listFold_perm assoc comm perm

/-- Coherence for every permutation is equivalent to the two binary laws. -/
theorem listFold_perm_iff :
    (∀ {xs ys : List A}, xs.Perm ys → listFold link xs = listFold link ys) ↔
      Associative link ∧ Commutative link := Proofs.listFold_perm_iff

theorem multisetLink_of_list {xs : List A} {out : A} (h : (xs, out) ∈ listLink link) :
    ((xs : Multiset A), out) ∈ multisetLink link := ⟨xs, rfl, h⟩

theorem multisetLink_coe_iff (assoc : Associative link) (comm : Commutative link)
    (xs : List A) (out : A) : ((xs : Multiset A), out) ∈ multisetLink link ↔
      (xs, out) ∈ listLink link := Proofs.multisetLink_coe_iff assoc comm xs out

/-- Deduplication uses relational idempotence in addition to the permutation laws. -/
theorem listFold_dedup [DecidableEq A] (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) (xs : List A) : listFold link xs.dedup = listFold link xs :=
  Proofs.listFold_dedup assoc comm idem xs

theorem listFold_same_support (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) {xs ys : List A} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    listFold link xs = listFold link ys := Proofs.listFold_same_support assoc comm idem same

/-- Coherence for every pair of lists of the same support adds exactly idempotence. -/
theorem listFold_support_iff :
    (∀ {xs ys : List A}, (∀ a, a ∈ xs ↔ a ∈ ys) → listFold link xs = listFold link ys) ↔
      Associative link ∧ Commutative link ∧ Idempotent link := Proofs.listFold_support_iff

/-- Without algebraic premises, support linking is the existential image of
list linking under the map that forgets order and multiplicity. -/
theorem supportLink_iff (support : Set A) (out : A) : (support, out) ∈ supportLink link ↔
    ∃ xs : List A, {a | a ∈ xs} = support ∧ (xs, out) ∈ listLink link :=
  Proofs.supportLink_iff support out

theorem supportLink_setOf_iff (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) (xs : List A) (out : A) :
    ({a | a ∈ xs}, out) ∈ supportLink link ↔ (xs, out) ∈ listLink link :=
  Proofs.supportLink_setOf_iff assoc comm idem xs out

theorem supportLink_multiset_iff (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) (bag : Multiset A) (out : A) :
    ({a | a ∈ bag}, out) ∈ supportLink link ↔ (bag, out) ∈ multisetLink link :=
  Proofs.supportLink_multiset_iff assoc comm idem bag out

end Silmaril.Semantics.Linking.Relational
