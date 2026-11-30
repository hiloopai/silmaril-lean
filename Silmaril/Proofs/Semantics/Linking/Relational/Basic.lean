module

public import Silmaril.Semantics.Linking.Relational.Defs
public import Mathlib.Data.List.Dedup

public section
namespace Silmaril.Semantics.Linking.Relational.Proofs

universe u v

variable {Item : Type u} {State : Type v} {step nextStep : LinkRel Item State State}

theorem foldFrom_mono (seed : State) (items : List Item) (hle : step ≤ nextStep) :
    foldFrom step seed items ≤ foldFrom nextStep seed items := by
  induction items with
  | nil => exact le_rfl
  | cons item rest ih =>
    rintro out ⟨tail, htail, hout⟩
    exact ⟨tail, ih htail, hle hout⟩

variable {A : Type u} {link next : BinaryLink A}

private theorem cons_congr (a : A) {xs ys : List A} (empty : xs = [] ↔ ys = [])
    (same : listFold link xs = listFold link ys) :
    listFold link (a :: xs) = listFold link (a :: ys) := by
  cases xs with
  | nil => rw [empty.mp rfl]
  | cons x xs =>
    cases ys with
    | nil => exact False.elim (List.cons_ne_nil _ _ (empty.mpr rfl))
    | cons y ys =>
      ext out
      simp only [listFold, Set.mem_ofPred_eq, same]

theorem listFold_mono (xs : List A) (hle : link ≤ next) :
    listFold link xs ≤ listFold next xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases xs with
    | nil => exact le_rfl
    | cons b rest =>
      rintro out ⟨tail, htail, hout⟩
      exact ⟨tail, ih htail, hle hout⟩

private theorem swap_of_assoc (assoc : Associative link) (comm : Commutative link)
    {a b c out : A} :
    (∃ bc, ((b, c), bc) ∈ link ∧ ((a, bc), out) ∈ link) →
    (∃ ac, ((a, c), ac) ∈ link ∧ ((b, ac), out) ∈ link) := by
  intro h
  obtain ⟨ab, hab, hout⟩ := (assoc a b c out).mpr h
  exact (assoc b a c out).mp ⟨ab, (comm a b ab).mp hab, hout⟩

private theorem fold_swap (assoc : Associative link) (comm : Commutative link)
    (a b : A) (xs : List A) : listFold link (a :: b :: xs) = listFold link (b :: a :: xs) := by
  ext out
  cases xs with
  | nil => simpa [listFold] using comm a b out
  | cons c rest =>
    constructor
    · rintro ⟨bc, ⟨tail, htail, hbc⟩, hout⟩
      obtain ⟨ac, hac, hout⟩ := swap_of_assoc assoc comm ⟨bc, hbc, hout⟩
      exact ⟨ac, ⟨tail, htail, hac⟩, hout⟩
    · rintro ⟨ac, ⟨tail, htail, hac⟩, hout⟩
      obtain ⟨bc, hbc, hout⟩ := swap_of_assoc assoc comm ⟨ac, hac, hout⟩
      exact ⟨bc, ⟨tail, htail, hbc⟩, hout⟩

theorem listFold_perm (assoc : Associative link) (comm : Commutative link)
    {xs ys : List A} (perm : xs.Perm ys) : listFold link xs = listFold link ys := by
  induction perm with
  | nil => rfl
  | cons a perm ih =>
    exact cons_congr a ⟨fun h => (h ▸ perm).nil_eq.symm, fun h => (h ▸ perm).eq_nil⟩ ih
  | swap a b xs => exact fold_swap assoc comm b a xs
  | trans _ _ first second => exact first.trans second

theorem listFold_perm_iff :
    (∀ {xs ys : List A}, xs.Perm ys → listFold link xs = listFold link ys) ↔
      Associative link ∧ Commutative link := by
  constructor
  · intro coherent
    have comm : Commutative link := by
      intro a b out
      have same := Set.ext_iff.mp (coherent (List.Perm.swap b a [])) out
      simpa [listFold] using same
    refine ⟨?_, comm⟩
    intro a b c out
    have rotate : ([c, a, b] : List A).Perm [a, b, c] :=
      (List.Perm.swap a c [b]).trans ((List.Perm.swap b c []).cons a)
    have same := Set.ext_iff.mp (coherent rotate) out
    simpa [listFold, comm c _ out] using same
  · rintro ⟨assoc, comm⟩ xs ys perm
    exact listFold_perm assoc comm perm

private theorem fold_contract (assoc : Associative link) (idem : Idempotent link)
    (a : A) (xs : List A) : listFold link (a :: a :: xs) = listFold link (a :: xs) := by
  ext out
  cases xs with
  | nil => simpa [listFold] using idem a out
  | cons b rest =>
    constructor
    · rintro ⟨inner, ⟨tail, htail, hin⟩, hout⟩
      obtain ⟨dup, hdup, hout⟩ := (assoc a a tail out).mpr ⟨inner, hin, hout⟩
      exact ⟨tail, htail, (idem a dup).mp hdup ▸ hout⟩
    · rintro ⟨tail, htail, hout⟩
      obtain ⟨inner, hin, hout⟩ := (assoc a a tail out).mp ⟨a, (idem a a).mpr rfl, hout⟩
      exact ⟨inner, ⟨tail, htail, hin⟩, hout⟩

theorem listFold_dedup [DecidableEq A] (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) (xs : List A) : listFold link xs.dedup = listFold link xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases seen : a ∈ xs
    · rw [List.dedup_cons_of_mem seen, ih]
      obtain ⟨pre, post, eq⟩ := List.append_of_mem seen
      have perm : xs.Perm (a :: (pre ++ post)) := eq ▸ List.perm_middle
      calc
        listFold link xs = listFold link (a :: (pre ++ post)) := listFold_perm assoc comm perm
        _ = listFold link (a :: a :: (pre ++ post)) := (fold_contract assoc idem _ _).symm
        _ = listFold link (a :: xs) := listFold_perm assoc comm (perm.symm.cons a)
    · rw [List.dedup_cons_of_notMem seen]
      exact cons_congr a (List.dedup_eq_nil xs) ih

theorem listFold_same_support (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) {xs ys : List A} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    listFold link xs = listFold link ys := by
  classical
  rw [← listFold_dedup assoc comm idem xs, ← listFold_dedup assoc comm idem ys]
  apply listFold_perm assoc comm
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)).mpr
  simpa only [List.mem_dedup] using same

theorem listFold_support_iff :
    (∀ {xs ys : List A}, (∀ a, a ∈ xs ↔ a ∈ ys) → listFold link xs = listFold link ys) ↔
      Associative link ∧ Commutative link ∧ Idempotent link := by
  constructor
  · intro coherent
    obtain ⟨assoc, comm⟩ := listFold_perm_iff.mp (fun perm => coherent (fun _ => perm.mem_iff))
    refine ⟨assoc, comm, ?_⟩
    intro a out
    have same : listFold link [a, a] = listFold link [a] := coherent (by simp)
    simpa [listFold] using Set.ext_iff.mp same out
  · rintro ⟨assoc, comm, idem⟩ xs ys same
    exact listFold_same_support assoc comm idem same

theorem multisetLink_coe_iff (assoc : Associative link) (comm : Commutative link)
    (xs : List A) (out : A) : ((xs : Multiset A), out) ∈ multisetLink link ↔
      (xs, out) ∈ listLink link := by
  constructor
  · rintro ⟨ys, eq, hy⟩
    change out ∈ listFold link ys at hy
    rwa [listFold_perm assoc comm (Multiset.coe_eq_coe.mp eq)] at hy
  · exact fun h => ⟨xs, rfl, h⟩

theorem supportLink_iff (support : Set A) (out : A) : (support, out) ∈ supportLink link ↔
    ∃ xs : List A, {a | a ∈ xs} = support ∧ (xs, out) ∈ listLink link := by
  constructor
  · rintro ⟨_, hs, xs, rfl, hx⟩
    exact ⟨xs, by simpa only [Multiset.mem_coe] using hs, hx⟩
  · rintro ⟨xs, hs, hx⟩
    exact ⟨xs, by simpa only [Multiset.mem_coe] using hs, xs, rfl, hx⟩

theorem supportLink_setOf_iff (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) (xs : List A) (out : A) :
    ({a | a ∈ xs}, out) ∈ supportLink link ↔ (xs, out) ∈ listLink link := by
  rw [supportLink_iff]
  constructor
  · rintro ⟨ys, eq, hy⟩
    have same (a : A) : a ∈ ys ↔ a ∈ xs := Set.ext_iff.mp eq a
    change out ∈ listFold link ys at hy
    rwa [listFold_same_support assoc comm idem same] at hy
  · exact fun h => ⟨xs, rfl, h⟩

theorem supportLink_multiset_iff (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) (bag : Multiset A) (out : A) :
    ({a | a ∈ bag}, out) ∈ supportLink link ↔ (bag, out) ∈ multisetLink link := by
  rw [← Multiset.coe_toList bag, multisetLink_coe_iff assoc comm]
  simpa only [Multiset.mem_coe] using supportLink_setOf_iff assoc comm idem bag.toList out

end Silmaril.Semantics.Linking.Relational.Proofs
