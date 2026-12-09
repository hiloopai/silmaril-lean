module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CanonDecl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Canon.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Names.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Thms

public section

/-! # Iso-recursive type equality, declaratively: proofs

* `mapSub_eq_iff`: two subtypes have equal images under reference maps `f`, `g` exactly when
  they are `SubRel`-related by `f a = g c`; `subRel_mono` changes the reference relation,
  needing it only on the left side's references.
* `keysDistinct_canonTable`: `canonTable` never stores two equal keys. This is proved
  directly from `canonStep` (a key is pushed only when `findIdx?` finds no equal one); it
  does not follow from `Canon.Thms`, whose group invariant only associates each group with
  some stored key.
* `group_gs`: `Canon.Thms`' group invariant, for the groups of `gs` before name erasure.
* `eqv_iff_typeEq`: by strong induction on `x`. Classes are equal exactly when the groups
  have equal keys (`canonTable_group`, `keysDistinct_canonTable`) and the positions agree;
  keys are equal exactly when the members are `SubRel`-related, with references to earlier
  types compared by the induction hypothesis (`refF_iff`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CanonDecl

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

section
variable {κ : Type} (f g : Nat → κ)

theorem mapHeap_eq_iff (a c : HeapType Nat) :
    mapHeap f a = mapHeap g c ↔ HeapRel (fun a c => f a = g c) a c := by
  cases a <;> cases c <;> simp [mapHeap, HeapRel]

theorem mapVal_eq_iff (a c : BValType) :
    mapVal f a = mapVal g c ↔ ValRel (fun a c => f a = g c) a c := by
  rcases a with _ | _ | _ | _ | _ | ⟨na, ha⟩ | ⟨⟨⟩⟩ <;>
    rcases c with _ | _ | _ | _ | _ | ⟨nc, hc⟩ | ⟨⟨⟩⟩ <;>
    simp [mapVal, ValRel, mapRef, mapHeap_eq_iff]

theorem mapStorage_eq_iff (a c : BStorageType) :
    mapStorage f a = mapStorage g c ↔ StorageRel (fun a c => f a = g c) a c := by
  cases a <;> cases c <;> simp [mapStorage, StorageRel, mapVal_eq_iff]

theorem mapField_eq_iff (a c : BFieldType) :
    mapField f a = mapField g c ↔ FieldRel (fun a c => f a = g c) a c := by
  rcases a with ⟨ma, ta⟩; rcases c with ⟨mc, tc⟩
  simp [mapField, FieldRel, mapStorage_eq_iff]

theorem map_eq_iff_arrRel {α β γ : Type} (F : α → γ) (G : β → γ) (xs : Array α)
    (ys : Array β) :
    xs.map F = ys.map G ↔ ArrRel (fun a b => F a = G b) xs ys := by
  constructor
  · intro h
    have hs : xs.size = ys.size := by simpa using congrArg Array.size h
    refine ⟨hs, fun i h₁ h₂ => ?_⟩
    have := congrArg (·[i]?) h
    simpa [Array.getElem?_map, h₁, h₂] using this
  · rintro ⟨hs, hp⟩
    apply Array.ext (by simpa using hs)
    intro i h₁ h₂
    simp only [Array.getElem_map]
    exact hp i (by simpa using h₁) (by simpa using h₂)

theorem optMap_eq_iff (a c : Option Nat) :
    a.map f = c.map g ↔ OptRel (fun a c => f a = g c) a c := by
  cases a <;> cases c <;> simp [OptRel]

theorem mapSub_eq_iff (s t : BSubType) :
    mapSub f s = mapSub g t ↔ SubRel (fun a c => f a = g c) s t := by
  rcases s with ⟨st, ss, sf, sd, sb⟩; rcases t with ⟨tt, ts, tf, td, tb⟩
  simp only [mapSub, SubType.mk.injEq, SubRel, optMap_eq_iff]
  apply and_congr_left'
  cases st <;> cases tt <;> simp [CompRel, map_eq_iff_arrRel, mapVal_eq_iff, mapField_eq_iff]
end

section Mono
variable {r r' : Nat → Nat → Prop}

theorem heapRel_mono {x y : HeapType Nat} (h : ∀ a ∈ heapIdx x, ∀ c, r a c → r' a c) :
    HeapRel r x y → HeapRel r' x y := by
  cases x <;> cases y <;> simp only [HeapRel, heapIdx] at * <;>
    first | exact id | exact h _ (by simp) _

theorem valRel_mono {x y : BValType} (h : ∀ a ∈ valIdx x, ∀ c, r a c → r' a c) :
    ValRel r x y → ValRel r' x y := by
  rcases x with _ | _ | _ | _ | _ | ⟨nx, hx⟩ | ⟨⟨⟩⟩ <;>
    rcases y with _ | _ | _ | _ | _ | ⟨ny, hy⟩ | ⟨⟨⟩⟩ <;> simp only [ValRel] <;>
    try exact id
  exact fun ⟨hn, hh⟩ => ⟨hn, heapRel_mono h hh⟩

theorem storageRel_mono {x y : BStorageType} (h : ∀ a ∈ storageIdx x, ∀ c, r a c → r' a c) :
    StorageRel r x y → StorageRel r' x y := by
  cases x <;> cases y <;> simp only [StorageRel] <;> try exact id
  exact valRel_mono h

theorem fieldRel_mono {x y : BFieldType} (h : ∀ a ∈ storageIdx x.typ, ∀ c, r a c → r' a c) :
    FieldRel r x y → FieldRel r' x y := fun ⟨hm, hs⟩ => ⟨hm, storageRel_mono h hs⟩

theorem optRel_mono {x y : Option Nat} (h : ∀ a ∈ x.toList, ∀ c, r a c → r' a c) :
    OptRel r x y → OptRel r' x y := by
  cases x <;> cases y <;> simp only [OptRel] <;> try exact id
  exact h _ (by simp) _

theorem subRel_mono {s t : BSubType} (h : ∀ a ∈ subIdx s, ∀ c, r a c → r' a c) :
    SubRel r s t → SubRel r' s t := by
  rcases s with ⟨st, ss, sf, sd, sb⟩
  rintro ⟨hc, hs, hf, hd, hb⟩
  simp only [subIdx, List.mem_append] at h
  refine ⟨?_, optRel_mono (fun a ha => h a (Or.inl (Or.inl (Or.inr ha)))) hs, hf,
    optRel_mono (fun a ha => h a (Or.inl (Or.inr ha))) hd,
    optRel_mono (fun a ha => h a (Or.inr ha)) hb⟩
  have h' : ∀ a, a ∈ (match st with
      | .func f => f.params.toList.flatMap (fun p : Option String × BValType => valIdx p.2) ++
          f.results.toList.flatMap valIdx
      | .struct fs =>
        fs.toList.flatMap (fun p : Option String × BFieldType => storageIdx p.2.typ)
      | .array f => storageIdx f.typ
      | .cont y => [y]) → ∀ c, r a c → r' a c := fun a ha => h a (Or.inl (Or.inl (Or.inl ha)))
  clear h
  rcases t with ⟨tt, ts, tf, td, tb⟩
  simp only at hc ⊢
  cases st <;> cases tt <;> simp only [CompRel] at hc ⊢ <;> try exact hc.elim
  · rename_i f g
    obtain ⟨⟨hps, hp⟩, ⟨hrs, hr⟩⟩ := hc
    refine ⟨⟨hps, fun i h₁ h₂ => valRel_mono (fun a ha => h' a ?_) (hp i h₁ h₂)⟩,
      ⟨hrs, fun i h₁ h₂ => valRel_mono (fun a ha => h' a ?_) (hr i h₁ h₂)⟩⟩
    · exact List.mem_append_left _
        (List.mem_flatMap.mpr ⟨_, Array.getElem_mem_toList h₁, ha⟩)
    · exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_, Array.getElem_mem_toList h₁, ha⟩)
  · obtain ⟨hs', hp⟩ := hc
    exact ⟨hs', fun i h₁ h₂ => fieldRel_mono (fun a ha => h' a
      (List.mem_flatMap.mpr ⟨_, Array.getElem_mem_toList h₁, ha⟩)) (hp i h₁ h₂)⟩
  · exact fieldRel_mono h' hc
  · exact h' _ (by simp) _ hc
end Mono

/-- The stored keys are distinct. -/
def KeysDistinct (st : CanonSt) : Prop :=
  ∀ (i j : Nat) (k : List (SubType CIdx Empty)), st.keys[i]? = some k → st.keys[j]? = some k →
    i = j

theorem keysDistinct_step {st : CanonSt} (h : KeysDistinct st) (g : BRecType) :
    KeysDistinct (canonStep st g) := by
  unfold canonStep
  simp only
  generalize hkey : (g.toList.map fun p => mapSub (fun x =>
    if h : x < st.tbl.size then CIdx.canon st.tbl[x].1 st.tbl[x].2
    else if x < st.tbl.size + g.size then .inner (x - st.tbl.size) else .bad x) p.2) = key
  cases hf : st.keys.findIdx? (· == key) with
  | some i =>
    have hi := (Array.findIdx?_eq_some_iff_getElem.mp hf).1
    simp only [Option.getD_some, Nat.ne_of_lt hi, ite_false]
    exact fun i j k => h i j k
  | none =>
    simp only [Option.getD_none, ite_true]
    have hne : ∀ i (hi : i < st.keys.size), st.keys[i] ≠ key := by
      intro i hi he
      have := Array.findIdx?_eq_none_iff.mp hf st.keys[i] (Array.getElem_mem hi)
      simp [he] at this
    intro i j k hi hj
    simp only at hi hj
    rw [Array.getElem?_push] at hi hj
    split at hi <;> split at hj
    · omega
    · rename_i h1 h2; cases hi
      obtain ⟨hj', hjk⟩ := Array.getElem?_eq_some_iff.mp hj
      exact absurd hjk (hne j hj')
    · rename_i h1 h2; cases hj
      obtain ⟨hi', hik⟩ := Array.getElem?_eq_some_iff.mp hi
      exact absurd hik (hne i hi')
    · exact h i j k hi hj

theorem keysDistinct_foldl : ∀ (G : List BRecType) (st : CanonSt), KeysDistinct st →
    KeysDistinct (G.foldl canonStep st)
  | [], _, h => h
  | g :: G, _, h => keysDistinct_foldl G _ (keysDistinct_step h g)

theorem keysDistinct_canonTable (G : List BRecType) : KeysDistinct (G.foldl canonStep {}) :=
  keysDistinct_foldl G {} (fun i j k hi => by simp at hi)

/-- How a group at `b` of size `n` refers to type `y` in its canonical key. -/
abbrev refF (T : Array (Nat × Nat)) (b n : Nat) : Nat → CIdx := fun y =>
  if y < b then CIdx.canon T[y]!.1 T[y]!.2 else if y < b + n then .inner (y - b) else .bad y

theorem size_eraseRec (g : BRecType) : (eraseRec g).size = g.size := by simp [eraseRec]

theorem base_map (L : List BRecType) : base (L.map eraseRec) = base L := by
  induction L with
  | nil => rfl
  | cons g L ih => simp_all [base, eraseRec]

theorem base_append_cons (L R : List BRecType) (g : BRecType) :
    base (L ++ g :: R) = base L + g.size + base R := by
  simp [base]; omega

theorem mapSub_eraseSub {κ : Type} (f : Nat → κ) (s : BSubType) :
    mapSub f (eraseSub s) = mapSub f s := by
  rcases s with ⟨t, _, _, _, _⟩
  cases t <;> simp [mapSub, eraseSub]

theorem canon_size (gs : List BRecType) : (canonTable (gs.map eraseRec)).size = base gs := by
  rw [canonTable_size, ← base_map]; rfl

theorem group_gs {gs L R : List BRecType} {g : BRecType} (h : gs = L ++ g :: R) :
    ∃ gid, ((gs.map eraseRec).foldl canonStep {}).keys[gid]? =
        some (g.toList.map fun p =>
          mapSub (refF (canonTable (gs.map eraseRec)) (base L) g.size) p.2) ∧
      ∀ q < g.size, (canonTable (gs.map eraseRec))[base L + q]? = some (gid, q) := by
  have h' : gs.map eraseRec = L.map eraseRec ++ eraseRec g :: R.map eraseRec := by simp [h]
  obtain ⟨gid, hk, hm⟩ := canonTable_group h'
  have hb : ((L.map eraseRec).flatMap fun g => g.toList.map (·.2)).length = base L :=
    base_map L
  rw [hb, size_eraseRec] at hk hm
  refine ⟨gid, ?_, hm⟩
  rw [hk]
  simp [eraseRec, mapSub_eraseSub]

theorem refF_iff {T : Array (Nat × Nat)} {b₁ n₁ b₂ n₂ a c : Nat} (ha : a < b₁ + n₁)
    (P : Nat → Nat → Prop) (hP : a < b₁ → c < b₂ → (P a c ↔ T[a]! = T[c]!)) :
    refF T b₁ n₁ a = refF T b₂ n₂ c ↔
      ((a < b₁ ∧ c < b₂ ∧ P a c) ∨
        (b₁ ≤ a ∧ a < b₁ + n₁ ∧ b₂ ≤ c ∧ c < b₂ + n₂ ∧
          a - b₁ = c - b₂)) := by
  unfold refF
  by_cases h₁ : a < b₁
  · by_cases h₂ : c < b₂
    · simp only [h₁, h₂, ite_true, CIdx.canon.injEq, true_and, hP h₁ h₂, Prod.ext_iff]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h, -⟩)
        · exact h
        · omega
    · by_cases h₃ : c < b₂ + n₂ <;> simp [h₁, h₂, h₃] <;> omega
  · have h₄ : a < b₁ + n₁ := ha
    by_cases h₂ : c < b₂
    · simp only [h₁, h₂, h₄, ite_true, ite_false, reduceCtorEq, false_and, false_or,
        false_iff]
      intro h; omega
    · by_cases h₃ : c < b₂ + n₂
      · simp only [h₁, h₂, h₃, h₄, ite_false, ite_true, CIdx.inner.injEq, false_and,
          false_or]
        constructor
        · intro h; refine ⟨?_, trivial, ?_, trivial, h⟩ <;> omega
        · exact fun h => h.2.2.2.2
      · simp only [h₁, h₂, h₃, h₄, ite_true, ite_false, reduceCtorEq, false_and, false_or,
          false_iff]
        intro h; exact h.2.2.2.elim

theorem typeEq_unfold (G : List BRecType) (x y : Nat) : TypeEq G x y ↔
    ∃ L₁ g₁ R₁ L₂ g₂ R₂ q, G = L₁ ++ g₁ :: R₁ ∧ G = L₂ ++ g₂ :: R₂ ∧
      g₁.size = g₂.size ∧ q < g₁.size ∧ x = base L₁ + q ∧ y = base L₂ + q ∧
      ∀ j (h₁ : j < g₁.size) (h₂ : j < g₂.size), SubRel (fun a c =>
        (∃ _ : a < x, a < base L₁ ∧ c < base L₂ ∧ TypeEq G a c) ∨
        (base L₁ ≤ a ∧ a < base L₁ + g₁.size ∧ base L₂ ≤ c ∧
          c < base L₂ + g₂.size ∧
          a - base L₁ = c - base L₂)) g₁[j].2 g₂[j].2 := by
  rw [TypeEq]

/-- The class of a member of a group, from `group_gs`. -/
theorem class_of {T : Array (Nat × Nat)} {b n gid x : Nat}
    (hm : ∀ q < n, T[b + q]? = some (gid, q)) (h₁ : b ≤ x) (h₂ : x < b + n) :
    T[x]! = (gid, x - b) := by
  have := hm (x - b) (by omega)
  rw [show b + (x - b) = x by omega] at this
  have hx := (Array.getElem?_eq_some_iff.mp this)
  rw [getElem!_pos T x hx.1, hx.2]

theorem eqv_iff_typeEq (gs : List BRecType) (hs : RefsInScope gs) :
    ∀ x y, (TypeEnv.ofGroups gs).eqv x y = true ↔ TypeEq gs x y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
  intro y
  have hE : (TypeEnv.ofGroups gs).canon = canonTable (gs.map eraseRec) := rfl
  generalize hT : canonTable (gs.map eraseRec) = T at hE
  rw [TypeEnv.eqv_iff, hE, typeEq_unfold]
  have hTs : T.size = base gs := by rw [← hT]; exact canon_size gs
  rw [hTs]
  -- references of earlier types: `TypeEq` is the class equality
  have hP : ∀ a c, a < x → a < base gs → c < base gs →
      (TypeEq gs a c ↔ T[a]! = T[c]!) := by
    intro a c hax ha hc
    rw [← ih a hax c, TypeEnv.eqv_iff, hE, hTs]
    exact ⟨fun h => h.2.2, fun h => ⟨ha, hc, h⟩⟩
  -- the key entries of two groups agree exactly when their members are related
  have hrel : ∀ {L₁ g₁ R₁ L₂ g₂ R₂}, gs = L₁ ++ g₁ :: R₁ →
      gs = L₂ ++ g₂ :: R₂ → base L₁ ≤ x → g₁.size = g₂.size →
      ∀ j (h₁ : j < g₁.size) (h₂ : j < g₂.size),
      (mapSub (refF T (base L₁) g₁.size) g₁[j].2 =
          mapSub (refF T (base L₂) g₂.size) g₂[j].2 ↔
        SubRel (fun a c =>
          (∃ _ : a < x, a < base L₁ ∧ c < base L₂ ∧ TypeEq gs a c) ∨
          (base L₁ ≤ a ∧ a < base L₁ + g₁.size ∧ base L₂ ≤ c ∧
          c < base L₂ + g₂.size ∧
            a - base L₁ = c - base L₂)) g₁[j].2 g₂[j].2) := by
    intro L₁ g₁ R₁ L₂ g₂ R₂ e₁ e₂ hbx _ j h₁ h₂
    have hb₁ : base L₁ + g₁.size ≤ base gs := by rw [e₁, base_append_cons]; omega
    have hb₂ : base L₂ + g₂.size ≤ base gs := by rw [e₂, base_append_cons]; omega
    rw [mapSub_eq_iff]
    have key : ∀ a ∈ subIdx g₁[j].2, ∀ c,
        (refF T (base L₁) g₁.size a = refF T (base L₂) g₂.size c ↔
          ((∃ _ : a < x, a < base L₁ ∧ c < base L₂ ∧ TypeEq gs a c) ∨
            (base L₁ ≤ a ∧ a < base L₁ + g₁.size ∧ base L₂ ≤ c ∧
          c < base L₂ + g₂.size ∧
              a - base L₁ = c - base L₂))) := by
      intro a ha c
      have ha' := hs L₁ g₁ R₁ e₁ j h₁ a ha
      rw [refF_iff ha' (TypeEq gs) (fun h₃ h₄ => hP a c (by omega) (by omega) (by omega))]
      constructor
      · rintro (⟨h₃, h₄, h₅⟩ | h)
        · exact Or.inl ⟨by omega, h₃, h₄, h₅⟩
        · exact Or.inr h
      · rintro (⟨-, h₃, h₄, h₅⟩ | h)
        · exact Or.inl ⟨h₃, h₄, h₅⟩
        · exact Or.inr h
    exact ⟨subRel_mono fun a ha c => (key a ha c).mp,
      subRel_mono fun a ha c => (key a ha c).mpr⟩
  constructor
  · rintro ⟨hx, hy, hxy⟩
    obtain ⟨L₁, g₁, R₁, e₁, l₁, u₁, -⟩ := canonTable_locate gs x hx
    obtain ⟨L₂, g₂, R₂, e₂, l₂, u₂, -⟩ := canonTable_locate gs y hy
    change base L₁ ≤ x at l₁; change x < base L₁ + g₁.size at u₁
    change base L₂ ≤ y at l₂; change y < base L₂ + g₂.size at u₂
    obtain ⟨gid₁, hk₁, hm₁⟩ := group_gs e₁
    obtain ⟨gid₂, hk₂, hm₂⟩ := group_gs e₂
    rw [hT] at hk₁ hm₁ hk₂ hm₂
    rw [class_of hm₁ l₁ u₁, class_of hm₂ l₂ u₂, Prod.mk.injEq] at hxy
    obtain ⟨rfl, hq⟩ := hxy
    rw [hk₁, Option.some.injEq] at hk₂
    have hsz : g₁.size = g₂.size := by simpa using congrArg List.length hk₂
    refine ⟨L₁, g₁, R₁, L₂, g₂, R₂, x - base L₁, e₁, e₂, hsz,
      by omega, by omega, by omega,
      fun j h₁ h₂ => (hrel e₁ e₂ l₁ hsz j h₁ h₂).mp ?_⟩
    have := congrArg (·[j]?) hk₂
    simpa [h₁, h₂] using this
  · rintro ⟨L₁, g₁, R₁, L₂, g₂, R₂, q, e₁, e₂, hsz, hq, rfl, rfl, hm⟩
    obtain ⟨gid₁, hk₁, hm₁⟩ := group_gs e₁
    obtain ⟨gid₂, hk₂, hm₂⟩ := group_gs e₂
    rw [hT] at hk₁ hm₁ hk₂ hm₂
    have hb₁ : base L₁ + g₁.size ≤ base gs := by rw [e₁, base_append_cons]; omega
    have hb₂ : base L₂ + g₂.size ≤ base gs := by rw [e₂, base_append_cons]; omega
    have hkeq : (g₁.toList.map fun p => mapSub (refF T (base L₁) g₁.size) p.2) =
        (g₂.toList.map fun p => mapSub (refF T (base L₂) g₂.size) p.2) := by
      apply List.ext_getElem (by simpa using hsz)
      intro j h₁ h₂
      simp only [List.getElem_map, Array.getElem_toList]
      simp only [List.length_map, Array.length_toList] at h₁ h₂
      exact (hrel e₁ e₂ (by omega) hsz j h₁ h₂).mpr (hm j h₁ h₂)
    rw [hkeq] at hk₁
    have hg : gid₁ = gid₂ := by
      have hd := keysDistinct_canonTable (gs.map eraseRec)
      exact hd gid₁ gid₂ _ hk₁ hk₂
    subst hg
    refine ⟨by omega, by omega, ?_⟩
    rw [class_of hm₁ (by omega) (by omega), class_of hm₂ (by omega) (by omega)]
    simp

theorem subIdx_eraseSub (s : BSubType) : subIdx (eraseSub s) = subIdx s := by
  rcases s with ⟨t, _, _, _, _⟩
  cases t <;> simp [subIdx, eraseSub, List.flatMap_map]

theorem groupsOk_split {E : TypeEnv} : ∀ {b : Nat} {G : List BRecType}, GroupsOk E b G →
    ∀ L g R, G = L ++ g :: R → ∀ j (h : j < g.size),
      TypeDefOk E (b + base L + g.size) (b + base L + j) g[j].2
  | b, [], _, L, g, R, e, _, _ => by simp at e
  | b, g' :: G, ⟨hg, _, hr⟩, L, g, R, e, j, h => by
    cases L with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simpa [base] using hg j h
    | cons g'' L =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := groupsOk_split hr L g R e j h
      have hb : base (g' :: L) = g'.size + base L := by simp [base]
      rw [hb, ← Nat.add_assoc]
      exact this

theorem refsInScope_of_checkTypes {gs : List BRecType} (h : checkTypes gs = .ok ()) :
    RefsInScope gs := by
  have hok := (checkTypes_ok_iff gs).mp h
  intro L g R e j hj y hy
  have e' : gs.map eraseRec = L.map eraseRec ++ eraseRec g :: R.map eraseRec := by simp [e]
  have hj' : j < (eraseRec g).size := by rwa [size_eraseRec]
  have hd := groupsOk_split hok _ _ _ e' j hj'
  have := hd.refsInScope y (by simpa [eraseRec, subIdx_eraseSub] using hy)
  simpa [base_map, size_eraseRec] using this

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CanonDecl
