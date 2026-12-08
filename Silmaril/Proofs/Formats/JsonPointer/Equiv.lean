module

public import Silmaril.Formats.JsonPointer.Equiv.Defs

/-!
# Proofs for RFC 6901 observational equivalence, quotient congruence, and concrete `iff`-equality

Proves:
1. Quotient soundness/exactness and reusable congruence for pointer and byte queries.
2. Substantive `iff`-equality on `CanonicalOrderedJson` (strictly sorted, duplicate-free
   object keys), including a concrete `ExtensionalJsonCarrier CanonicalOrderedJson OrderedScalar`
   instance.
3. Non-triviality and boundary counterexamples:
   * Empty-pointer (`JsonPointer.root`) observation does not determine containers.
   * Array vs. object numeric-label ambiguity (`["a", "b"]` vs `{"0": "a", "1": "b"}`).
   * Duplicate-free without canonical key order does not imply literal equality.
   * Non-decreasing keys with duplicates do not imply literal equality.
   * `Lean.Json` `Std.TreeMap.Raw` BST-shape counterexample (same `toList` and same
     `resolve` on every pointer, yet distinct `Lean.Json` terms).
-/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonPointer.Equiv

open Silmaril.Formats.JsonPointer

/-! ## §1 Quotient laws and reusable congruence -/

theorem pointerQuotient_mk_eq_iff (d₁ d₂ : OrderedJson) :
    PointerQuotient.mk d₁ = PointerQuotient.mk d₂ ↔ PointerEquiv d₁ d₂ :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem pointerQuotient_mk_eq_iff_extEq (d₁ d₂ : OrderedJson) :
    PointerQuotient.mk d₁ = PointerQuotient.mk d₂ ↔ OrderedJson.ExtEq d₁ d₂ := by
  rw [pointerQuotient_mk_eq_iff, orderedJson_extEq_iff_pointerObsEq]

theorem pointerEquiv_congr_resolve_ok {d₁ d₂ v₁ v₂ : OrderedJson} {ptr : JsonPointer}
    (h : PointerEquiv d₁ d₂)
    (h₁ : resolve d₁ ptr = .ok v₁)
    (h₂ : resolve d₂ ptr = .ok v₂) :
    PointerEquiv v₁ v₂ := by
  have hq : PointerQuotient.mk d₁ = PointerQuotient.mk d₂ := Quotient.sound h
  have hr : PointerQuotient.resolve (PointerQuotient.mk d₁) ptr =
      PointerQuotient.resolve (PointerQuotient.mk d₂) ptr :=
    congrArg (fun q => PointerQuotient.resolve q ptr) hq
  change (resolve d₁ ptr).map PointerQuotient.mk = (resolve d₂ ptr).map PointerQuotient.mk at hr
  rw [h₁, h₂] at hr
  exact Quotient.exact (Except.ok.inj hr)

theorem pointerEquiv_congr_resolve_error {d₁ d₂ : OrderedJson} {ptr : JsonPointer}
    (h : PointerEquiv d₁ d₂) (e : ResolveError) :
    resolve d₁ ptr = .error e ↔ resolve d₂ ptr = .error e := by
  have hp := h ptr
  cases h₁ : resolve d₁ ptr <;> cases h₂ : resolve d₂ ptr <;>
    rw [h₁, h₂] at hp <;> simp [ObsResultEq] at hp ⊢
  · subst hp; exact Iff.rfl

theorem pointerEquiv_congr_resolve_quot {d₁ d₂ : OrderedJson}
    (h : PointerEquiv d₁ d₂) (ptr : JsonPointer) :
    (resolve d₁ ptr).map PointerQuotient.mk = (resolve d₂ ptr).map PointerQuotient.mk := by
  have hq : PointerQuotient.mk d₁ = PointerQuotient.mk d₂ := Quotient.sound h
  exact congrArg (fun q => PointerQuotient.resolve q ptr) hq

theorem pointerEquiv_congr_resolveStr_quot {d₁ d₂ : OrderedJson}
    (h : PointerEquiv d₁ d₂) (ptrStr : String) :
    (resolveStr d₁ ptrStr).map PointerQuotient.mk =
      (resolveStr d₂ ptrStr).map PointerQuotient.mk := by
  unfold resolveStr
  cases parse ptrStr with
  | error e => rfl
  | ok ptr =>
    simp only
    have hq := pointerEquiv_congr_resolve_quot h ptr
    cases h₁ : resolve d₁ ptr <;> cases h₂ : resolve d₂ ptr <;>
      rw [h₁, h₂] at hq <;> simp [Except.map] at hq ⊢
    · exact hq
    · exact hq

theorem pointerEquiv_congr_resolveUriFragment_quot {d₁ d₂ : OrderedJson}
    (h : PointerEquiv d₁ d₂) (frag : String) :
    (resolveUriFragment d₁ frag).map PointerQuotient.mk =
      (resolveUriFragment d₂ frag).map PointerQuotient.mk := by
  unfold resolveUriFragment
  cases parseUriFragment frag with
  | error e => rfl
  | ok ptr =>
    simp only
    have hq := pointerEquiv_congr_resolve_quot h ptr
    cases h₁ : resolve d₁ ptr <;> cases h₂ : resolve d₂ ptr <;>
      rw [h₁, h₂] at hq <;> simp [Except.map] at hq ⊢
    · exact hq
    · exact hq

theorem pointerEquiv_congr_resolveJsonString_quot {d₁ d₂ : OrderedJson}
    (h : PointerEquiv d₁ d₂) (jsonStr : String) :
    (resolveJsonString d₁ jsonStr).map PointerQuotient.mk =
      (resolveJsonString d₂ jsonStr).map PointerQuotient.mk := by
  unfold resolveJsonString
  cases parseJsonStringLiteral jsonStr with
  | error e => rfl
  | ok ptr =>
    simp only
    have hq := pointerEquiv_congr_resolve_quot h ptr
    cases h₁ : resolve d₁ ptr <;> cases h₂ : resolve d₂ ptr <;>
      rw [h₁, h₂] at hq <;> simp [Except.map] at hq ⊢
    · exact hq
    · exact hq

theorem documentBytesEquiv_iff_pointerEquiv_of_parse {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂) :
    DocumentBytesEquiv b₁ b₂ ↔ PointerEquiv d₁ d₂ := by
  unfold DocumentBytesEquiv PointerEquiv
  rw [← orderedJson_extEq_iff_pointerObsEq]
  exact (orderedJsonBytes_pointerObsEq_iff h₁ h₂).symm

theorem pointerQuotient_ofOrderedJsonBytes_eq_of_equiv {b₁ b₂ : ByteArray} {d₁ d₂ : OrderedJson}
    (h₁ : parseOrderedJsonBytes b₁ = .ok d₁)
    (h₂ : parseOrderedJsonBytes b₂ = .ok d₂)
    (heq : PointerEquiv d₁ d₂) :
    PointerQuotient.ofOrderedJsonBytes b₁ = PointerQuotient.ofOrderedJsonBytes b₂ := by
  unfold PointerQuotient.ofOrderedJsonBytes
  rw [h₁, h₂]
  simp only [Functor.map, Except.map, Except.ok.injEq]
  exact Quotient.sound heq

theorem documentBytesEquiv_congr_withPointerBytes {b₁ b₂ : ByteArray}
    (h : DocumentBytesEquiv b₁ b₂) (ptrBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithPointerBytes b₁ ptrBytes)
      (resolveOrderedJsonBytesWithPointerBytes b₂ ptrBytes) := by
  unfold resolveOrderedJsonBytesWithPointerBytes
  cases parseBytes ptrBytes with
  | error e => simp [Bind.bind, Except.bind, DocumentObsEq]
  | ok ptr => exact h ptr

theorem documentBytesEquiv_congr_withUriFragmentBytes {b₁ b₂ : ByteArray}
    (h : DocumentBytesEquiv b₁ b₂) (fragBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithUriFragmentBytes b₁ fragBytes)
      (resolveOrderedJsonBytesWithUriFragmentBytes b₂ fragBytes) := by
  unfold resolveOrderedJsonBytesWithUriFragmentBytes
  cases parseUriFragmentBytes fragBytes with
  | error e => simp [Bind.bind, Except.bind, DocumentObsEq]
  | ok ptr => exact h ptr

theorem documentBytesEquiv_congr_withJsonStringBytes {b₁ b₂ : ByteArray}
    (h : DocumentBytesEquiv b₁ b₂) (jsonStrBytes : ByteArray) :
    DocumentObsEq
      (resolveOrderedJsonBytesWithJsonStringBytes b₁ jsonStrBytes)
      (resolveOrderedJsonBytesWithJsonStringBytes b₂ jsonStrBytes) := by
  unfold resolveOrderedJsonBytesWithJsonStringBytes
  cases parseJsonStringBytes jsonStrBytes with
  | error e => simp [Bind.bind, Except.bind, DocumentObsEq]
  | ok ptr => exact h ptr

/-! ## §2 Substantive `iff`-equality on `CanonicalOrderedJson` -/

private theorem filter_empty_of_forall_ne {V : Type} (ms : List (String × V)) (k : String)
    (hne : ∀ p ∈ ms, p.1 ≠ k) :
    ms.filter (fun p => p.1 == k) = [] := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.1 ≠ k := hne x List.mem_cons_self
    have hxs : ∀ p ∈ xs, p.1 ≠ k := fun p hp => hne p (List.mem_cons_of_mem x hp)
    simp only [List.filter, beq_false_of_ne hx, ih hxs]

private theorem lookupMembers_head_of_strictlySorted {V : Type}
    {k : String} {v : V} {tail : List (String × V)}
    (hs : StrictlySorted (((k, v) :: tail).map Prod.fst)) :
    lookupMembers ((k, v) :: tail) k = .unique v := by
  cases hs with
  | cons hlt _ =>
    have hne : ∀ p ∈ tail, p.1 ≠ k := by
      intro p hp heq
      have hmem : p.1 ∈ tail.map Prod.fst := List.mem_map_of_mem hp
      have hlt' : k < p.1 := hlt p.1 hmem
      rw [heq] at hlt'
      exact Std.lt_irrefl hlt'
    unfold lookupMembers
    simp only [List.filter, beq_self_eq_true, filter_empty_of_forall_ne tail k hne]

private theorem lookupMembers_cons_ne {V : Type} (k₀ : String) (v₀ : V)
    (tail : List (String × V)) {k : String} (hne : k₀ ≠ k) :
    lookupMembers ((k₀, v₀) :: tail) k = lookupMembers tail k := by
  unfold lookupMembers
  simp only [List.filter, beq_false_of_ne hne]

private theorem mem_keys_of_lookupMembers_unique {V : Type}
    {ms : List (String × V)} {k : String} {v : V}
    (h : lookupMembers ms k = .unique v) :
    k ∈ ms.map Prod.fst := by
  unfold lookupMembers at h
  cases hf : ms.filter (fun p => p.1 == k) with
  | nil => rw [hf] at h; cases h
  | cons x xs =>
    cases xs with
    | nil =>
      have hx : x ∈ ms.filter (fun p => p.1 == k) := by rw [hf]; exact List.mem_cons_self
      have hmem := (List.mem_filter.mp hx).1
      have hkey : x.1 = k := beq_iff_eq.mp (List.mem_filter.mp hx).2
      rw [← hkey]
      exact List.mem_map_of_mem hmem
    | cons _ _ => rw [hf] at h; cases h

private theorem strictlySorted_members_eq {V : Type}
    (ms₁ ms₂ : List (String × V))
    (hs₁ : StrictlySorted (ms₁.map Prod.fst))
    (hs₂ : StrictlySorted (ms₂.map Prod.fst))
    (hmiss : ∀ k, lookupMembers ms₁ k = .missing ↔ lookupMembers ms₂ k = .missing)
    (hdup : ∀ k c, lookupMembers ms₁ k = .duplicate c ↔ lookupMembers ms₂ k = .duplicate c)
    (hval : ∀ k v₁ v₂, lookupMembers ms₁ k = .unique v₁ → lookupMembers ms₂ k = .unique v₂ → v₁ = v₂) :
    ms₁ = ms₂ := by
  induction ms₁ generalizing ms₂ with
  | nil =>
    cases ms₂ with
    | nil => rfl
    | cons p₂ t₂ =>
      rcases p₂ with ⟨k₂, v₂⟩
      have hl₂ := lookupMembers_head_of_strictlySorted hs₂
      have hl₁ : lookupMembers ([] : List (String × V)) k₂ = .missing := rfl
      have hm₂ := (hmiss k₂).mp hl₁
      rw [hl₂] at hm₂
      cases hm₂
  | cons p₁ t₁ ih =>
    rcases p₁ with ⟨k₁, v₁⟩
    cases ms₂ with
    | nil =>
      have hl₁ := lookupMembers_head_of_strictlySorted hs₁
      have hl₂ : lookupMembers ([] : List (String × V)) k₁ = .missing := rfl
      have hm₁ := (hmiss k₁).mpr hl₂
      rw [hl₁] at hm₁
      cases hm₁
    | cons p₂ t₂ =>
      rcases p₂ with ⟨k₂, v₂⟩
      have hl₁ := lookupMembers_head_of_strictlySorted hs₁
      have hl₂ := lookupMembers_head_of_strictlySorted hs₂
      -- `k₁` must appear in `(k₂, v₂) :: t₂`
      have hk₁_mem : k₁ ∈ ((k₂, v₂) :: t₂).map Prod.fst := by
        cases h₂ : lookupMembers ((k₂, v₂) :: t₂) k₁ with
        | missing =>
          have := (hmiss k₁).mpr h₂; rw [hl₁] at this; cases this
        | duplicate c =>
          have := (hdup k₁ c).mpr h₂; rw [hl₁] at this; cases this
        | unique w => exact mem_keys_of_lookupMembers_unique h₂
      -- `k₂` must appear in `(k₁, v₁) :: t₁`
      have hk₂_mem : k₂ ∈ ((k₁, v₁) :: t₁).map Prod.fst := by
        cases h₁ : lookupMembers ((k₁, v₁) :: t₁) k₂ with
        | missing =>
          have := (hmiss k₂).mp h₁; rw [hl₂] at this; cases this
        | duplicate c =>
          have := (hdup k₂ c).mp h₁; rw [hl₂] at this; cases this
        | unique w => exact mem_keys_of_lookupMembers_unique h₁
      cases hs₁ with
      | cons hlt₁ htail₁ =>
        cases hs₂ with
        | cons hlt₂ htail₂ =>
          have hk_eq : k₁ = k₂ := by
            by_cases heq : k₁ = k₂
            · exact heq
            · simp only [List.map_cons, List.mem_cons] at hk₁_mem hk₂_mem
              have h12 : k₂ < k₁ := by
                rcases hk₁_mem with h' | h'
                · exact absurd h' heq
                · exact hlt₂ k₁ h'
              have h21 : k₁ < k₂ := by
                rcases hk₂_mem with h' | h'
                · exact absurd h'.symm heq
                · exact hlt₁ k₂ h'
              exact False.elim (Std.lt_irrefl (Trans.trans h12 h21))
          subst hk_eq
          have hv_eq : v₁ = v₂ := hval k₁ v₁ v₂ hl₁ hl₂
          subst hv_eq
          have htail_eq : t₁ = t₂ := by
            apply ih t₂ htail₁ htail₂
            · intro k
              by_cases hk : k = k₁
              · subst hk
                have hne₁ : ∀ p ∈ t₁, p.1 ≠ k := fun p hp h' =>
                  Std.lt_irrefl (h' ▸ hlt₁ p.1 (List.mem_map_of_mem hp))
                have hne₂ : ∀ p ∈ t₂, p.1 ≠ k := fun p hp h' =>
                  Std.lt_irrefl (h' ▸ hlt₂ p.1 (List.mem_map_of_mem hp))
                simp [lookupMembers, filter_empty_of_forall_ne t₁ k hne₁,
                  filter_empty_of_forall_ne t₂ k hne₂]
              · rw [← lookupMembers_cons_ne k₁ v₁ t₁ (Ne.symm hk),
                    ← lookupMembers_cons_ne k₁ v₁ t₂ (Ne.symm hk)]
                exact hmiss k
            · intro k c
              by_cases hk : k = k₁
              · subst hk
                have hne₁ : ∀ p ∈ t₁, p.1 ≠ k := fun p hp h' =>
                  Std.lt_irrefl (h' ▸ hlt₁ p.1 (List.mem_map_of_mem hp))
                have hne₂ : ∀ p ∈ t₂, p.1 ≠ k := fun p hp h' =>
                  Std.lt_irrefl (h' ▸ hlt₂ p.1 (List.mem_map_of_mem hp))
                simp [lookupMembers, filter_empty_of_forall_ne t₁ k hne₁,
                  filter_empty_of_forall_ne t₂ k hne₂]
              · rw [← lookupMembers_cons_ne k₁ v₁ t₁ (Ne.symm hk),
                    ← lookupMembers_cons_ne k₁ v₁ t₂ (Ne.symm hk)]
                exact hdup k c
            · intro k u₁ u₂ hu₁ hu₂
              by_cases hk : k = k₁
              · subst hk
                have hne₁ : ∀ p ∈ t₁, p.1 ≠ k := fun p hp h' =>
                  Std.lt_irrefl (h' ▸ hlt₁ p.1 (List.mem_map_of_mem hp))
                simp [lookupMembers, filter_empty_of_forall_ne t₁ k hne₁] at hu₁
              · rw [← lookupMembers_cons_ne k₁ v₁ t₁ (Ne.symm hk)] at hu₁
                rw [← lookupMembers_cons_ne k₁ v₁ t₂ (Ne.symm hk)] at hu₂
                exact hval k u₁ u₂ hu₁ hu₂
          subst htail_eq
          rfl

private theorem list_eq_of_length_getElem {α : Type} {xs ys : List α}
    (hlen : xs.length = ys.length)
    (helem : ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), xs[i] = ys[i]) :
    xs = ys := by
  exact List.ext_getElem hlen fun i hx hy => helem i hx hy

theorem orderedJson_extEq_eq_of_isCanonical :
    ∀ {d₁ d₂ : OrderedJson},
      OrderedJson.ExtEq d₁ d₂ → d₁.IsCanonical → d₂.IsCanonical → d₁ = d₂
  | _, _, .null, _, _ => rfl
  | _, _, .bool _, _, _ => rfl
  | _, _, .number _, _, _ => rfl
  | _, _, .str _, _, _ => rfl
  | .array xs, .array ys, .array hlen helem, hc₁, hc₂ => by
    congr 1
    refine list_eq_of_length_getElem hlen fun i hx hy => ?_
    have _ : sizeOf xs[i] < 1 + sizeOf xs := by
      have h1 : sizeOf xs[i] < sizeOf xs := List.sizeOf_lt_of_mem (List.getElem_mem hx)
      omega
    exact orderedJson_extEq_eq_of_isCanonical (helem i hx hy)
      (hc₁.of_array xs[i] (List.getElem_mem hx))
      (hc₂.of_array ys[i] (List.getElem_mem hy))
  | .object ms₁, .object ms₂, .object hmiss hdup huniq, hc₁, hc₂ => by
    congr 1
    refine strictlySorted_members_eq ms₁ ms₂ hc₁.of_object_keys hc₂.of_object_keys hmiss hdup ?_
    intro k v₁ v₂ hl₁ hl₂
    have hmem₁ : (k, v₁) ∈ ms₁ := by
      unfold lookupMembers at hl₁
      cases hf : ms₁.filter (fun p => p.1 == k) with
      | nil => rw [hf] at hl₁; cases hl₁
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hf] at hl₁; cases hl₁
          have hx : x ∈ ms₁.filter (fun p => p.1 == k) := by rw [hf]; exact List.mem_cons_self
          have hm := (List.mem_filter.mp hx).1
          have hk : x.1 = k := beq_iff_eq.mp (List.mem_filter.mp hx).2
          rcases x with ⟨xk, xv⟩; simp only at hk; subst hk; exact hm
        | cons _ _ => rw [hf] at hl₁; cases hl₁
    have hmem₂ : (k, v₂) ∈ ms₂ := by
      unfold lookupMembers at hl₂
      cases hf : ms₂.filter (fun p => p.1 == k) with
      | nil => rw [hf] at hl₂; cases hl₂
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hf] at hl₂; cases hl₂
          have hx : x ∈ ms₂.filter (fun p => p.1 == k) := by rw [hf]; exact List.mem_cons_self
          have hm := (List.mem_filter.mp hx).1
          have hk : x.1 = k := beq_iff_eq.mp (List.mem_filter.mp hx).2
          rcases x with ⟨xk, xv⟩; simp only at hk; subst hk; exact hm
        | cons _ _ => rw [hf] at hl₂; cases hl₂
    have _ : sizeOf v₁ < 1 + sizeOf ms₁ := by
      have h1 := List.sizeOf_lt_of_mem hmem₁
      simp at h1
      omega
    exact orderedJson_extEq_eq_of_isCanonical (huniq k v₁ v₂ hl₁ hl₂)
      (hc₁.of_object_vals (k, v₁) hmem₁)
      (hc₂.of_object_vals (k, v₂) hmem₂)
termination_by d₁ _ _ _ _ => sizeOf d₁

theorem orderedJson_pointerEquiv_iff_eq_of_isCanonical {d₁ d₂ : OrderedJson}
    (hc₁ : d₁.IsCanonical) (hc₂ : d₂.IsCanonical) :
    PointerEquiv d₁ d₂ ↔ d₁ = d₂ := by
  constructor
  · intro h
    exact orderedJson_extEq_eq_of_isCanonical (orderedJson_pointerObsEq_imp_extEq h) hc₁ hc₂
  · intro h
    subst h
    exact PointerEquiv.equivalence.refl d₁

theorem canonicalOrderedJson_pointerEquiv_iff_eq (x y : CanonicalOrderedJson) :
    PointerEquiv x.val y.val ↔ x = y := by
  constructor
  · intro h
    exact Subtype.ext ((orderedJson_pointerEquiv_iff_eq_of_isCanonical x.property y.property).mp h)
  · intro h
    subst h
    exact PointerEquiv.equivalence.refl x.val

theorem canonicalOrderedJson_quotient_injective (x y : CanonicalOrderedJson) :
    PointerQuotient.mk x.val = PointerQuotient.mk y.val ↔ x = y := by
  rw [pointerQuotient_mk_eq_iff, canonicalOrderedJson_pointerEquiv_iff_eq]

/-! ## §3 Concrete `ExtensionalJsonCarrier` instance for `CanonicalOrderedJson` -/

private theorem attachCanonicalList_map_val (xs : List OrderedJson)
    (h : ∀ x ∈ xs, x.IsCanonical) :
    (attachCanonicalList xs h).map Subtype.val = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [attachCanonicalList, ih]

private theorem attachCanonicalMembers_map_val (ms : List (String × OrderedJson))
    (h : ∀ p ∈ ms, p.2.IsCanonical) :
    (attachCanonicalMembers ms h).map (fun p => (p.1, p.2.val)) = ms := by
  induction ms with
  | nil => rfl
  | cons p ms ih =>
    rcases p with ⟨k, v⟩
    simp [attachCanonicalMembers, ih]

private theorem attachCanonicalMembers_lookup_map
    (ms : List (String × OrderedJson)) (h : ∀ p ∈ ms, p.2.IsCanonical) (k : String) :
    (match lookupMembers (attachCanonicalMembers ms h) k with
      | .missing => ObjectLookup.missing
      | .duplicate c => ObjectLookup.duplicate c
      | .unique u => ObjectLookup.unique u.val) =
    lookupMembers ms k := by
  have hfilt :
      ((attachCanonicalMembers ms h).filter (fun p => p.1 == k)).map (fun p => (p.1, p.2.val)) =
        ms.filter (fun p => p.1 == k) := by
    induction ms with
    | nil => rfl
    | cons p ms ih =>
      rcases p with ⟨k₀, v₀⟩
      simp only [attachCanonicalMembers, List.filter]
      by_cases hkq : (k₀ == k) = true
      · simp [hkq, ih]
      · simp [hkq, ih]
  unfold lookupMembers
  rw [← hfilt]
  cases (attachCanonicalMembers ms h).filter (fun p => p.1 == k) with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t' => simp

/-- Concrete `ExtensionalJsonCarrier` instance for `CanonicalOrderedJson`. -/
noncomputable def canonicalOrderedJsonCarrier :
    ExtensionalJsonCarrier CanonicalOrderedJson OrderedScalar where
  scalarObs x := x.val.scalarObs
  depth x := sizeOf x.val
  depth_array_elem := by
    intro v elems i hi hv
    rcases v with ⟨d, hd⟩
    cases d with
    | null | bool _ | number _ | str _ | object _ =>
      simp [JsonPointerView.view] at hv
    | array xs =>
      simp only [JsonPointerView.view, ValueView.array.injEq] at hv
      subst hv
      have hmem : (attachCanonicalList xs hd.of_array)[i] ∈ attachCanonicalList xs hd.of_array :=
        List.getElem_mem (by simpa using hi)
      have hmem_map :
          ((attachCanonicalList xs hd.of_array)[i]).val ∈
            (attachCanonicalList xs hd.of_array).map Subtype.val :=
        List.mem_map_of_mem hmem
      have hmem_val : ((attachCanonicalList xs hd.of_array)[i]).val ∈ xs := by
        rw [attachCanonicalList_map_val] at hmem_map
        exact hmem_map
      have hlt := List.sizeOf_lt_of_mem hmem_val
      simp only [List.getElem_toArray]
      simp [OrderedJson.array.sizeOf_spec]
      omega
  depth_object_unique := by
    intro v child ms k hv hl
    rcases v with ⟨d, hd⟩
    cases d with
    | null | bool _ | number _ | str _ | array _ =>
      simp [JsonPointerView.view] at hv
    | object rawMs =>
      simp only [JsonPointerView.view, ValueView.object.injEq] at hv
      subst hv
      have hlook := attachCanonicalMembers_lookup_map rawMs hd.of_object_vals k
      rw [hl] at hlook
      have hmem : (k, child.val) ∈ rawMs := by
        have hl' := hlook.symm
        unfold lookupMembers at hl'
        cases hf : rawMs.filter (fun p => p.1 == k) with
        | nil => rw [hf] at hl'; cases hl'
        | cons x xs =>
          cases xs with
          | nil =>
            rw [hf] at hl'
            have hxv : x.2 = child.val := ObjectLookup.unique.inj hl'
            have hx : x ∈ rawMs.filter (fun p => p.1 == k) := by rw [hf]; exact List.mem_cons_self
            have hm := (List.mem_filter.mp hx).1
            have hk : x.1 = k := beq_iff_eq.mp (List.mem_filter.mp hx).2
            rcases x with ⟨xk, xv⟩
            simp only at hk hxv
            subst hk; subst hxv
            exact hm
          | cons _ _ => rw [hf] at hl'; cases hl'
      have hlt := List.sizeOf_lt_of_mem hmem
      simp [OrderedJson.object.sizeOf_spec] at hlt ⊢
      omega
  ext_scalar := by
    intro v₁ v₂ hv₁ hv₂ hs
    rcases v₁ with ⟨d₁, hd₁⟩; rcases v₂ with ⟨d₂, hd₂⟩
    cases d₁ <;> cases d₂ <;> simp [JsonPointerView.view, OrderedJson.scalarObs] at hv₁ hv₂ hs
    · rfl
    · subst hs; rfl
    · subst hs; rfl
    · subst hs; rfl
  ext_array := by
    intro v₁ v₂ xs ys hv₁ hv₂ hlen helem
    rcases v₁ with ⟨d₁, hd₁⟩; rcases v₂ with ⟨d₂, hd₂⟩
    cases d₁ <;> cases d₂ <;> simp [JsonPointerView.view] at hv₁ hv₂
    subst hv₁; subst hv₂
    have hxs_eq : attachCanonicalList _ hd₁.of_array = attachCanonicalList _ hd₂.of_array := by
      refine List.ext_getElem (by simpa using hlen) fun i hx hy => ?_
      have hi := helem i (by simpa using hx) (by simpa using hy)
      simpa [List.getElem_toArray] using hi
    apply Subtype.ext
    simp only
    congr 1
    rw [← attachCanonicalList_map_val _ hd₁.of_array,
        ← attachCanonicalList_map_val _ hd₂.of_array, hxs_eq]
  ext_object := by
    intro v₁ v₂ ms₁ ms₂ hv₁ hv₂ hlook
    rcases v₁ with ⟨d₁, hd₁⟩; rcases v₂ with ⟨d₂, hd₂⟩
    cases d₁ <;> cases d₂ <;> simp [JsonPointerView.view] at hv₁ hv₂
    subst hv₁; subst hv₂
    rename_i raw₁ raw₂
    have hraw_look : ∀ k, lookupMembers raw₁ k = lookupMembers raw₂ k := by
      intro k
      rw [← attachCanonicalMembers_lookup_map raw₁ hd₁.of_object_vals k,
          ← attachCanonicalMembers_lookup_map raw₂ hd₂.of_object_vals k, hlook k]
    apply Subtype.ext
    simp only
    congr 1
    refine strictlySorted_members_eq raw₁ raw₂ hd₁.of_object_keys hd₂.of_object_keys
      (fun k => by rw [hraw_look k])
      (fun k c => by rw [hraw_look k])
      (fun k u₁ u₂ h1 h2 => by rw [hraw_look k] at h1; rw [h1] at h2; exact ObjectLookup.unique.inj h2)

theorem canonicalOrderedJson_carrier_iff_eq (x y : CanonicalOrderedJson) :
    CarrierPointerEquiv canonicalOrderedJsonCarrier x y ↔ x = y := by
  constructor
  · exact carrier_extensional_of_pointerObsEq canonicalOrderedJsonCarrier
  · intro h; subst h; exact (CarrierPointerEquiv.equivalence canonicalOrderedJsonCarrier).refl x

/-! ## §4 Non-triviality and boundary counterexamples -/

/-- Empty-pointer (`JsonPointer.root`) observation alone does NOT determine containers:
`{"a": 1}` and `{"b": 2}` have identical root observations `(.object, none)` yet are
NOT `PointerEquiv`. -/
theorem root_obs_does_not_determine_containers :
    let d₁ : OrderedJson := .object [("a", .number "1")]
    let d₂ : OrderedJson := .object [("b", .number "2")]
    ObsResultEq (resolve d₁ JsonPointer.root) (resolve d₂ JsonPointer.root) ∧
    ¬ PointerEquiv d₁ d₂ := by
  refine ⟨⟨rfl, rfl⟩, fun h => ?_⟩
  have ha := h (JsonPointer.ofTokens ["a"])
  simp [resolve, JsonPointer.ofTokens, resolveAux, resolveStep, JsonPointerView.view,
    lookupMembers, Bind.bind, Except.bind, ObsResultEq] at ha

/-- Array vs. object numeric-label ambiguity: `["a", "b"]` and `{"0": "a", "1": "b"}`
agree on tokens `"0"` and `"1"`, yet are NOT `PointerEquiv` (they differ on `kind`,
the `"-"` token, `"01"`, and `"2"`). -/
theorem array_vs_object_numeric_keys_distinct :
    let arrDoc : OrderedJson := .array [.str "a", .str "b"]
    let objDoc : OrderedJson := .object [("0", .str "a"), ("1", .str "b")]
    ObsResultEq (resolve arrDoc (JsonPointer.ofTokens ["0"]))
      (resolve objDoc (JsonPointer.ofTokens ["0"])) ∧
    ObsResultEq (resolve arrDoc (JsonPointer.ofTokens ["1"]))
      (resolve objDoc (JsonPointer.ofTokens ["1"])) ∧
    resolve arrDoc (JsonPointer.ofTokens ["-"]) = .error (.afterLastArrayElement 0) ∧
    resolve objDoc (JsonPointer.ofTokens ["-"]) = .error (.missingMember 0 "-") ∧
    resolve arrDoc (JsonPointer.ofTokens ["01"]) =
      .error (.invalidArrayIndex 0 "01" .leadingZero) ∧
    resolve objDoc (JsonPointer.ofTokens ["01"]) = .error (.missingMember 0 "01") ∧
    ¬ PointerEquiv arrDoc objDoc := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, fun h => ?_⟩
  have hr := (h JsonPointer.root).1
  simp [kind, JsonPointerView.view, ValueView.kind] at hr

/-- Duplicate-free objects without canonical key order do NOT collapse `PointerEquiv` to
literal equality: `{"a": 1, "b": 2}` and `{"b": 2, "a": 1}` are both duplicate-free and
`PointerEquiv`, yet distinct. -/
theorem dupFree_keyOrder_counterexample :
    let d₁ : OrderedJson := .object [("a", .number "1"), ("b", .number "2")]
    let d₂ : OrderedJson := .object [("b", .number "2"), ("a", .number "1")]
    d₁ ≠ d₂ ∧ PointerEquiv d₁ d₂ := by
  refine ⟨(by intro h; simp at h), orderedJson_extEq_imp_pointerObsEq ?_⟩
  refine .object ?_ ?_ ?_
  · intro k
    by_cases h1 : k = "a"
    · subst h1; simp [lookupMembers]
    · by_cases h2 : k = "b"
      · subst h2; simp [lookupMembers]
      · simp [lookupMembers, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)]
  · intro k c
    by_cases h1 : k = "a"
    · subst h1; simp [lookupMembers]
    · by_cases h2 : k = "b"
      · subst h2; simp [lookupMembers]
      · simp [lookupMembers, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)]
  · intro k v₁ v₂ hl₁ hl₂
    by_cases h1 : k = "a"
    · subst h1
      have hne : ("b" == "a") = false := rfl
      simp only [lookupMembers, List.filter, beq_self_eq_true, hne] at hl₁ hl₂
      cases hl₁; cases hl₂; exact .number "1"
    · by_cases h2 : k = "b"
      · subst h2
        have hne : ("a" == "b") = false := rfl
        simp only [lookupMembers, List.filter, beq_self_eq_true, hne] at hl₁ hl₂
        cases hl₁; cases hl₂; exact .number "2"
      · simp [lookupMembers, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)] at hl₁

/-- `Lean.Json` BST-shape counterexample: two `Lean.Json.obj` values built by inserting
`("a", 1)` and `("b", 2)` in opposite orders have identical `JsonPointerView.view` (same
sorted `toList`) and hence identical `resolve` results on every `JsonPointer`, yet are NOT
literally equal as `Lean.Json` terms because `Std.TreeMap.Raw` retains different BST roots. -/
theorem leanJson_treeShape_counterexample :
    let m₁ : Lean.Json := Lean.Json.obj <|
      Std.TreeMap.Raw.ofList [("a", Lean.Json.num 1), ("b", Lean.Json.num 2)] compare
    let m₂ : Lean.Json := Lean.Json.obj <|
      Std.TreeMap.Raw.ofList [("b", Lean.Json.num 2), ("a", Lean.Json.num 1)] compare
    m₁ ≠ m₂ ∧
    JsonPointerView.view m₁ = JsonPointerView.view m₂ ∧
    ∀ ptr : JsonPointer, ptr ≠ JsonPointer.root → resolve m₁ ptr = resolve m₂ ptr := by
  intro m₁ m₂
  have hview : JsonPointerView.view m₁ = JsonPointerView.view m₂ := rfl
  refine ⟨?_, hview, ?_⟩
  · intro h
    let rootKey : Lean.Json → Option String := fun
      | .obj ⟨⟨.inner _ k _ _ _⟩⟩ => some k
      | _ => none
    have hk := congrArg rootKey h
    have h1 : rootKey m₁ = some "a" := rfl
    have h2 : rootKey m₂ = some "b" := rfl
    rw [h1, h2] at hk
    exact absurd hk (by decide)
  · intro ptr hne
    rcases ptr with ⟨tokens⟩
    cases tokens with
    | nil => exact absurd rfl hne
    | cons tok rest =>
      simp only [resolve, resolveAux, resolveStep, hview]

end Silmaril.Proofs.Formats.JsonPointer.Equiv
