module

public import Silmaril.Formats.JsonPointer.Defs
public import Silmaril.Formats.JsonPointer.Obs
public import Silmaril.Formats.JsonPointer.Thms
public import Silmaril.Formats.JsonPointer.Tactic

/-!
# RFC 6901 observational equivalence, opt-in Setoid/Quotient API, and canonical subtype

Packages the equivalence relation induced by RFC 6901 JSON Pointer observations:
* `PointerEquiv` on `OrderedJson` (alias of `PointerObsEq`), `DocumentBytesEquiv` on
  raw UTF-8 JSON document bytes, and `CarrierPointerEquiv C` on any
  `ExtensionalJsonCarrier V S`.
* Opt-in `Setoid` constructors (`OrderedJson.pointerSetoid`, `DocumentBytes.pointerSetoid`,
  `Carrier.pointerSetoid`) and a scoped `Setoid OrderedJson` instance under
  `Silmaril.Formats.JsonPointer.ScopedSetoid` (no global `Setoid` instance).
* `PointerQuotient`: quotient of `OrderedJson` by `PointerEquiv` with constructors
  (`PointerQuotient.mk`, `PointerQuotient.ofOrderedJsonBytes`) and quotient-lifted
  accessors (`kind`, `scalarObs`, `resolveObs`, `resolve`, `resolveStr`,
  `resolveUriFragment`, `resolveJsonString`).
* `StrictlySorted`, `OrderedJson.IsCanonical`, and `CanonicalOrderedJson`: the subtype
  of `OrderedJson` whose object member lists have strictly increasing keys (both
  duplicate-free and canonically ordered), where `PointerEquiv` collapses to literal
  equality (`Silmaril.Formats.JsonPointer.Equiv.Thms`).
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer

universe u v

/-! ## Named RFC 6901 observational equivalence relations -/

/-- The equivalence relation on `OrderedJson` induced by RFC 6901 pointer observations:
two documents are `PointerEquiv` iff every `JsonPointer` yields the same error or
succeeds with the same `ValueKind` and `scalarObs`. -/
abbrev PointerEquiv (d₁ d₂ : OrderedJson) : Prop := PointerObsEq d₁ d₂

/-- The equivalence relation on an arbitrary `ExtensionalJsonCarrier V S` induced by
RFC 6901 pointer observations. -/
abbrev CarrierPointerEquiv {V : Type u} {S : Type v} [JsonPointerView V]
    (C : ExtensionalJsonCarrier V S) (v₁ v₂ : V) : Prop :=
  CarrierPointerObsEq C v₁ v₂

/-- The equivalence relation on raw UTF-8 JSON byte documents induced by
`resolveOrderedJsonBytes` across all RFC 6901 pointers. -/
def DocumentBytesEquiv (b₁ b₂ : ByteArray) : Prop :=
  ∀ ptr : JsonPointer, DocumentObsEq (resolveOrderedJsonBytes b₁ ptr) (resolveOrderedJsonBytes b₂ ptr)

/-! ## Equivalence proofs -/

theorem ObsResultEq.refl (r : Except ResolveError OrderedJson) : ObsResultEq r r := by
  cases r <;> simp [ObsResultEq]

theorem ObsResultEq.symm {r₁ r₂ : Except ResolveError OrderedJson}
    (h : ObsResultEq r₁ r₂) : ObsResultEq r₂ r₁ := by
  cases r₁ <;> cases r₂ <;> simp [ObsResultEq] at h ⊢
  · exact h.symm
  · exact ⟨h.1.symm, h.2.symm⟩

theorem ObsResultEq.trans {r₁ r₂ r₃ : Except ResolveError OrderedJson}
    (h₁₂ : ObsResultEq r₁ r₂) (h₂₃ : ObsResultEq r₂ r₃) : ObsResultEq r₁ r₃ := by
  cases r₁ <;> cases r₂ <;> cases r₃ <;> simp [ObsResultEq] at h₁₂ h₂₃ ⊢
  · exact h₁₂.trans h₂₃
  · exact ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

theorem PointerEquiv.equivalence : Equivalence PointerEquiv :=
  ⟨fun d ptr => ObsResultEq.refl (resolve d ptr),
   fun h ptr => ObsResultEq.symm (h ptr),
   fun h₁₂ h₂₃ ptr => ObsResultEq.trans (h₁₂ ptr) (h₂₃ ptr)⟩

theorem DocumentObsEq.refl (r : Except DocumentError OrderedJson) : DocumentObsEq r r := by
  cases r <;> simp [DocumentObsEq]

theorem DocumentObsEq.symm {r₁ r₂ : Except DocumentError OrderedJson}
    (h : DocumentObsEq r₁ r₂) : DocumentObsEq r₂ r₁ := by
  cases r₁ <;> cases r₂ <;> simp [DocumentObsEq] at h ⊢
  · exact h.symm
  · exact ⟨h.1.symm, h.2.symm⟩

theorem DocumentObsEq.trans {r₁ r₂ r₃ : Except DocumentError OrderedJson}
    (h₁₂ : DocumentObsEq r₁ r₂) (h₂₃ : DocumentObsEq r₂ r₃) : DocumentObsEq r₁ r₃ := by
  cases r₁ <;> cases r₂ <;> cases r₃ <;> simp [DocumentObsEq] at h₁₂ h₂₃ ⊢
  · exact h₁₂.trans h₂₃
  · exact ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

theorem DocumentBytesEquiv.equivalence : Equivalence DocumentBytesEquiv :=
  ⟨fun b ptr => DocumentObsEq.refl (resolveOrderedJsonBytes b ptr),
   fun h ptr => DocumentObsEq.symm (h ptr),
   fun h₁₂ h₂₃ ptr => DocumentObsEq.trans (h₁₂ ptr) (h₂₃ ptr)⟩

theorem CarrierPointerEquiv.equivalence {V : Type u} {S : Type v} [JsonPointerView V]
    (C : ExtensionalJsonCarrier V S) : Equivalence (CarrierPointerEquiv C) :=
  ⟨fun v ptr => by cases resolve v ptr <;> simp [CarrierObsResultEq],
   fun {x y} h ptr => by
     have hp := h ptr
     cases hx : resolve x ptr <;> cases hy : resolve y ptr <;>
       rw [hx, hy] at hp <;> simp [CarrierObsResultEq] at hp ⊢
     · exact hp.symm
     · exact ⟨hp.1.symm, hp.2.symm⟩,
   fun {x y z} h₁₂ h₂₃ ptr => by
     have h1 := h₁₂ ptr; have h2 := h₂₃ ptr
     cases hx : resolve x ptr <;> cases hy : resolve y ptr <;> cases hz : resolve z ptr <;>
       rw [hx, hy] at h1 <;> rw [hy, hz] at h2 <;>
       simp [CarrierObsResultEq] at h1 h2 ⊢
     · exact h1.trans h2
     · exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩

/-! ## Opt-in `Setoid` constructors (no global `Setoid` instances) -/

/-- Explicit opt-in `Setoid` on `OrderedJson` induced by RFC 6901 pointer observations. -/
def OrderedJson.pointerSetoid : Setoid OrderedJson where
  r := PointerEquiv
  iseqv := PointerEquiv.equivalence

/-- Explicit opt-in `Setoid` on raw UTF-8 JSON document bytes induced by
`resolveOrderedJsonBytes`. -/
def DocumentBytes.pointerSetoid : Setoid ByteArray where
  r := DocumentBytesEquiv
  iseqv := DocumentBytesEquiv.equivalence

/-- Explicit opt-in `Setoid` on any `ExtensionalJsonCarrier V S`. -/
def Carrier.pointerSetoid {V : Type u} {S : Type v} [JsonPointerView V]
    (C : ExtensionalJsonCarrier V S) : Setoid V where
  r := CarrierPointerEquiv C
  iseqv := CarrierPointerEquiv.equivalence C

/-! Opt-in scoped `Setoid OrderedJson` instance (`open scoped Silmaril.Formats.JsonPointer.ScopedSetoid`).
Kept scoped to avoid conflicting with any other `Setoid OrderedJson` instance. -/
namespace ScopedSetoid

scoped instance : Setoid OrderedJson := OrderedJson.pointerSetoid

end ScopedSetoid

/-! ## Quotient type, constructors, and lifted accessors -/

/-- Quotient of `OrderedJson` by RFC 6901 pointer-observational equivalence (`PointerEquiv`). -/
abbrev PointerQuotient : Type := Quotient OrderedJson.pointerSetoid

namespace PointerQuotient

/-- Project an `OrderedJson` document into its RFC 6901 observational equivalence class. -/
def mk (d : OrderedJson) : PointerQuotient :=
  Quotient.mk OrderedJson.pointerSetoid d

/-- Observe the root `ValueKind` of a quotient document. -/
def kind (q : PointerQuotient) : ValueKind :=
  Quotient.lift (fun d => Silmaril.Formats.JsonPointer.kind d)
    (fun _ _ h => (h JsonPointer.root).1) q

/-- Observe the root scalar payload of a quotient document (`none` for containers). -/
def scalarObs (q : PointerQuotient) : Option OrderedScalar :=
  Quotient.lift OrderedJson.scalarObs
    (fun _ _ h => (h JsonPointer.root).2) q

/-- Observe the RFC 6901 outcome `(ValueKind, Option OrderedScalar)` or `ResolveError`
at `ptr` on a quotient document. -/
def resolveObs (q : PointerQuotient) (ptr : JsonPointer) :
    Except ResolveError (ValueKind × Option OrderedScalar) :=
  Quotient.lift
    (fun d => (Silmaril.Formats.JsonPointer.resolve d ptr).map fun v =>
      (Silmaril.Formats.JsonPointer.kind v, v.scalarObs))
    (fun d₁ d₂ h => by
      have hp := h ptr
      cases h₁ : Silmaril.Formats.JsonPointer.resolve d₁ ptr <;>
        cases h₂ : Silmaril.Formats.JsonPointer.resolve d₂ ptr <;>
        rw [h₁, h₂] at hp <;> simp [ObsResultEq, Except.map] at hp ⊢
      · exact hp
      · exact hp)
    q

private theorem resolve_child_equiv {d₁ d₂ v₁ v₂ : OrderedJson} {ptr : JsonPointer}
    (h : PointerEquiv d₁ d₂)
    (h₁ : Silmaril.Formats.JsonPointer.resolve d₁ ptr = .ok v₁)
    (h₂ : Silmaril.Formats.JsonPointer.resolve d₂ ptr = .ok v₂) :
    PointerEquiv v₁ v₂ := by
  intro q
  have hcat := h (ptr.append q)
  rw [resolve_append_cached h₁, resolve_append_cached h₂] at hcat
  have hsh₁ := resolveAux_shift q.tokens 0 ptr.tokens.length v₁
  have hsh₂ := resolveAux_shift q.tokens 0 ptr.tokens.length v₂
  simp only [Nat.zero_add] at hsh₁ hsh₂
  rw [hsh₁, hsh₂] at hcat
  cases hr₁ : resolveAux 0 v₁ q.tokens <;> cases hr₂ : resolveAux 0 v₂ q.tokens <;>
    rw [hr₁, hr₂] at hcat <;> simp [Except.mapError, ObsResultEq] at hcat ⊢
  · rename_i e₁ e₂
    unfold Silmaril.Formats.JsonPointer.resolve
    rw [hr₁, hr₂]
    cases e₁ <;> cases e₂ <;> simp [shiftResolveError] at hcat
    · rcases hcat with ⟨a, b⟩; subst a; subst b; rfl
    · rcases hcat with ⟨a, b⟩; subst a; subst b; rfl
    · rcases hcat with ⟨a, b, c⟩; subst a; subst b; subst c; rfl
    · rcases hcat with ⟨a, b, c⟩; subst a; subst b; subst c; rfl
    · subst hcat; rfl
    · rcases hcat with ⟨a, b, c⟩; subst a; subst b; subst c; rfl
  · unfold Silmaril.Formats.JsonPointer.resolve
    rw [hr₁, hr₂]
    exact hcat

/-- Resolve a `JsonPointer` directly on a `PointerQuotient`, returning the resulting
sub-document's `PointerQuotient` or the exact `ResolveError`. -/
def resolve (q : PointerQuotient) (ptr : JsonPointer) : Except ResolveError PointerQuotient :=
  Quotient.lift
    (fun d => (Silmaril.Formats.JsonPointer.resolve d ptr).map mk)
    (fun d₁ d₂ h => by
      have hp := h ptr
      cases h₁ : Silmaril.Formats.JsonPointer.resolve d₁ ptr <;>
        cases h₂ : Silmaril.Formats.JsonPointer.resolve d₂ ptr <;>
        rw [h₁, h₂] at hp <;> simp [ObsResultEq, Except.map] at hp ⊢
      · exact hp
      · exact Quotient.sound (resolve_child_equiv h h₁ h₂))
    q

/-- Parse and resolve a plain RFC 6901 pointer string on a `PointerQuotient`. -/
def resolveStr (q : PointerQuotient) (ptrStr : String) :
    Except DocumentError PointerQuotient :=
  match parse ptrStr with
  | .error e => .error (.invalidPointer e)
  | .ok ptr => liftResolve (q.resolve ptr)

/-- Parse and resolve an RFC 6901 §6 URI fragment on a `PointerQuotient`. -/
def resolveUriFragment (q : PointerQuotient) (frag : String) :
    Except DocumentError PointerQuotient :=
  match parseUriFragment frag with
  | .error e => .error (.invalidUriFragment e)
  | .ok ptr => liftResolve (q.resolve ptr)

/-- Parse and resolve an RFC 6901 §5 JSON string literal pointer on a `PointerQuotient`. -/
def resolveJsonString (q : PointerQuotient) (jsonStr : String) :
    Except DocumentError PointerQuotient :=
  match parseJsonStringLiteral jsonStr with
  | .error e => .error (.invalidJsonStringPointer e)
  | .ok ptr => liftResolve (q.resolve ptr)

/-- Parse raw UTF-8 JSON document bytes into a `PointerQuotient`. -/
def ofOrderedJsonBytes (docBytes : ByteArray) : Except DocumentError PointerQuotient :=
  mk <$> parseOrderedJsonBytes docBytes

end PointerQuotient

/-! ## Canonical `OrderedJson` subtype (strictly sorted, duplicate-free object keys) -/

/-- A list of keys is strictly increasing under `<` on `String` (simultaneously enforcing
canonical key order and duplicate-freedom). -/
inductive StrictlySorted : List String → Prop where
  | nil : StrictlySorted []
  | cons {k : String} {ks : List String}
      (hlt : ∀ k' ∈ ks, k < k')
      (htail : StrictlySorted ks) :
      StrictlySorted (k :: ks)

/-- An `OrderedJson` value is canonical iff every array element is canonical and every
object's member keys are `StrictlySorted` (both duplicate-free and in canonical `<` order)
with canonical member values. -/
inductive OrderedJson.IsCanonical : OrderedJson → Prop where
  | null : OrderedJson.IsCanonical .null
  | bool (b : Bool) : OrderedJson.IsCanonical (.bool b)
  | number (s : String) : OrderedJson.IsCanonical (.number s)
  | str (s : String) : OrderedJson.IsCanonical (.str s)
  | array {xs : List OrderedJson}
      (helems : ∀ x ∈ xs, OrderedJson.IsCanonical x) :
      OrderedJson.IsCanonical (.array xs)
  | object {ms : List (String × OrderedJson)}
      (hkeys : StrictlySorted (ms.map Prod.fst))
      (hvals : ∀ p ∈ ms, OrderedJson.IsCanonical p.2) :
      OrderedJson.IsCanonical (.object ms)

/-- Subtype of `OrderedJson` with strictly sorted, duplicate-free object keys.
On this subtype, RFC 6901 observational equivalence `PointerEquiv` coincides with
ordinary equality (`Silmaril.Formats.JsonPointer.Equiv.Thms`). -/
abbrev CanonicalOrderedJson : Type := { d : OrderedJson // d.IsCanonical }

theorem OrderedJson.IsCanonical.of_array {xs : List OrderedJson}
    (h : OrderedJson.IsCanonical (.array xs)) : ∀ x ∈ xs, OrderedJson.IsCanonical x := by
  cases h with | array helems => exact helems

theorem OrderedJson.IsCanonical.of_object_keys {ms : List (String × OrderedJson)}
    (h : OrderedJson.IsCanonical (.object ms)) : StrictlySorted (ms.map Prod.fst) := by
  cases h with | object hkeys _ => exact hkeys

theorem OrderedJson.IsCanonical.of_object_vals {ms : List (String × OrderedJson)}
    (h : OrderedJson.IsCanonical (.object ms)) : ∀ p ∈ ms, OrderedJson.IsCanonical p.2 := by
  cases h with | object _ hvals => exact hvals

/-- Attach canonicality witnesses to every element of a canonical array. -/
def attachCanonicalList :
    (xs : List OrderedJson) → (∀ x ∈ xs, x.IsCanonical) → List CanonicalOrderedJson
  | [], _ => []
  | x :: xs, h =>
    ⟨x, h x List.mem_cons_self⟩ ::
      attachCanonicalList xs (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Attach canonicality witnesses to every member value of a canonical object. -/
def attachCanonicalMembers :
    (ms : List (String × OrderedJson)) → (∀ p ∈ ms, p.2.IsCanonical) →
      List (String × CanonicalOrderedJson)
  | [], _ => []
  | (k, v) :: ms, h =>
    (k, ⟨v, h (k, v) List.mem_cons_self⟩) ::
      attachCanonicalMembers ms (fun p hp => h p (List.mem_cons_of_mem (k, v) hp))

/-- `JsonPointerView` for `CanonicalOrderedJson`, preserving canonicality on all children. -/
instance : JsonPointerView CanonicalOrderedJson where
  view x :=
    match x.val, x.property with
    | .null, _ | .bool _, _ | .number _, _ | .str _, _ => .scalar
    | .array xs, h => .array (attachCanonicalList xs h.of_array).toArray
    | .object ms, h => .object (attachCanonicalMembers ms h.of_object_vals)

end Silmaril.Formats.JsonPointer
