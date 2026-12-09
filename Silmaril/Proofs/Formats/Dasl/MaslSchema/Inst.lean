module

public import Silmaril.Formats.Dasl.MaslSchema.Defs
public import Silmaril.Formats.JsonSchema.Dasl.Thms

/-! How the MASL processor's tree views (`members`, `member`, `link?`, …) read the DASL instance
`inst` of the same tree. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Dasl.MaslSchema

open Silmaril.Formats Silmaril.Formats.Cbor.Drisl Silmaril.Formats.JsonSchema
open Silmaril.Formats.JsonSchema.Dasl Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.MaslSchema (inst)

/-- A member of a MASL object as a member of its instance. -/
abbrev conv (p : String × Masl.Value) : String × MaslSchema.Inst := (p.1, inst p.2)

theorem ofDrisl_inst (v : Masl.Value) : ofDrisl? v = some (inst v) := by
  have := ofDrisl_isSome v
  unfold inst
  cases h : ofDrisl? v <;> simp_all

theorem ofRaw_val (v : Masl.Value) :
    ofRaw? (X := Atom Masl.Cid) some (some ∘ drislScalar) v = some (inst v) :=
  ofDrisl_inst v

theorem ofRaw_obj : (e : RawSyn String Masl.Scalar .obj) →
    ofRaw? (X := Atom Masl.Cid) some (some ∘ drislScalar) e = some ((Masl.members e).map conv)
  | .objNil => rfl
  | .objCons k x t => by
    have ht := ofRaw_obj t
    simp only [ofRaw?, ofRaw_val x, Masl.members] at ht ⊢
    simp [ht]

theorem ofRaw_arr : (e : RawSyn String Masl.Scalar .arr) →
    ofRaw? (X := Atom Masl.Cid) some (some ∘ drislScalar) e = some ((Masl.items e).map inst)
  | .nil => rfl
  | .cons x t => by
    have ht := ofRaw_arr t
    simp only [ofRaw?, ofRaw_val x, Masl.items] at ht ⊢
    simp [ht]

theorem inst_map (e : RawSyn String Masl.Scalar .obj) :
    inst (.map e) = .object ((Masl.members e).map conv) := by
  have h := ofDrisl_inst (.map e)
  simp only [ofDrisl?, ofRaw?, ofRaw_obj e, Option.map_eq_map, Option.map_some] at h
  exact (Option.some.inj h).symm

theorem inst_list (e : RawSyn String Masl.Scalar .arr) :
    inst (.list e) = .array ((Masl.items e).map inst) := by
  have h := ofDrisl_inst (.list e)
  simp only [ofDrisl?, ofRaw?, ofRaw_arr e, Option.map_eq_map, Option.map_some] at h
  exact (Option.some.inj h).symm

theorem inst_scalar (s : Masl.Scalar) : inst (.scalar s) = drislScalar s := by
  have h := ofDrisl_inst (.scalar s)
  simp only [ofDrisl?, ofRaw?, Function.comp_apply] at h
  exact (Option.some.inj h).symm

theorem objectEntries_some {v : Masl.Value} {es : List (String × Masl.Value)}
    (h : Masl.objectEntries v = some es) : inst v = .object (es.map conv) := by
  match v, h with
  | .map e, h =>
    simp only [Masl.objectEntries, Option.some.injEq] at h
    subst h; exact inst_map e

theorem inst_object {v : Masl.Value} {ms : List (String × MaslSchema.Inst)}
    (h : inst v = .object ms) : ∃ es, Masl.objectEntries v = some es ∧ ms = es.map conv := by
  match v with
  | .map e =>
    rw [inst_map] at h
    exact ⟨_, rfl, (Inst.object.inj h).symm⟩
  | .list e => rw [inst_list] at h; cases h
  | .scalar s =>
    rw [inst_scalar] at h
    rcases s with (_ | _ | _ | _ | _) | _ <;> cases h

theorem objectEntries_none {v : Masl.Value} (h : Masl.objectEntries v = none) :
    ∀ ms, inst v ≠ .object ms := by
  intro ms hv
  obtain ⟨es, he, _⟩ := inst_object hv
  rw [h] at he; cases he

theorem link?_iff {x : Masl.Value} {c : Masl.Cid} :
    Masl.link? x = some c ↔ inst x = .leaf (.link c) := by
  match x with
  | .map e => simp [Masl.link?, inst_map]
  | .list e => simp [Masl.link?, inst_list]
  | .scalar s =>
    rw [inst_scalar]
    rcases s with (_ | _ | _ | _ | _) | _ <;> simp [Masl.link?, drislScalar]

theorem string?_iff {x : Masl.Value} {s : String} :
    Masl.string? x = some s ↔ inst x = .string s := by
  match x with
  | .map e => simp [Masl.string?, inst_map]
  | .list e => simp [Masl.string?, inst_list]
  | .scalar s =>
    rw [inst_scalar]
    rcases s with (_ | _ | _ | _ | _) | _ <;> simp [Masl.string?, drislScalar]

theorem link?_isSome {x : Masl.Value} :
    (Masl.link? x).isSome = true ↔ ∃ c, inst x = .leaf (.link c) := by
  simp [Option.isSome_iff_exists, link?_iff]

theorem string?_isSome {x : Masl.Value} :
    (Masl.string? x).isSome = true ↔ ∃ s, inst x = .string s := by
  simp [Option.isSome_iff_exists, string?_iff]

theorem arrayValues_iff {x : Masl.Value} {ys : List MaslSchema.Inst} :
    inst x = .array ys ↔ ∃ vs, Masl.arrayValues x = some vs ∧ ys = vs.map inst := by
  match x with
  | .map e => simp [Masl.arrayValues, inst_map]
  | .list e =>
    simp only [inst_list, Inst.array.injEq, Masl.arrayValues, Option.some.injEq,
      exists_eq_left']
    exact eq_comm
  | .scalar s =>
    rw [inst_scalar]
    rcases s with (_ | _ | _ | _ | _) | _ <;> simp [Masl.arrayValues, drislScalar]

theorem arrayValues_none {x : Masl.Value} (h : Masl.arrayValues x = none) :
    ∀ ys, inst x ≠ .array ys := by
  intro ys hx
  obtain ⟨vs, hv, _⟩ := arrayValues_iff.mp hx
  rw [h] at hv; cases hv

/-! ## Unique names -/

theorem wellFormed_members : (e : RawSyn String Masl.Scalar .obj) →
    Masl.wellFormed? e = true → ∀ p ∈ Masl.members e, Masl.wellFormed? p.2 = true
  | .objNil, _ => by simp [Masl.members]
  | .objCons k x t, h => by
    simp only [Masl.wellFormed?, Bool.and_eq_true] at h
    intro p hp
    simp only [Masl.members, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact wellFormed_members t h.2 p hp

theorem wellFormed_map {e : RawSyn String Masl.Scalar .obj}
    (h : Masl.wellFormed? (.map e) = true) :
    Masl.distinct ((Masl.members e).map Prod.fst) = true ∧
      ∀ p ∈ Masl.members e, Masl.wellFormed? p.2 = true := by
  simp only [Masl.wellFormed?, Bool.and_eq_true] at h
  exact ⟨h.1, wellFormed_members e h.2⟩

theorem wellFormed_entries {v : Masl.Value} {es : List (String × Masl.Value)}
    (wf : Masl.wellFormed? v = true) (h : Masl.objectEntries v = some es) :
    Masl.distinct (es.map Prod.fst) = true ∧ ∀ p ∈ es, Masl.wellFormed? p.2 = true := by
  match v, h with
  | .map e, h =>
    simp only [Masl.objectEntries, Option.some.injEq] at h
    subst h; exact wellFormed_map wf

theorem lookup_conv (es : List (String × Masl.Value)) (k : String) :
    Inst.lookup (es.map conv) k = (Masl.member es k).map inst ∨
      ¬ Masl.distinct (es.map Prod.fst) = true := by
  induction es with
  | nil => left; rfl
  | cons e es ih =>
    by_cases hd : Masl.distinct ((e :: es).map Prod.fst) = true
    · left
      simp only [List.map_cons, Masl.distinct, Bool.and_eq_true, Bool.not_eq_true'] at hd
      simp at hd
      rcases ih with ih | ih
      · by_cases hk : e.1 = k
        · subst hk
          have hnil : es.filter (fun entry => entry.1 == e.1) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a ha heq
            have : a.1 = e.1 := by simpa using heq
            exact hd.1 a.2 (this ▸ ha)
          simp [Inst.lookup, Masl.member, hnil]
        · have hne : (e.1 == k) = false := by simpa using hk
          simp only [Inst.lookup, List.map_cons, List.find?_cons, conv, hne] at ih ⊢
          simp only [Masl.member, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
          simpa [Inst.lookup, Masl.member] using ih
      · exact absurd hd.2 ih
    · right; exact hd

theorem lookup_member {es : List (String × Masl.Value)}
    (hd : Masl.distinct (es.map Prod.fst) = true) (k : String) :
    Inst.lookup (es.map conv) k = (Masl.member es k).map inst :=
  (lookup_conv es k).resolve_right (not_not.mpr hd)

theorem lookup_mem {ms : List (String × MaslSchema.Inst)} {k : String} {y : MaslSchema.Inst}
    (h : Inst.lookup ms k = some y) : (k, y) ∈ ms := by
  simp only [Inst.lookup, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have := List.mem_of_find?_eq_some hp
  have hk := List.find?_some hp
  simp only [beq_iff_eq] at hk
  rw [← hk]; exact this

theorem lookup_of_mem {es : List (String × Masl.Value)}
    (hd : Masl.distinct (es.map Prod.fst) = true) {p : String × Masl.Value} (hp : p ∈ es) :
    Inst.lookup (es.map conv) p.1 = some (inst p.2) := by
  induction es with
  | nil => cases hp
  | cons e es ih =>
    simp only [List.map_cons, Masl.distinct, Bool.and_eq_true, Bool.not_eq_true'] at hd
    simp at hd
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [Inst.lookup]
    · have hne : e.1 ≠ p.1 := fun h => hd.1 p.2 (h ▸ hp)
      have : (e.1 == p.1) = false := by simpa using hne
      simp only [Inst.lookup, List.map_cons, List.find?_cons, conv, this] at ih ⊢
      exact ih hd.2 hp

theorem hasKey_conv (es : List (String × Masl.Value)) (k : String) :
    Inst.hasKey (es.map conv) k = es.any (·.1 == k) := by
  simp [Inst.hasKey, Function.comp_def]

end Silmaril.Proofs.Formats.Dasl.MaslSchema
