module

public import Silmaril.Prelude.CEnum.Flags
public import Silmaril.Prelude.CEnum.Reflection.Thms
import Silmaril.Proofs.Prelude.CEnum.Flags

/-! # Discriminant laws and code-preserving inclusions -/

@[expose] public section
namespace Silmaril.CEnum

universe u v w
variable {T : Type u} [CEnum T]

theorem decode_eq_some_iff (c : Code T) (t : Tag T) :
    decode c = some t ↔ encode t = c :=
  ⟨encode_decode, fun h => h ▸ decode_encode t⟩

theorem valid_iff (c : Code T) : Valid T c ↔ ∃ t : Tag T, encode t = c := by
  simp only [Valid, Option.isSome_iff_exists, decode_eq_some_iff]

theorem flatten_eq_iff (x y : T) : flatten x = flatten y ↔ project x = project y :=
  ⟨fun h => encode_injective h, fun h => congrArg encode h⟩

@[simp] theorem decode_flatten (x : T) : decode (flatten x) = some (project x) :=
  decode_encode _

@[simp] theorem ofClosed_toClosed (t : Tag T) : ofClosed (toClosed t) = t :=
  Option.get_of_eq_some _ (decode_encode t)

@[simp] theorem encode_ofClosed (c : Closed T) : encode (ofClosed c) = c.val :=
  encode_decode (Option.some_get c.property).symm

@[simp] theorem toClosed_ofClosed (c : Closed T) : toClosed (ofClosed c) = c :=
  Subtype.ext (encode_ofClosed c)

theorem closed_iso : Function.LeftInverse (ofClosed (T := T)) toClosed ∧
    Function.RightInverse (ofClosed (T := T)) toClosed :=
  ⟨ofClosed_toClosed, toClosed_ofClosed⟩

/-- Valid integers carry the same vocabulary, even for a source with erased fields. -/
instance : CEnum (Closed T) :=
  { (inferInstance : CEnum T) with project := ofClosed }

instance [o : Ordinal T] : Ordinal (Closed T) :=
  ⟨o.count, o.tagAt, o.index, o.name, o.tagAt_index, o.index_tagAt⟩

instance [Ordinal T] [IntegerCode (Code T)] : Finite (Closed T) :=
  ⟨toClosed, toClosed_ofClosed, ofClosed_toClosed⟩

instance [CLayout.HasType (Code T)] : Stored (Closed T) :=
  ⟨toClosed, toClosed_ofClosed, ofClosed_toClosed, rfl⟩

@[simp] theorem flatten_closed (c : Closed T) : flatten c = c.val := encode_ofClosed c

@[simp] theorem coe_closed_code (x : T) : ((x : Closed T) : Code T) = flatten x := rfl

@[simp] theorem coe_open_code (x : T) : ((x : Open T) : Code T) = flatten x := rfl

@[simp] theorem known?_toOpen (x : T) : (toOpen x).known? = some (project x) :=
  decode_flatten x

theorem Open.unknown_iff (c : Open T) : c.known? = none ↔ ¬Valid T c.raw := by
  unfold Open.known? Valid
  cases decode c.raw <;> simp

namespace Subset

variable {S : Type v} [CEnum S] {U : Type w} [CEnum U]

@[simp] theorem encode_widen (h : Subset S T) (t : Tag S) :
    encode (h.widen t) = cast h.same (encode t) := encode_ofClosed _

theorem widen_flatten (h : Subset S T) (x : S) :
    encode (h.widen (project x)) = cast h.same (flatten x) := h.encode_widen _

@[simp] theorem narrow?_widen (h : Subset S T) (t : Tag S) :
    h.narrow? (h.widen t) = some t := by
  simp [narrow?, decode_encode]

theorem refl : Subset T T := ⟨rfl, fun t => (toClosed t).property⟩

theorem trans (h : Subset S T) (k : Subset T U) : Subset S U :=
  ⟨h.same.trans k.same, fun t => by simpa using k.includes (h.widen t)⟩

@[simp] theorem widen_refl (t : Tag T) : (refl (T := T)).widen t = t :=
  ofClosed_toClosed t

theorem widen_trans (h : Subset S T) (k : Subset T U) (t : Tag S) :
    (h.trans k).widen t = k.widen (h.widen t) := by
  apply encode_injective
  simp

end Subset
end Silmaril.CEnum

namespace Silmaril.CFlags.Set

universe u
variable {T : Type u} [CEnum T] [CFlags T]

@[simp] theorem toInt_ofInt (c : CEnum.Code T) : (ofInt c).toInt = c := rfl

@[simp] theorem ofInt_toInt (s : Set T) : ofInt s.toInt = s := rfl

@[simp] theorem toBits_ofBits (b : BitVec (width T)) : (ofBits b).toBits = b := bits_word b

@[simp] theorem ofBits_toBits (s : Set T) : ofBits s.toBits = s := by
  simp only [ofBits, toBits, word_bits]

theorem ofInt?_eq_some_iff (c : CEnum.Code T) (s : Set T) :
    ofInt? c = some s ↔ ofInt c = s ∧ s.unknown.toBits = 0 := by
  by_cases h : ofInt c = s <;> simp [ofInt?, h]

theorem known_union_unknown (s : Set T) : s.known.union s.unknown = s := by
  simp only [union, known, unknown, toBits_ofBits, ← BitVec.and_or_distrib_left,
    BitVec.or_not_self, BitVec.and_allOnes, ofBits_toBits]

theorem known_disjoint_unknown (s : Set T) : s.known.toBits &&& s.unknown.toBits = 0 := by
  simp only [known, unknown, toBits_ofBits]
  rw [BitVec.and_comm (x := s.toBits) (y := ~~~knownMask T), BitVec.and_assoc,
    ← BitVec.and_assoc (x := knownMask T)]
  simp

theorem contains_ofList (ts : List (CEnum.Tag T)) (t : CEnum.Tag T) :
    (ofList ts).contains t = true ↔ t ∈ ts := Proofs.CEnum.contains_ofList ts t

theorem mem_toList (s : Set T) (t : CEnum.Tag T) : t ∈ s.toList ↔ s.contains t := by
  simp [toList, complete]

theorem ofList_toList (s : Set T) : ofList s.toList = s.known :=
  Proofs.CEnum.ofList_toList s

@[simp] theorem unknown_insert (s : Set T) (t : CEnum.Tag T) :
    (s.insert t).unknown = s.unknown := Proofs.CEnum.unknown_insert s t

@[simp] theorem unknown_erase (s : Set T) (t : CEnum.Tag T) :
    (s.erase t).unknown = s.unknown := Proofs.CEnum.unknown_erase s t

end Silmaril.CFlags.Set
