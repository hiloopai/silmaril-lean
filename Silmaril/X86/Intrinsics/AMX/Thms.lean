module

public import Silmaril.X86.Intrinsics.AMX.Defs
import Silmaril.X86.Datatype.Packed.Thms
import Silmaril.Proofs.X86.Intrinsics.AMX.Cells

public section

namespace Silmaril.X86.Intrinsics.AMX

theorem valid_shape (s : State) (i : Name) : (s.config.shape i).valid = true :=
  List.all_eq_true.mp s.valid i (List.mem_finRange i)

theorem config_load (c : Config) (h : c.valid = true) :
    ldtilecfg (some c) = .ok (some ⟨c, h, fun _ _ => 0⟩) := by
  simp [ldtilecfg, h]

theorem config_reject (c : Config) (h : c.valid = false) :
    ldtilecfg (some c) = .error () := by simp [ldtilecfg, h]

theorem config_roundtrip (c : Config) (h : c.valid = true) :
    (ldtilecfg (some c)).map sttilecfg = .ok (some c) := by
  rw [config_load c h]; rfl

@[simp] theorem replace_here (s : State) (d : Name) (v : Tile) :
    (replace s d v).data d = v := by simp [replace]

theorem replace_frame (s : State) (d i : Name) (v : Tile) (h : i ≠ d) :
    (replace s d v).data i = s.data i := by simp [replace, h]

theorem replace_config (s : State) (d : Name) (v : Tile) :
    (replace s d v).config = { s.config with start := 0 } := rfl

theorem zero_success (s t : State) (d : Name) :
    tilezero s d = some t ↔ 0 < (s.config.shape d).rows ∧
      t = replace s d (fun _ => 0) := by
  by_cases h : 0 < (s.config.shape d).rows <;> simp [tilezero, h, eq_comm (a := t)]

theorem canTransfer_iff (shape : Shape) (start : Nat) :
    shape.canTransfer start = true ↔ start < shape.rows ∧ shape.colsb % 4 = 0 := by
  simp [Shape.canTransfer]

/-- All three transfer forms enforce the same shape and restart constraints. -/
theorem transfer_guard (s : State) (d : Name) (src : Tile) :
    let ok := (s.config.shape d).canTransfer s.config.start.toNat
    (tileloadd s d src).isSome = ok ∧ (tilestored s d).isSome = ok := by
  cases h : (s.config.shape d).canTransfer s.config.start.toNat <;> simp [tileloadd, tilestored, h]

theorem load_success (s t : State) (d : Name) (src : Tile) :
    tileloadd s d src = some t ↔ (s.config.shape d).canTransfer s.config.start.toNat = true ∧
      t = replace s d (loadRows (s.config.shape d) s.config.start.toNat (s.data d) src) := by
  by_cases h : (s.config.shape d).canTransfer s.config.start.toNat = true <;>
    simp [tileloadd, h, eq_comm (a := t)]

theorem load_byte (shape : Shape) (start : Nat) (old src : Tile) (r : Index) (j : Fin 64) :
    bytes.get (loadRows shape start old src r) j =
      if r.val < start then bytes.get (old r) j
      else if r.val < shape.rows ∧ j.val < shape.colsb then bytes.get (src r) j else 0 := by
  by_cases h : r.val < start <;> simp [loadRows, h]

theorem store_frame (s t : State) (i : Name) (image : Transfer)
    (h : tilestored s i = some (t, image)) : t = finish s := by
  simp only [tilestored] at h
  split at h <;> cases h; rfl

theorem store_byte (s t : State) (i : Name) (image : Transfer)
    (h : tilestored s i = some (t, image)) (r : Index) (j : Fin 64) :
    image r j =
      if s.config.start.toNat ≤ r.val ∧ r.val < (s.config.shape i).rows ∧
          j.val < (s.config.shape i).colsb then some (bytes.get (s.data i r) j) else none := by
  simp only [tilestored] at h
  split at h <;> cases h; rfl

theorem pairs_length (s : State) (a b : Name) (r j : Index) :
    (pairs (s.config.shape b).rows (s.data a) (s.data b) r j).length =
      (s.config.shape b).rows := by
  have h := valid_shape s b
  simp only [Shape.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [pairs, Nat.min_eq_left h.1.1]

theorem dot_success (cell : Cell) (p : Profile) (s t : State) (d a b : Name) :
    dot cell p s d a b = some t ↔ compatible p s.config d a b = true ∧
      t = replace s d (product cell (s.config.shape d) (s.config.shape b).rows
        (s.data d) (s.data a) (s.data b)) := by
  by_cases h : compatible p s.config d a b = true <;> simp [dot, h, eq_comm (a := t)]

/-- All active dwords and the complete zeroed fringe of the output. -/
theorem dot_word (cell : Cell) (p : Profile) (s t : State) (d a b : Name)
    (h : dot cell p s d a b = some t) (r j : Index) :
    words.get (t.data d r) j =
      if r.val < (s.config.shape d).rows ∧ j.val < (s.config.shape d).colsb / 4 then
        cell (words.get (s.data d r) j) (pairs (s.config.shape b).rows (s.data a) (s.data b) r j)
      else 0 := by
  rw [((dot_success ..).mp h).2, replace_here, product, words.get_pack]

theorem dot_frame (cell : Cell) (p : Profile) (s t : State) (d a b i : Name)
    (h : dot cell p s d a b = some t) (hi : i ≠ d) :
    t.data i = s.data i ∧ t.config = { s.config with start := 0 } := by
  rw [((dot_success ..).mp h).2, replace_frame _ _ _ _ hi, replace_config]
  exact ⟨rfl, rfl⟩

theorem intCell_sum (sa sb : Numeric.Signedness) (d : Word) (xs : List (Word × Word)) :
    intCell sa sb d xs = d + BitVec.ofInt 32 (xs.map (groupSum sa sb)).sum :=
  Proofs.X86.Intrinsics.AMX.intCell_sum sa sb d xs

/-- Separate ordered FMA chains, then horizontal add, then destination add. -/
theorem floatCell_chains (fmt : Input) (d : Word) (xs : List (Word × Word)) :
    floatCell fmt d xs = add32 d (add32 (xs.foldl (step fmt 0) 0) (xs.foldl (step fmt 1) 0)) := by
  simp only [floatCell, Proofs.X86.Intrinsics.AMX.split]

end Silmaril.X86.Intrinsics.AMX
