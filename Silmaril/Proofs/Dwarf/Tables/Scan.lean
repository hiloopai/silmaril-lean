module

public import Silmaril.Dwarf.Tables.Defs
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Tables
open Silmaril.Dwarf.Tables Silmaril.Dwarf.Wire

private theorem step {e : Endian} {f : Format} {c mid body rest : Cursor}
    (hl : LengthFields e f c body.remaining mid) (hp : Partition mid body rest body.remaining) :
    body.data = c.data ∧ rest.data = c.data ∧ rest.limit = c.limit ∧
    body.pos = c.pos + f.lengthSize ∧ body.limit = rest.pos ∧ c.pos < rest.pos := by
  obtain ⟨⟨hd, he, hf⟩, _⟩ := length_span _ _ _ _ _ hl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have pos : 0 < f.lengthSize := by cases f <;> decide
  exact ⟨h1.trans hd, h4.trans hd, h5.trans he, h2.trans hf, h3.trans h6.symm, by omega⟩

private theorem sound (e : Endian) (n : Nat) (c : Cursor) (acc out : List Block)
    (h : scanFrom e c acc n = .ok out) :
    ∃ bs, Blocks e c bs ∧ out = acc.reverse ++ bs := by
  induction n generalizing c acc with
  | zero =>
    simp only [scanFrom] at h
    split at h
    · exact ⟨[], .done (by assumption), by simpa using (Except.ok.inj h).symm⟩
    · cases h
  | succ n ih =>
    simp only [scanFrom] at h
    split at h
    · exact ⟨[], .done (by assumption), by simpa using (Except.ok.inj h).symm⟩
    · split at h
      · cases h
      · rename_i f body rest hh
        obtain ⟨mid, hl, hp⟩ := (contribution_iff ..).mp hh
        obtain ⟨bs, hb, ho⟩ := ih _ _ h
        exact ⟨⟨f, body⟩ :: bs, .next hl hp hb, by simpa using ho⟩

private theorem complete {e : Endian} {c : Cursor} {bs : List Block}
    (h : Blocks e c bs) (acc : List Block) (n : Nat) (hn : c.remaining ≤ n) :
    scanFrom e c acc n = .ok (acc.reverse ++ bs) := by
  induction h generalizing acc n with
  | done h => cases n <;> simp [scanFrom, h]
  | @next c f body mid rest ts hl hp _ ih =>
    obtain ⟨_, _, he, _, _, hf⟩ := step hl hp
    have hr := rest.bounded.1
    have hc : c.pos ≠ c.limit := by omega
    cases n with
    | zero => unfold Cursor.remaining at hn; omega
    | succ n =>
      have hn' : rest.remaining ≤ n := by unfold Cursor.remaining at *; omega
      have hd := (contribution_iff ..).mpr ⟨mid, hl, hp⟩
      simp only [scanFrom, ite_eq_right hc, hd]
      simpa using ih (⟨f, body⟩ :: acc) n hn'

theorem scan_iff (e : Endian) (c : Cursor) (bs : List Block) :
    scan e c = .ok bs ↔ Blocks e c bs := by
  constructor
  · intro h
    obtain ⟨ts, ht, he⟩ := sound e _ c [] bs h
    simpa [he] using ht
  · intro h
    exact complete h [] _ (Nat.le_refl _)

theorem tiling {e : Endian} {c : Cursor} {bs : List Block} (h : Blocks e c bs) :
    Tiling c.pos c.limit (bs.map Block.extent) := by
  induction h with
  | done h => rw [h]; exact .empty _
  | @next c f body mid rest ts hl hp _ ih =>
    obtain ⟨_, _, he, ha, hb, hf⟩ := step hl hp
    rw [he] at ih
    have hx : (Block.mk f body).extent = ⟨c.pos, rest.pos⟩ := by
      simp [Block.extent, Block.whole, ha, hb]
    rw [List.map_cons, hx]
    exact .next hf ih

theorem source {e : Endian} {c : Cursor} {bs : List Block} (h : Blocks e c bs)
    (b : Block) (hb : b ∈ bs) :
    b.body.data = c.data ∧ c.pos ≤ b.whole.pos ∧ b.whole.pos + b.format.lengthSize = b.body.pos ∧
      b.body.limit ≤ c.limit := by
  induction h with
  | done => cases hb
  | @next c f body mid rest ts hl hp _ ih =>
    obtain ⟨hd, hd', he, ha, hlim, hf⟩ := step hl hp
    rcases List.mem_cons.mp hb with rfl | ht
    · simp only [Block.whole]
      have := rest.bounded.1
      exact ⟨hd, by omega, by omega, by omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih ht
      exact ⟨h1.trans hd', by omega, h3, by omega⟩

-- Retarget the outer limit without changing any bytes of the digit witness.
private theorem reframe {e : Endian} {n v : Nat} {a b x y : Cursor}
    (h : Field e n a v b) (hx : x.data = a.data) (hx' : x.pos = a.pos)
    (hy : y.data = x.data) (hy' : y.pos = b.pos) (lim : y.limit = x.limit) :
    Field e n x v y := by
  obtain ⟨s, ⟨hs, start, stop, _, _, adv⟩, hv, he⟩ := h
  exact ⟨s, ⟨hs.trans hx.symm, start.trans hx'.symm, by omega, hy, lim, by omega⟩, hv, he⟩

private theorem rewind {e : Endian} {c mid body rest : Cursor} {f : Format}
    (hl : LengthFields e f c body.remaining mid) (hp : Partition mid body rest body.remaining) :
    LengthFields e f (Block.mk f body).whole body.remaining body := by
  obtain ⟨hd, _, _, ha, _, _⟩ := step hl hp
  have hstart : (Block.mk f body).whole.pos = c.pos := by simp [Block.whole, ha]
  cases f with
  | dwarf32 => exact ⟨hl.1, reframe hl.2 hd hstart rfl hp.2.1 rfl⟩
  | dwarf64 =>
    obtain ⟨u, hu, hv⟩ := hl
    have hb : u.pos ≤ body.limit := by
      obtain ⟨_, hv, _⟩ := hv
      have := hv.2.2.2.2.2
      have := hp.2.1
      have := body.bounded.1
      omega
    let u' : Cursor := ⟨body.data, u.pos, body.limit, hb, body.bounded.2⟩
    have hd' : u'.data = u.data := by
      obtain ⟨_, hu, _⟩ := hu
      exact hd.trans hu.2.2.2.1.symm
    exact ⟨u', reframe hu hd hstart rfl rfl rfl, reframe hv hd' rfl rfl hp.2.1 rfl⟩

theorem reread {e : Endian} {c : Cursor} {bs : List Block} (h : Blocks e c bs)
    (b : Block) (hb : b ∈ bs) :
    ∃ rest, contribution e b.whole = .ok ((b.format, b.body), rest) ∧ rest.pos = rest.limit := by
  induction h with
  | done => cases hb
  | @next c f body mid rest ts hl hp _ ih =>
    rcases List.mem_cons.mp hb with rfl | ht
    · let stop : Cursor := ⟨body.data, body.limit, body.limit, Nat.le_refl _, body.bounded.2⟩
      have he : body.limit = body.pos + body.remaining := by
        unfold Cursor.remaining
        have := body.bounded.1
        omega
      exact ⟨stop, (contribution_iff ..).mpr
        ⟨body, rewind hl hp, rfl, rfl, he, rfl, rfl, he⟩, rfl⟩
    · exact ih ht

private theorem inside {e : Endian} {c : Cursor} {bs : List Block} (h : Blocks e c bs)
    {b : Block} (hb : b ∈ bs) {t : Target} {i : Nat} (hm : t.matches i b) :
    c.pos ≤ i ∧ i < b.body.limit := by
  obtain ⟨_, ha, he, _⟩ := source h b hb
  have pos : 0 < b.format.lengthSize := by cases b.format <;> decide
  have := b.body.bounded.1
  cases t <;> simp only [Target.matches, beq_iff_eq, decide_eq_true_eq] at hm <;> omega

theorem unique {e : Endian} {c : Cursor} {bs : List Block} (h : Blocks e c bs)
    (b : Block) (t : Target) (i : Nat) (hb : b ∈ bs) (hm : t.matches i b) :
    bs.filter (t.matches i) = [b] := by
  induction h with
  | done => cases hb
  | @next c f body mid rest ts hl hp ht ih =>
    have stop := (step hl hp).2.2.2.2.1
    have before (hh : t.matches i ⟨f, body⟩) : i < rest.pos := by
      have hx := (inside (.next hl hp ht) List.mem_cons_self hh).2
      simpa only [stop] using hx
    rcases List.mem_cons.mp hb with rfl | hb
    · have empty : ts.filter (t.matches i) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx hx'
        have := inside ht hx hx'
        have := before hm
        omega
      simp [hm, empty]
    · have hn : ¬t.matches i ⟨f, body⟩ := by
        intro hh
        have := before hh
        have := inside ht hb hm
        omega
      simp [hn, ih hb]

theorem select_iff (bs : List Block) (t : Target) (i : Nat) (unit : Format) (b : Block) :
    select bs t i unit = .ok b ↔ bs.filter (t.matches i) = [b] ∧ b.format = unit := by
  unfold select
  generalize bs.filter (t.matches i) = xs
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | cons => simp
    | nil => by_cases h : x.format = unit <;> simp [h] <;> grind

private theorem locate_filter (e : Endian) (sections : Section → Option ByteArray) (t : Target)
    (off : Offset) (unit : Format) (b : Block) :
    locate e sections t off unit = .ok b ↔ lengthPrefixed off.sectionId ∧
      ∃ data bs, sections off.sectionId = some data ∧ Blocks e (.ofBytes data) bs ∧
        bs.filter (t.matches off.value) = [b] ∧ b.format = unit := by
  unfold locate
  cases lengthPrefixed off.sectionId <;> simp
  cases sections off.sectionId with
  | none => simp
  | some data =>
    simp only [← scan_iff, Option.some.injEq, exists_eq_left']
    cases scan e (.ofBytes data) <;> simp [select_iff]

theorem locate_iff (e : Endian) (sections : Section → Option ByteArray) (t : Target)
    (off : Offset) (unit : Format) (b : Block) :
    locate e sections t off unit = .ok b ↔ lengthPrefixed off.sectionId ∧
      ∃ data bs, sections off.sectionId = some data ∧ Blocks e (.ofBytes data) bs ∧
        b ∈ bs ∧ t.matches off.value b ∧ b.format = unit := by
  rw [locate_filter]
  constructor
  · rintro ⟨hk, data, bs, hs, h, hf, he⟩
    have hx : b ∈ bs.filter (t.matches off.value) := by simp [hf]
    obtain ⟨hb, hm⟩ := List.mem_filter.mp hx
    exact ⟨hk, data, bs, hs, h, hb, hm, he⟩
  · rintro ⟨hk, data, bs, hs, h, hb, hm, he⟩
    exact ⟨hk, data, bs, hs, h, unique h b t off.value hb hm, he⟩

end Silmaril.Proofs.Dwarf.Tables
end
