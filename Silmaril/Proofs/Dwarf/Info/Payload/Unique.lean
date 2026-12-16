module

public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Info.Payload

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Payload
open Wire (Cursor)

private def Unique {α : Type} (r : Cursor → α → Cursor → Prop) : Prop :=
  ∀ {c x i y j}, r c x i → r c y j → x = y ∧ i = j

private theorem unsigned_unique : Unique Unsigned := by
  intro c x i y j a b
  exact Prod.mk.inj (Except.ok.inj (((Wire.uleb_iff ..).mpr a).symm.trans ((Wire.uleb_iff ..).mpr b)))

private theorem signed_unique : Unique Signed := by
  intro c x i y j a b
  exact Prod.mk.inj (Except.ok.inj (((Wire.sleb_iff ..).mpr a).symm.trans ((Wire.sleb_iff ..).mpr b)))

private def Guard {α : Type} (P : α → Prop) (r : Cursor → Option α → Cursor → Prop)
    (c : Cursor) (x : Option α) (i : Cursor) : Prop :=
  r c x i ∧ ∀ a, x = some a → P a

private theorem list_unique {α : Type} {P : α → Prop} {r : Cursor → Option α → Cursor → Prop}
    (f : Unique (Guard P r)) :
    Unique (fun c xs i => Declarations r c xs i ∧ ∀ x ∈ xs, P x) := by
  rintro c xs i ys j ⟨a, pa⟩ ⟨b, pb⟩
  induction a generalizing ys j with
  | stop ha =>
    cases b with
    | stop hb => exact ⟨rfl, (f ⟨ha, by simp⟩ ⟨hb, by simp⟩).2⟩
    | cons hb _ =>
      have := (f ⟨ha, by simp⟩ ⟨hb, by simpa using (List.forall_mem_cons.mp pb).1⟩).1
      contradiction
  | cons ha _ ih =>
    obtain ⟨a, pa⟩ := List.forall_mem_cons.mp pa
    cases b with
    | stop hb =>
      have := (f ⟨ha, by simpa⟩ ⟨hb, by simp⟩).1
      contradiction
    | cons hb tail =>
      obtain ⟨b, pb⟩ := List.forall_mem_cons.mp pb
      obtain ⟨eq, rfl⟩ := f ⟨ha, by simpa⟩ ⟨hb, by simpa⟩
      obtain ⟨rfl, rfl⟩ := ih pa tail pb
      cases eq
      exact ⟨rfl, rfl⟩

private theorem spec_unique : Unique (Guard (fun s => s.name ≠ 0 ∧ s.form ≠ 0) SpecBytes) := by
  rintro c x i y j ⟨a, pa⟩ ⟨b, pb⟩
  cases x <;> cases y
  · obtain ⟨_, ha, ta⟩ := a
    obtain ⟨_, hb, tb⟩ := b
    obtain ⟨_, rfl⟩ := unsigned_unique ha hb
    exact ⟨rfl, (unsigned_unique ta tb).2⟩
  · obtain ⟨_, ha, _⟩ := a
    obtain ⟨_, _, hb, _⟩ := b
    exact False.elim ((pb _ rfl).1 (unsigned_unique hb ha).1)
  · obtain ⟨_, _, ha, _⟩ := a
    obtain ⟨_, hb, _⟩ := b
    exact False.elim ((pa _ rfl).1 (unsigned_unique ha hb).1)
  · rename_i x y
    obtain ⟨_, _, ha, fa, ta⟩ := a
    obtain ⟨_, _, hb, fb, tb⟩ := b
    obtain ⟨eq, rfl⟩ := unsigned_unique ha hb
    obtain ⟨form, rfl⟩ := unsigned_unique fa fb
    obtain ⟨_, _, v⟩ := x
    obtain ⟨_, _, w⟩ := y
    cases eq; cases form
    cases v <;> cases w
    · exact ⟨rfl, ta.2.symm.trans tb.2⟩
    · exact False.elim (ta.1 tb.1)
    · exact False.elim (tb.1 ta.1)
    · obtain ⟨rfl, rfl⟩ := signed_unique ta.2 tb.2
      exact ⟨rfl, rfl⟩

private theorem abbr_unique :
    Unique (Guard (fun a => ∀ s ∈ a.specs, s.name ≠ 0 ∧ s.form ≠ 0) AbbreviationBytes) := by
  rintro c x i y j ⟨a, pa⟩ ⟨b, pb⟩
  cases x <;> cases y
  · exact ⟨rfl, (unsigned_unique a b).2⟩
  · obtain ⟨_, _, _, nz, hb, _⟩ := b
    exact False.elim (nz (unsigned_unique hb a).1)
  · obtain ⟨_, _, _, nz, ha, _⟩ := a
    exact False.elim (nz (unsigned_unique ha b).1)
  · rename_i x y
    obtain ⟨_, _, _, _, ha, fa, ca, ta⟩ := a
    obtain ⟨_, _, _, _, hb, fb, cb, tb⟩ := b
    obtain ⟨code, rfl⟩ := unsigned_unique ha hb
    obtain ⟨tag, rfl⟩ := unsigned_unique fa fb
    obtain ⟨flag, rfl⟩ := Prod.mk.inj
      (Except.ok.inj (((Wire.uint_iff ..).mpr ca).symm.trans ((Wire.uint_iff ..).mpr cb)))
    obtain ⟨specs, rfl⟩ := list_unique spec_unique ⟨ta, pa _ rfl⟩ ⟨tb, pb _ rfl⟩
    obtain ⟨_, _, v, _⟩ := x
    obtain ⟨_, _, w, _⟩ := y
    cases code; cases tag; cases specs
    cases v <;> cases w <;> simp_all

theorem table_unique {c i j : Cursor} {xs ys : List Abbreviation}
    (a : TableBytes c xs i) (b : TableBytes c ys j) : xs = ys ∧ i = j :=
  list_unique abbr_unique a b

private def Steps (c r : Cursor) : Prop :=
  r.data = c.data ∧ r.limit = c.limit ∧ c.pos < r.pos

private theorem Steps.trans {c i j : Cursor} (a : Steps c i) (b : Steps i j) : Steps c j :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, Nat.lt_trans a.2.2 b.2.2⟩

private theorem leb_step {c r : Cursor} {ds : Wire.Leb} (a : Wire.LebField 10 c ds r) :
    Steps c r := by
  obtain ⟨_, _, hd, hl, hp⟩ := a
  have pos : 0 < ds.size := by cases ds <;> simp [Wire.Leb.size]
  exact ⟨hd, hl, by omega⟩

private theorem unsigned_step {c r : Cursor} {n : Nat} (a : Unsigned c n r) : Steps c r :=
  let ⟨_, _, h, _⟩ := a
  leb_step h

private theorem list_step {α : Type} {r : Cursor → Option α → Cursor → Prop}
    (step : ∀ {c x i}, r c x i → Steps c i) {c i : Cursor} {xs : List α}
    (ds : Declarations r c xs i) : Steps c i := by
  induction ds with
  | stop h => exact step h
  | cons h _ ih => exact (step h).trans ih

private theorem spec_step {c r : Cursor} {s : Option Spec} (ds : SpecBytes c s r) : Steps c r := by
  cases s with
  | none =>
    obtain ⟨_, x, y⟩ := ds
    exact (unsigned_step x).trans (unsigned_step y)
  | some s =>
    obtain ⟨_, _, x, y, z⟩ := ds
    have xy := (unsigned_step x).trans (unsigned_step y)
    split at z
    · obtain ⟨_, _, _, _, h, _⟩ := z
      exact xy.trans (leb_step h)
    · exact z.2 ▸ xy

private theorem abbr_step {c r : Cursor} {s : Option Abbreviation}
    (ds : AbbreviationBytes c s r) : Steps c r := by
  cases s with
  | none => exact unsigned_step ds
  | some s =>
    obtain ⟨i, j, k, _, x, y, ⟨_, ⟨_, _, _, hd, hl, hp⟩, _⟩, specs⟩ := ds
    have flag : Steps j k := ⟨hd, hl, by omega⟩
    exact ((unsigned_step x).trans (unsigned_step y)).trans (flag.trans (list_step spec_step specs))

theorem table_progress {c rest : Cursor} {xs : List Abbreviation} (a : TableBytes c xs rest) :
    rest.data = c.data ∧ rest.limit = c.limit ∧ c.pos < rest.pos :=
  list_step abbr_step a.1

end Silmaril.Proofs.Dwarf.Info.Payload
