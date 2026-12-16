module

public import Silmaril.Dwarf.Info.Traversal.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Dwarf.Info.Payload.Thms
import Silmaril.Proofs.Dwarf.Info.Traversal.Header
import Silmaril.Proofs.Dwarf.Info.Traversal.Layout
import Silmaril.Proofs.Dwarf.Info.Traversal.Scan
import Silmaril.Proofs.Dwarf.Info.Traversal.Section

public section
namespace Silmaril.Proofs.Dwarf.Info.Traversal

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Traversal
open Silmaril.Dwarf.Info.Payload (Events EventBytes Unsigned)
open Wire (Cursor Endian)

variable {p : Profile} {e : Endian} {h : Header} {ds : List Abbreviation}
variable {c i j : Cursor} {a b : Die}

private theorem same_key {α : Type} {key : α → Nat} {xs : List α} {x y : α}
    (nd : (xs.map key).Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (eq : key x = key y) : x = y := by
  have found := find_start nd hx
  rw [eq] at found
  exact Option.some.inj (found.symm.trans (find_start nd hy))

private theorem code {x y : Nat} (a : Unsigned c x i) (b : Unsigned c y j) : x = y ∧ i = j :=
  Prod.mk.inj (Except.ok.inj (((Wire.uleb_iff ..).mpr a).symm.trans ((Wire.uleb_iff ..).mpr b)))

private theorem tag {g : Header} (nd : (ds.map Abbreviation.code).Nodup)
    (x : EventBytes e h ds c (.entry a) i) (y : EventBytes e g ds c (.entry b) j) :
    a.tag = b.tag := by
  obtain ⟨_, _, _, d, md, cd, td, _, _, cx, _⟩ := x
  obtain ⟨_, _, _, f, mf, cf, tf, _, _, cy, _⟩ := y
  have eq := same_key nd md mf (cd.trans ((code cx cy).1.trans cf.symm))
  rw [← td, ← tf, eq]

private theorem entry (nd : (ds.map Abbreviation.code).Nodup) (parent : a.parent = b.parent)
    (x : EventBytes e h ds c (.entry a) i) (y : EventBytes e h ds c (.entry b) j) :
    a = b ∧ i = j := by
  obtain ⟨pa, sa, _, d, md, cd, td, kd, _, cx, attrs⟩ := x
  obtain ⟨pb, sb, _, f, mf, cf, tf, kf, _, cy, attrs'⟩ := y
  obtain ⟨codes, rfl⟩ := code cx cy
  have eq := same_key nd md mf (cd.trans (codes.trans cf.symm))
  subst f
  obtain ⟨vals, rfl⟩ := Prod.mk.inj (Except.ok.inj
    ((Payload.attributes_iff.mpr attrs).symm.trans (Payload.attributes_iff.mpr attrs')))
  cases a; cases b
  grind

private theorem no_close {n m : Nat}
    (x : EventBytes e h ds c (.entry a) i) (y : EventBytes e h ds c (.close n m) j) : False := by
  obtain ⟨_, _, nz, _, _, _, _, _, _, cx, _⟩ := x
  exact nz (code cx y.2.2).1

private theorem body {n : Nat} {stack : List Nat} {xs ys : List Event}
    (nd : (ds.map Abbreviation.code).Nodup)
    (fa : Forest p h n stack xs) (fb : Forest p h n stack ys)
    (x : Events e h ds c xs i) (y : Events e h ds c ys j) : xs = ys := by
  induction fa generalizing c ys with
  | done => cases fb; rfl
  | close _ _ ih =>
    cases x with | cons hx tx =>
    cases fb with
    | entry =>
      cases y with | cons hy _ => exact (no_close hy hx).elim
    | close _ tail =>
      cases y with | cons hy ty =>
      obtain ⟨_, rfl⟩ := code hx.2.2 hy.2.2
      cases hx.2.1.trans hy.2.1.symm
      rw [ih tail tx ty]
  | entry fits _ _ ih =>
    cases x with | cons hx tx =>
    cases fb with
    | close =>
      cases y with | cons hy _ => exact (no_close hx hy).elim
    | entry fits' _ tail =>
      cases y with | cons hy ty =>
      obtain ⟨rfl, rfl⟩ := entry nd (fits.2.2.2.1.trans fits'.2.2.2.1.symm) hx hy
      rw [ih tail tx ty]

variable {ts : List Table} {data : ByteArray} {obj : Nat} {space : Space}

private theorem unit_eq {u v : DebugUnit} (run : Run c ts) (id : u.header.id = v.header.id)
    (wa : u.WellFormed p) (wb : v.WellFormed p) (x : Backed e data ts u) (y : Backed e data ts v) :
    u = v := by
  obtain ⟨ha, t, mt, pt, i, _, di, pi, li, xs⟩ := x
  obtain ⟨hb, s, ms, ps, j, _, dj, pj, lj, ys⟩ := y
  obtain ⟨ma, fa, ua⟩ := wa
  obtain ⟨mb, fb, ub⟩ := wb
  simp only [DebugUnit.headerMatches, Bool.and_eq_true, beq_iff_eq] at ma mb
  obtain ⟨first, stop, offset, _, _, _, same⟩ := header_unique id ha hb ma.1.1 mb.1.1
  have eq := same_key (starts_distinct (run_tiling run)) mt ms (pt.trans (offset.trans ps.symm))
  subst s
  have cur := cursor_eq (di.trans dj.symm) (pi.trans (first.trans pj.symm)) (li.trans (stop.trans lj.symm))
  subst j
  have nd := (source run mt).1
  cases xs with | cons ax tx =>
  cases ys with | cons ay ty =>
  have header := same (ma.1.2.symm.trans ((tag nd ax ay).trans mb.1.2))
  cases u; cases v; cases header
  obtain ⟨root, rfl⟩ := entry nd (fa.2.2.2.1.trans fb.2.2.2.1.symm) ax ay
  cases root
  cases body nd ua ub tx ty
  rfl

private theorem cannot_end {u : DebugUnit} (formed : u.WellFormed p)
    (enc : u.header.Encoded e data) : u.header.id.start < data.size := by
  have := first_gt u.header
  have := enc.2.2.1
  obtain ⟨pos, lo, hi, _⟩ := formed.2.1
  omega

private theorem units_eq {us vs : List DebugUnit} {n : Nat} (run : Run c ts)
    (a : Covers p obj space data.size n us) (b : Covers p obj space data.size n vs)
    (x : ∀ u ∈ us, Backed e data ts u) (y : ∀ v ∈ vs, Backed e data ts v) : us = vs := by
  induction us generalizing n vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons v _ =>
      have lt := cannot_end b.2.1 (y v (by simp)).1
      rw [b.1, show n = data.size from a] at lt
      exact (Nat.lt_irrefl _ lt).elim
  | cons u us ih =>
    cases vs with
    | nil =>
      have lt := cannot_end a.2.1 (x u (by simp)).1
      rw [a.1, show n = data.size from b] at lt
      exact (Nat.lt_irrefl _ lt).elim
    | cons v vs =>
      obtain ⟨hu, tx⟩ := List.forall_mem_cons.mp x
      obtain ⟨hv, ty⟩ := List.forall_mem_cons.mp y
      have eq := unit_eq run (a.1.trans b.1.symm) a.2.1 b.2.1 hu hv
      subst v
      rw [ih a.2.2 b.2.2 tx ty]

theorem complete_unique {sections : Sections} {idx alt : Index}
    (a : Complete p e sections obj space idx) (b : Complete p e sections obj space alt) :
    idx = alt := by
  obtain ⟨_, _, aa, da, ra, ca, xa⟩ := a
  obtain ⟨_, _, ab, db, rb, cb, xb⟩ := b
  cases Option.some.inj (aa.symm.trans ab)
  cases Option.some.inj (da.symm.trans db)
  have ts := run_unique ra rb
  cases idx; cases alt; cases ts
  cases units_eq ra ca cb xa xb
  rfl

variable {sections : Sections} {idx : Index} {n : Nat}

theorem atStart_exact (ok : Traversal.decode p e sections obj space = .ok idx) {r : Record} :
    idx.atStart n = some r ↔
      ∃ trace, Complete p e sections obj space trace ∧ r ∈ trace.records ∧ r.extent.start = n := by
  have h := decode_complete ok
  rw [atStart_iff h]
  constructor
  · exact fun mem => ⟨idx, h, mem⟩
  · rintro ⟨trace, accepted, mem⟩
    rw [complete_unique h accepted]
    exact mem

theorem tableAt_exact (ok : Traversal.decode p e sections obj space = .ok idx) {t : Table} :
    idx.tableAt n = some t ↔ ∃ abbr ts, sections .abbrev = some abbr ∧
      Run (.ofBytes abbr) ts ∧ t ∈ ts ∧ t.extent.start = n := by
  obtain ⟨abbr, _, src, _, run, _⟩ := decode_complete ok
  constructor
  · intro found
    have eq := List.find?_some found
    exact ⟨abbr, _, src, run, List.mem_of_find?_eq_some found, eq_of_beq eq⟩
  · rintro ⟨_, _, src', run', mem, rfl⟩
    cases Option.some.inj (src.symm.trans src')
    rw [← run_unique run run'] at mem
    exact find_start (starts_distinct (run_tiling run)) mem

end Silmaril.Proofs.Dwarf.Info.Traversal
