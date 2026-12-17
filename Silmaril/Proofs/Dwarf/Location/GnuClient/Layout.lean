module

public import Silmaril.Dwarf.Location.GnuClient.Defs
import Silmaril.Dwarf.Info.Traversal.Thms
import Silmaril.Dwarf.Location.GnuViews.Thms
import Silmaril.Dwarf.Location.RangeLists.Thms

public section

namespace Silmaril.Proofs.Dwarf.Location.GnuClient

open Silmaril.Dwarf Silmaril.Dwarf.Location.GnuClient
open Silmaril.Dwarf.Location (Context Size)
open Wire (Cursor)

variable {ctx : Context} {low : Nat} {c : Cursor} {bs : List Binding} {b : Binding}

private theorem lower (h : Layout ctx low c bs) (mem : b ∈ bs) :
    c.pos ≤ b.owner.views ∧ b.owner.views < b.owner.listPos := by
  induction h with
  | done => simp at mem
  | packet start body _ ih =>
    have := Location.GnuViews.packet_bounds body
    rcases List.mem_cons.mp mem with rfl | m
    · omega
    · have := ih m
      omega

theorem separate (h : Layout ctx low c bs) {a b : Binding} (ha : a ∈ bs) (hb : b ∈ bs) :
    a = b ∨ a.owner.listPos < b.owner.views ∨ b.owner.listPos < a.owner.views := by
  induction h with
  | done => simp at ha
  | packet start body tail ih =>
    have := Location.GnuViews.packet_bounds body
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · exact .inl rfl
    · have := lower tail mb
      exact .inr (.inl (by omega))
    · have := lower tail ma
      exact .inr (.inr (by omega))
    · exact ih ma mb

theorem no_alias (h : Layout ctx low c bs) {a b : Binding} (ha : a ∈ bs) (hb : b ∈ bs)
    (alias : a.owner.views = b.owner.views ∨ a.owner.listPos = b.owner.listPos) : a = b := by
  have := lower h ha
  have := lower h hb
  rcases separate h ha hb with eq | lt | gt
  · exact eq
  · omega
  · omega

theorem prefix_packet (h : Layout ctx low c bs) (mem : b ∈ bs) :
    ∃ ps start rest, Location.GnuViews.Prefix ctx (some low) c ps start ∧
      start.pos = b.owner.views ∧
      Location.GnuViews.Packet ctx (some low) start b.owner.listPos b.locals rest := by
  induction h with
  | done => simp at mem
  | packet start body _ ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨[], _, _, .nil _, start, body⟩
    · obtain ⟨ps, dst, rest, prior, eq, blk⟩ := ih m
      exact ⟨_, dst, rest, .paired body prior, eq, blk⟩

/-- Owners are fixed as a set. The grammar alone determines their order
and the complete decoding of both streams. -/
private theorem layout_unique (h : Layout ctx low c bs) {ds : List Binding}
    (k : Layout ctx low c ds)
    (same : ∀ r, r ∈ bs.map Binding.owner ↔ r ∈ ds.map Binding.owner) : bs = ds := by
  induction h generalizing ds with
  | done =>
    cases ds with
    | nil => rfl
    | cons d ds => simpa using (same d.owner).mpr (by simp)
  | @packet c next a tail pos packet more ih =>
    obtain ⟨b, mem, eq⟩ := List.mem_map.mp ((same a.owner).mp (by simp))
    cases k with
    | done => simp at mem
    | @packet _ other d ds start body rest =>
      have db : d = b := no_alias (.packet start body rest) (by simp) mem
        (.inl (by rw [eq, ← pos, start]))
      subst b
      rw [eq] at body
      have agree := ((Location.GnuViews.packet_iff ..).mpr packet).symm.trans
        ((Location.GnuViews.packet_iff ..).mpr body)
      obtain ⟨ls, rfl⟩ := Prod.mk.inj (Except.ok.inj agree)
      have ad : a = d := by cases a; cases d; cases eq; cases ls; rfl
      subst d
      congr 1
      apply ih rest
      intro r
      by_cases e : a.owner = r
      · have := Location.GnuViews.packet_bounds packet
        subst r
        constructor <;> intro m <;> obtain ⟨x, hx, ex⟩ := List.mem_map.mp m
        · have := lower more hx
          rw [ex] at this
          omega
        · have := lower rest hx
          rw [ex] at this
          omega
      · simpa [Ne.symm e] using same r

theorem unique {src : Info.Sections} {obj : Nat} {idx alt : Index}
    (h : Complete src obj idx) (k : Complete src obj alt) : idx = alt := by
  obtain ⟨u, bs⟩ := idx
  obtain ⟨u', ds⟩ := alt
  obtain ⟨_, data, size, low, t, _, info, _, lists, ok, hdr, _, _, _, layout, owners⟩ := h
  obtain ⟨_, data', size', low', t', _, info', _, lists', ok', hdr', _, _, _, layout', owners'⟩ := k
  have eu := congrArg Info.Traversal.Index.units (Info.Traversal.complete_unique info info')
  have : u = u' := by simpa using eu
  subst u'
  cases Option.some.inj (lists.symm.trans lists')
  have : size = size' := by
    have := ok.2.2.2.1.symm.trans ok'.2.2.2.1
    cases size <;> cases size' <;> simp_all only [Size.bytes, Nat.reduceEqDiff]
  subst size'
  have : low = low' := by
    have := Option.some.inj (ok.2.2.2.2.1.symm.trans ok'.2.2.2.2.1)
    exact Info.Value.unsigned.inj (congrArg Info.Attribute.value this)
  subst low'
  have eq := ((Location.RangeLists.header_iff ..).mpr hdr).symm.trans
    ((Location.RangeLists.header_iff ..).mpr hdr')
  cases (Prod.mk.inj (Except.ok.inj eq)).1
  have : bs = ds := layout_unique layout layout' (fun r => (owners r).trans (owners' r).symm)
  cases this
  rfl

end Silmaril.Proofs.Dwarf.Location.GnuClient
