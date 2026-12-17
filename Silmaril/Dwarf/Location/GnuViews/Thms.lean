module

public import Silmaril.Dwarf.Location.GnuViews.Defs
import Silmaril.Proofs.Dwarf.Location.GnuViews.Pairs
import Silmaril.Proofs.Dwarf.Location.GnuViews.Selection
import Silmaril.Proofs.Dwarf.Location.GnuViews.Binding

/-! # Separate GNU view lists and independent logical-state evidence -/

public section

namespace Silmaril.Dwarf.Location.GnuViews

open Wire (Cursor)

/-- Decode exactly one ordered pair per bounded block and exhaust the slice. -/
theorem readPairs_iff (c : Cursor) (bs : Location.ByteLists.Blocks) (rs : List Row) :
    readPairs c bs = .ok rs ↔ Binds c bs rs :=
  Proofs.Dwarf.Location.GnuViews.readPairs_iff c bs rs

/-- Removing view numbers recovers every original range and expression in producer order. -/
theorem projection {c : Cursor} {bs : Location.ByteLists.Blocks} {rs : List Row}
    (h : Binds c bs rs) : rs.map Row.block = bs :=
  Proofs.Dwarf.Location.GnuViews.projection h

/-- Fixing a view gives exactly the lexicographic half-open logical range. -/
theorem atView_iff (r : Row) (p : Point) :
    (r.atView p.view).Contains p.pc ↔ r.Contains p :=
  Proofs.Dwarf.Location.GnuViews.atView_iff r p

/-- At a shared PC the views alone distinguish successive source states. -/
theorem same_pc (r : Row) (p : Point) (same : r.first.pc = r.stop.pc) :
    r.Contains p ↔ p.pc = r.first.pc ∧ r.first.view ≤ p.view ∧ p.view < r.stop.view :=
  Proofs.Dwarf.Location.GnuViews.same_pc r p same

/-- A pair of zero views reduces to ordinary half-open PC membership. -/
theorem zero_pair (r : Row) (p : Point) (a : r.first.view = 0) (b : r.stop.view = 0) :
    r.Contains p ↔ r.block.1.Contains p.pc :=
  Proofs.Dwarf.Location.GnuViews.zero_pair r p a b

/-- Return every applicable copy and use the default only when none applies. -/
theorem select_iff (ls : Locals) (p : Point) (c : Cursor) :
    c ∈ ls.select p ↔ ls.Applies p c :=
  Proofs.Dwarf.Location.GnuViews.select_iff ls p c

/-- Success requires explicit matching context and independent evidence for every copy. -/
theorem check_sound (ls : Locals) (context : Option Point) (frames : Locations)
    (scope : List Span) (m : Machine) (base fuel : Nat) (e : Expected)
    (ok : ls.check context frames scope m base fuel e = .ok true) :
    ∃ p, context = some p ∧ ls.TrueAt p frames scope m base fuel e :=
  Proofs.Dwarf.Location.GnuViews.check_sound ls context frames scope m base fuel e ok

/-- Consume one adjacent pair stream and its complete terminated list. -/
theorem packet_iff (ctx : Context) (initial : Option Nat) (c : Cursor) (pos : Nat)
    (ls : Locals) (rest : Cursor) :
    packet ctx initial c pos = .ok (ls, rest) ↔ Packet ctx initial c pos ls rest :=
  Proofs.Dwarf.Location.GnuViews.packet_iff ctx initial c pos ls rest

/-- The view stream precedes the list and the terminator stays in the same payload. -/
theorem packet_bounds {ctx : Context} {initial : Option Nat} {c rest : Cursor} {pos : Nat}
    {ls : Locals} (h : Packet ctx initial c pos ls rest) :
    c.pos < pos ∧ pos < rest.pos ∧ rest.data = c.data ∧ rest.limit = c.limit :=
  Proofs.Dwarf.Location.GnuViews.packet_bounds h

/-- Recognize exactly the selected adjacent packet in the given v5 layout. -/
theorem decode_iff (s : Input) (ls : Locals) (rest : Cursor) :
    decode s = .ok (ls, rest) ↔ Bound s ls rest :=
  Proofs.Dwarf.Location.GnuViews.decode_iff s ls rest

/-- Tie the exact two byte slices to all resolved ranges and the original fallback. -/
theorem packet_rows {ctx : Context} {initial : Option Nat} {c rest : Cursor} {pos : Nat}
    {ls : Locals} (h : Packet ctx initial c pos ls rest) :
    ∃ views list raw, views.data = c.data ∧ views.pos = c.pos ∧ views.limit = pos ∧
      Location.RangeLists.At c pos list ∧ Location.ByteLists.Encoded .v5 ctx.size list raw rest ∧
      Location.ByteLists.Rows ctx initial raw.rows (ls.rows.map Row.block) ∧
      Binds views (ls.rows.map Row.block) ls.rows ∧ ls.fallback = raw.fallback :=
  Proofs.Dwarf.Location.GnuViews.packet_rows h

/-- The compiler supplies the correspondence between reachable source states
and views. Verification cannot establish this correspondence from DIE declarations. -/
theorem verified {State : Type} (live : State → Prop) (point : State → Point)
    (machine : State → Machine) (base : State → Nat) (expected : State → Expected)
    (frames : Locations) (scope : List Span) (fuel : Nat) (s : Input) (ls : Locals) (rest : Cursor)
    (read : decode s = .ok (ls, rest))
    (ok : ∀ x, live x → ls.check (some (point x)) frames scope (machine x)
      (base x) fuel (expected x) = .ok true) :
    Bound s ls rest ∧ ∀ x, live x →
      ls.TrueAt (point x) frames scope (machine x) (base x) fuel (expected x) := by
  refine ⟨(decode_iff ..).mp read, fun x hx => ?_⟩
  obtain ⟨q, eq, truth⟩ := check_sound _ _ _ _ _ _ _ _ (ok x hx)
  exact (Option.some.inj eq).symm ▸ truth

end Silmaril.Dwarf.Location.GnuViews
