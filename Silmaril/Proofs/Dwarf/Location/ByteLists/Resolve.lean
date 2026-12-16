module

public import Silmaril.Dwarf.Location.ByteLists.Defs
import Silmaril.Proofs.Dwarf.Location.ByteLists.Boundary
import Silmaril.Proofs.Dwarf.Location.Sections
import Silmaril.Proofs.Dwarf.Location.Selection

public section

namespace Silmaril.Proofs.Dwarf.Location.ByteLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.ByteLists
open Wire (Cursor)

private theorem bind_ok {α β : Type} {m : Except DecodeError α}
    {f : α → Except DecodeError β} {x : β} :
    (m >>= f) = .ok x ↔ ∃ a, m = .ok a ∧ f a = .ok x := by
  cases m <;> simp [bind, Except.bind]

theorem lookup_spec (ctx : Context) (src : Cursor) (ref : ListRef) (l : Located)
    (h : lookup ctx src ref = .ok l) : Referenced ctx src ref l := by
  unfold lookup Referenced at *
  cases hv : ctx.version with
  | v4 =>
    simp only [hv] at h
    cases ref with
    | indexed => cases h
    | direct off =>
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      exact ⟨off, rfl, by grind, by omega, (locate_iff ..).mp h⟩
  | v5 =>
    simp only [hv] at h
    simp only [bind_ok] at h
    obtain ⟨⟨t, next⟩, header, c, slot, atPos⟩ := h
    have target := (resolve_spec _ _ _ slot).2.2.2.2
    obtain ⟨path, pos, list⟩ := (locate_iff ..).mp atPos
    exact ⟨t, next, header, pos ▸ target, path, rfl, list⟩

private theorem addr_iff (ctx : Context) (i : Bool) (a x : Nat) :
    address ctx i a = .ok x ↔ Address ctx i a x := by
  cases i <;> simp [address, Address] <;> grind

private theorem span_iff (size : Size) (a b : Nat) (r : Span) :
    checkedSpan size a b = .ok r ↔
      r.lo = a ∧ r.hi = b ∧ r.lo ≤ r.hi ∧ r.hi < size.modulus := by
  cases r; unfold checkedSpan; grind

theorem interval_iff (ctx : Context) (base : Option Nat) (f : Form) (a b : Nat) (r : Span) :
    interval ctx base f a b = .ok r ↔
      Endpoints ctx base f a b r ∧ r.lo ≤ r.hi ∧ r.hi < ctx.size.modulus := by
  cases f <;> cases base <;>
    simp [interval, Endpoints, bind_ok, span_iff, addr_iff, and_assoc] <;> grind

theorem rows_iff (ctx : Context) (base : Option Nat) (xs : List Change) (bs : Blocks) :
    resolveRows ctx base xs = .ok bs ↔ Rows ctx base xs bs := by
  constructor
  · induction xs generalizing base bs with
    | nil => intro h; cases h; exact .nil _
    | cons x xs ih =>
      cases x with
      | base =>
        rw [resolveRows, bind_ok]; rintro ⟨a, ha, rest⟩
        exact .base ((addr_iff ..).mp ha) (ih _ _ rest)
      | bounded =>
        simp only [resolveRows, bind_ok, pure, Except.pure, Except.ok.injEq]
        rintro ⟨r, hr, tail, ht, rfl⟩
        obtain ⟨endpoints, bounds⟩ := (interval_iff ..).mp hr
        exact .bounded endpoints bounds (ih _ _ ht)
  · intro h
    induction h with
    | nil => rfl
    | base addr _ ih => simp [resolveRows, (addr_iff ..).mpr addr, bind, Except.bind, ih]
    | bounded e bounds _ ih =>
      simp [resolveRows, (interval_iff ..).mpr ⟨e, bounds⟩, bind, Except.bind, ih, pure, Except.pure]

private theorem lowered (ctx : Context) (bs : Blocks) (ds : List Binding)
    (h : lowerBlocks ctx bs = .ok ds) : Lowered ctx bs ds := by
  induction bs generalizing ds with
  | nil => cases h; exact .nil
  | cons p bs ih =>
    obtain ⟨r, block⟩ := p
    simp only [lowerBlocks, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨d, hd, tail, ht, rfl⟩ := h
    exact .cons hd (ih _ ht)

theorem decode_spec (ctx : Context) (src : Cursor) (ref : ListRef) (base : Option Nat)
    (ls : Locations) (h : decode ctx src ref base = .ok ls) : LocationsFrom ctx src ref base ls := by
  simp only [decode, bind_ok] at h
  obtain ⟨l, hl, bs, hb, entries, he, h⟩ := h
  refine ⟨l, bs, lookup_spec _ _ _ _ hl, (rows_iff ..).mp hb, ?_⟩
  cases hh : l.list.fallback with
  | none =>
    rw [hh] at h
    cases h; exact ⟨lowered _ _ _ he, rfl⟩
  | some block =>
    simp only [hh, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact ⟨lowered _ _ _ he, d, hd, rfl⟩

end Silmaril.Proofs.Dwarf.Location.ByteLists
