module

public import Silmaril.Dwarf.Info.GnuViews.Width

/-!
# DWARF 4/5 attribute classes

DWARF 4 §7.5, DWARF 5 §§7.5.3–5 including issue 171103.1.
An empty class list means the name is outside the selected profile.
-/

@[expose] public section

namespace Silmaril.Dwarf.Info

inductive Version where
  | v4 | v5
  deriving DecidableEq, Repr

/-- GNU flags are opt-in. `gnuViews` additionally retains two v5 raw
view attributes. `gnuViewsWide` permits four fixed entry-view widths.
Applicability and destinations require separate checks. -/
inductive Profile where
  | standard | gnuFlags | gnuViews | gnuViewsWide
  deriving DecidableEq, Repr

/-- Section pointers distinguish destination tables even when encoded by the same form. -/
inductive Class where
  | address | block | constant | exprloc | flag | reference | string
  | lineptr | loclist | rnglist | macptr | stroffsetsptr | addrptr | rnglistsptr | loclistsptr
  deriving DecidableEq, Repr

def knownTag (v : Version) (tag : Nat) : Bool :=
  1 ≤ tag && tag ≤ (if v == .v4 then 0x43 else 0x4b) &&
    ![6, 7, 9, 0x0c, 0x0e, 0x14, 0x3e].contains tag

/-- Classes allowed by attribute number. V4 list pointers share the v5 list classes here. -/
def baselineClasses (p : Profile) (v : Version) (name : Nat) : List Class :=
  if v == .v4 && name > 0x6e then
    if p == .gnuFlags && (name == 0x2116 || name == 0x2117 || name == 0x2134) then [.flag] else []
  else match name with
  | 0x01 | 0x15 | 0x18 | 0x1a | 0x1d | 0x31 | 0x35 | 0x41 | 0x44 | 0x45 | 0x47
  | 0x49 | 0x54 | 0x5d | 0x64 | 0x69 | 0x7f | 0x80 => [.reference]
  | 0x02 | 0x2a | 0x40 | 0x46 | 0x48 | 0x4a | 0x4d => [.exprloc, .loclist]
  | 0x03 | 0x1b | 0x25 | 0x5a | 0x60 | 0x6e | 0x76 => [.string]
  | 0x09 | 0x13 | 0x16 | 0x17 | 0x20 | 0x32 | 0x33 | 0x36 | 0x39 | 0x3a | 0x3b
  | 0x3e | 0x42 | 0x4c | 0x57 | 0x58 | 0x59 | 0x5b | 0x5c | 0x5e | 0x5f | 0x65
  | 0x6b | 0x6f | 0x70 | 0x88 | 0x8b => [.constant]
  | 0x0b | 0x0d | 0x22 | 0x2e | 0x2f | 0x37 | 0x4e | 0x4f | 0x51 =>
    [.constant, .exprloc, .reference]
  | 0x0c => if v == .v4 then [.constant, .exprloc, .reference] else []
  | 0x10 => [.lineptr]
  | 0x11 | 0x7d | 0x81 => [.address]
  | 0x12 => [.address, .constant]
  | 0x19 => if v == .v4 then [.exprloc, .loclist] else [.exprloc, .loclist, .reference]
  | 0x1c => [.block, .constant, .string]
  | 0x1e => if v == .v4 then [.reference] else [.constant, .reference, .flag]
  | 0x21 | 0x27 | 0x34 | 0x3c | 0x3f | 0x4b | 0x53 | 0x61 | 0x62 | 0x63 | 0x66
  | 0x67 | 0x68 | 0x6a | 0x6c | 0x6d | 0x77 | 0x78 | 0x7a | 0x7b | 0x7c | 0x82
  | 0x87 | 0x89 | 0x8a => [.flag]
  | 0x2c => [.constant, .rnglist]
  | 0x38 => [.constant, .exprloc, .loclist]
  | 0x3d => [.block]
  | 0x43 => if v == .v4 then [.macptr] else []
  | 0x50 | 0x7e | 0x83 | 0x84 | 0x85 | 0x86 => [.exprloc]
  | 0x52 => if v == .v4 then [.address] else [.address, .constant]
  | 0x55 => [.rnglist]
  | 0x56 => [.address, .flag, .reference, .string]
  | 0x71 => [.constant, .exprloc]
  | 0x72 => [.stroffsetsptr]
  | 0x73 => [.addrptr]
  | 0x74 => [.rnglistsptr]
  | 0x79 => [.macptr]
  | 0x8c => [.loclistsptr]
  | 0x2134 => if p == .gnuFlags then [.flag] else []
  | _ => []

/-- GNU view offsets point into the location-list section. This class
carries no assertion about a list start or about the bytes there. -/
def classes (p : Profile) (v : Version) (name : Nat) : List Class :=
  if p = .gnuViews ∨ p = .gnuViewsWide then
    if v = .v5 ∧ name = 0x2137 then [.loclistsptr]
    else if v = .v5 ∧ name = 0x2138 then [.constant]
    else baselineClasses .gnuFlags v name
  else baselineClasses p v name

/-- Actual forms, after resolving any `DW_FORM_indirect` selectors. -/
def formClasses (v : Version) (form : Nat) : List Class :=
  if v == .v4 && form > 0x19 && form != 0x20 then []
  else match form with
  | 0x01 | 0x1b | 0x29 | 0x2a | 0x2b | 0x2c => [.address]
  | 0x03 | 0x04 | 0x09 | 0x0a => [.block]
  | 0x05 | 0x06 | 0x07 | 0x0b | 0x0d | 0x0f | 0x1e | 0x21 => [.constant]
  | 0x08 | 0x0e | 0x1a | 0x1d | 0x1f | 0x25 | 0x26 | 0x27 | 0x28 => [.string]
  | 0x0c | 0x19 => [.flag]
  | 0x10 | 0x11 | 0x12 | 0x13 | 0x14 | 0x15 | 0x1c | 0x20 | 0x24 => [.reference]
  | 0x17 =>
    let shared := [.lineptr, .loclist, .rnglist, .macptr]
    if v == .v4 then shared else shared ++ [.stroffsetsptr, .addrptr, .rnglistsptr, .loclistsptr]
  | 0x18 => [.exprloc]
  | 0x22 => [.loclist]
  | 0x23 => [.rnglist]
  | _ => []

/-- Disambiguate a section offset using the attribute name. -/
def attributeClass (p : Profile) (v : Version) (name form : Nat) : Option Class :=
  if (p = .gnuViews ∧ ((name = 0x2137 ∧ form ≠ 0x17) ∨ (name = 0x2138 ∧ form ≠ 0x0b))) ∨
      (p = .gnuViewsWide ∧ ((name = 0x2137 ∧ form ≠ 0x17) ∨
        (name = 0x2138 ∧ GnuViews.Width.ofForm form = none))) then
    none
  else (classes p v name).find? (formClasses v form).contains

end Silmaril.Dwarf.Info
