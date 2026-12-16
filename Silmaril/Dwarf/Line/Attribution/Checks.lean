module

import Silmaril.Dwarf.Line.Attribution.Thms

/-! # Concrete DIE coordinates and overlapping sequences from one v5 object -/

namespace Silmaril.Dwarf.Line.Attribution.Checks

/-- Variable at offset 21. Its declaration line is an implicit constant.
Both sequences start at zero. The second reports line zero and stops first. -/
def image : Image := {
  objectId := 3, endian := .little
  sections := fun
    | .abbrev => some ⟨#[1,0x11,1, 3,8, 0x1b,8, 0x10,0x17, 0,0,
                         2,0x34,0, 0x3a,11, 0x3b,0x21,1, 0x39,11, 0,0, 0]⟩
    | .info => some ⟨#[21,0,0,0, 5,0,1,1, 0,0,0,0, 1,97,0,46,0,0,0,0,0, 2,0,5, 0]⟩
    | .line => some ⟨#[51,0,0,0, 5,0,1,0,25,0,0,0, 1,1,1,0,1,5,0,1,1,1,
                       1,1,8,1,46,0, 2,1,8,4,11,1,97,0,7,
                       4,0,1,2,2,0,1,1, 4,0,3,127,1,2,1,0,1,1]⟩
    | _ => none }

def input : Input := { path := [47,116,47,97], bytes := [105,110,116,32,120,59,10] }
def inv : Invocation := ⟨[47,116], [47,116], 19⟩
def obs : Inputs := {
  invocation := inv
  assigned := fun n => if n = 0 then some 19 else none
  opened := fun id => if id = 19 then some input else none }

def decl : Point := ⟨.declaration ⟨3,21⟩,19,1,some 5⟩
def line : Option Mark := some ⟨19,1,0,0⟩

/-- A compiler relation on three operations. It reads no DWARF fields. -/
def origin : Origin := {
  files := {
    emitted := fun i u v => i = image ∧ u = ⟨3,.info,0⟩ ∧ v = inv
    assigned := fun n id => n = 0 ∧ id = 19
    opened := fun id x => id = 19 ∧ x = input }
  points := fun p => p = decl
  domain := fun pc => pc.address ≤ 2 ∧ pc.opIndex = 0
  sources := fun pc x => (pc.address < 2 ∧ x = line) ∨ (pc.address = 0 ∧ x = none) }

def sample : Samples := {
  policy := .dwarf5Primary
  points := [decl]
  pcs := [⟨0,0⟩, ⟨1,0⟩, ⟨2,0⟩]
  sources := fun pc => if pc.address = 0 then [none,line] else if pc.address = 1 then [line] else [] }

theorem evidence : Evidence origin image 0 obs sample := by
  refine ⟨⟨⟨rfl,rfl,rfl⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [obs, origin]
  · simp [obs, origin]
  · simp [sample, origin]
  · rintro ⟨a,i⟩ h
    simp [sample, origin] at *
    omega
  · intro pc hp x
    simp only [origin] at hp
    simp [sample, origin]
    grind

theorem accepted : (check image 0 obs sample).isOk = true := by decide +kernel

theorem certified : ∃ ut, Correct origin image 0 ut inv .dwarf5Primary := by
  have ok := accepted
  cases eq : check image 0 obs sample <;> simp [eq, Except.isOk, Except.toBool] at ok
  exact ⟨_, check_sound evidence eq⟩

theorem unknownZero : (check image 0 obs { sample with policy := .section214 }).isOk = false :=
  by decide +kernel

theorem differentObject : (check image 0 obs
    { sample with points := [{ decl with anchor := .declaration ⟨4,21⟩ }] }).isOk = false :=
  by decide +kernel

theorem insideDie : (check image 0 obs
    { sample with points := [{ decl with anchor := .declaration ⟨3,22⟩ }] }).isOk = false :=
  by decide +kernel

theorem missingOverlap : (check image 0 obs
    { sample with pcs := [⟨0,0⟩], sources := fun _ => [line] }).isOk = false := by decide +kernel

theorem pastEnd : (check image 0 obs
    { sample with pcs := [⟨2,0⟩], sources := fun _ => [none] }).isOk = false := by decide +kernel

theorem invalidSlot : (check image 0 obs
    { sample with pcs := [⟨0,1⟩] }).isOk = false := by decide +kernel

theorem noV5Override : (check image 0 obs { sample with primary4 := some 0 }).isOk = false :=
  by decide +kernel

/-- V4 permits an empty header list. DW_LNE_define_file adds the primary
before the first ordinary row, with directory zero and size seven. -/
def dynamic : Image := {
  objectId := 3, endian := .little
  sections := fun
    | .abbrev => some ⟨#[1,0x11,0, 3,8, 0x1b,8, 0x10,0x17, 0,0,0]⟩
    | .info => some ⟨#[16,0,0,0, 4,0, 0,0,0,0,1, 1,97,0,46,0,0,0,0,0]⟩
    | .line => some ⟨#[32,0,0,0, 4,0,12,0,0,0, 1,1,1,0,1,5,0,1,1,1,0,0,
                       0,6,3,97,0,0,0,7, 1,2,1,0,1,1]⟩
    | _ => none }

def v4 (n : Nat) : Bool :=
  let inputs := { obs with assigned := fun i => if i = 1 then some 19 else none }
  let request : Samples :=
    { primary4 := some n, pcs := [⟨0,0⟩], sources := fun _ => [line], points := [] }
  (check dynamic 0 inputs request).isOk

theorem added : v4 1 = true := by decide +kernel
theorem missing : v4 2 = false := by decide +kernel
theorem noV4Zero : v4 0 = false := by decide +kernel

end Silmaril.Dwarf.Line.Attribution.Checks
