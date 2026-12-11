module

public import Silmaril.X86.ABI.Contract.Defs
public import Silmaril.X86.Registers.Defs

/-! # Typed selections for logical ABI queries -/

@[expose] public section
namespace Silmaril.X86.ABI

open Registers (Register RegisterSet)
open Silmaril.Machine.ArchFragment (SimplyRepresented TotalParse)

variable {R : Type} {w : R → Nat} {pool : RegisterSet}

/-- A name for each available storage cell. Width zero admits no bounded slice. -/
structure Bank (width : R → Nat) (available : RegisterSet) where
  key : (r : R) → 0 < width r → {k // available k = true}
  size : ∀ r h, (key r h).val.width = width r

namespace Bank

variable (bank : Bank w pool) (fp : Footprint w)

def name (s : RegRange w) : Register :=
  (bank.key s.reg (Nat.zero_lt_of_lt s.bits.valid.1)).val

/-- Only the cells of known slices. An incomplete query may need additional cells. -/
def selection : RegisterSet := .names (fp.registers.known.map bank.name)

theorem member (s : RegRange w) (hs : s ∈ fp.registers.known) :
    bank.selection fp (bank.name s) = true :=
  decide_eq_true (List.mem_map.mpr ⟨s, hs, rfl⟩)

theorem subset : (bank.selection fp).subset pool := by
  intro r hr
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp (of_decide_eq_true hr)
  exact (bank.key s.reg _).property

/-- The observation contains whole cells. Only these bits belong to the slice. -/
def slice (s : RegRange w) {S : RegisterSet} (rs : X86.Registers S)
    (h : S (bank.name s) = true) : BitVec s.bits.size :=
  (rs ⟨bank.name s, h⟩).extractLsb' s.bits.base s.bits.size

/-- A typed result per listed range, including overlapping slices of the same cell. -/
structure Samples (bank : Bank w pool) (fp : Footprint w) where
  get : (s : RegRange w) → s ∈ fp.registers.known → BitVec s.bits.size

def sample (rs : X86.Registers (bank.selection fp)) : Samples bank fp :=
  ⟨fun s hs => bank.slice s rs (bank.member fp s hs)⟩

instance : Samples bank fp -|> X86.Registers (bank.selection fp) :=
  ⟨fun x rs => bank.sample fp rs = x⟩

/-- Ignored bits need not be unique, so only a parser is derived. -/
instance : TotalParse (Samples bank fp) (X86.Registers (bank.selection fp)) :=
  ⟨bank.sample fp, fun _ _ h => h, fun _ _ h => h⟩

def observe {F : Type} [Registers.Implements F pool] (f : F) : Samples bank fp :=
  TotalParse.parse (Registers.selected (bank.subset fp) f)

def gprs : Bank (fun _ : Reg => 64) RegisterSet.core :=
  ⟨fun r _ => ⟨.gpr (.q r), rfl⟩, fun _ _ => rfl⟩

end Bank

/-- Interpret the two boundary states through independent architecture-fragment
representation relations. No encoder or parser is required. -/
def Contract.viaCodec {I B A : Type} (c : Contract I B A w) (U V : Type)
    [B -|> U] [A -|> V] : Contract I U V w :=
  c.via (fun u b => SimplyRepresented.Rel b u) (fun v a => SimplyRepresented.Rel a v)

end Silmaril.X86.ABI
