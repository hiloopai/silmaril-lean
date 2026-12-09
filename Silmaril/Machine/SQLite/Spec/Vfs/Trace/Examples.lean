module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Thms

@[expose] public section

namespace Silmaril.Machine.SQLite.Spec.Vfs.TraceExamples

open Silmaril.Machine.SqliteVfs
open Silmaril.Machine.SQLite.Spec.Vfs

/-! # Checked two-name trace examples

Two mounted VFS names, `main` and `temp`, and a three-event trace. Each
`example` is checked by the kernel by reduction (`rfl`). -/

/-- Two VFS names. -/
inductive Db where
  | main
  | temp
  deriving DecidableEq, Repr

/-- Write one byte to `main:db`. -/
def e₁ : Event Db := ⟨.write .main "db" 0 [1], .ok ()⟩

/-- Read one byte from `temp:j`. -/
def e₂ : Event Db := ⟨.read .temp "j" 0 1, .ok [7]⟩

/-- Size of `main:db`. -/
def e₃ : Event Db := ⟨.fileSize .main "db", .ok 1⟩

/-- A trace interleaving the two names. -/
def t : Trace Db := [e₁, e₂, e₃]

/-! ## Filters -/

example : (t.restrict (· = Db.main)) = [e₁, e₃] := rfl
example : (t.restrict (· = Db.temp)) = [e₂] := rfl
example : (t.filterBy (fun n => n == Db.temp)) = [e₂] := rfl
example : (t.restrict (· = Db.main)).map Event.vfsName = [.main, .main] := rfl

/-- Subtype restriction to `temp`, re-embedded, is the `temp` filter. -/
example : (t.toSubtype (· = Db.temp)).mapName Subtype.val = [e₂] := by
  rw [Trace.toSubtype_mapName_val]; rfl

example : (t.toSubtype (· = Db.temp)).length = 1 := rfl

/-! ## Name transport keeps exact replies -/

/-- Collapse both names to one. -/
def collapse : Db → Unit := fun _ => ()

example : (t.mapName collapse).length = 3 := rfl
example : (t.mapName collapse).map Event.vfsName = [(), (), ()] := rfl
example : ((e₂.mapName collapse).response : ReadReply) = .ok [7] := rfl
example : ((e₃.mapName collapse).response : Except Error Nat) = .ok 1 := rfl

/-- Swap the two names; it is injective, so transport along it is faithful. -/
def swap : Db → Db
  | .main => .temp
  | .temp => .main

example : Function.Injective (Trace.mapName swap) :=
  Trace.mapName_injective_iff.mpr (by intro a b h; cases a <;> cases b <;> first | rfl | cases h)

example : (t.mapName swap).map Event.vfsName = [.temp, .main, .temp] := rfl

/-- Filtering naturality on the example: filter the swapped trace by `main`. -/
example : (t.mapName swap).restrict (· = Db.main) =
    (t.restrict (fun n => swap n = Db.main)).mapName swap :=
  Trace.mapName_restrict_mem swap {Db.main} t

/-! ## Trace sets -/

example : [e₁, e₂] ∈ TraceSet.concat {[e₁]} {[e₂]} := ⟨_, rfl, _, rfl, rfl⟩

example : [e₁] ∈ (TraceSet.concat {[e₁]} {[e₂]}).restrict (· = Db.main) :=
  ⟨[e₁, e₂], ⟨_, rfl, _, rfl, rfl⟩, rfl⟩

example : t ∈ TraceSet.preimage collapse {t.mapName collapse} := rfl

/-- The Galois connection on a concrete trace set. -/
example : TraceSet.image collapse {t} ⊆ {t.mapName collapse} ↔
    ({t} : TraceSet Db) ⊆ TraceSet.preimage collapse {t.mapName collapse} :=
  TraceSet.gc_image_preimage collapse _ _

end Silmaril.Machine.SQLite.Spec.Vfs.TraceExamples
