module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Memory.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.Memory

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace

open Control V2.X86 Silmaril.X86.MemoryModel.Tso

variable {A : Interface.{0, 0}} {T Q F : Type} [DecidableEq T] {M : Profile A T F}
    {b : RaceLadder.Model} {sync : Edges T F} {p : RaceUB.Policy}
    {P : Program x86Interface T Q} {q q' : Q} {m u : Mem} {es : List (XEvent T)}

/-- Offers after arbitrary reachable prefixes agree, even before TSO drainage. -/
theorem memory_fault (maps : MemoryMaps M b) :
    Fault M sync p (P.map (Extension.inl x86Interface A)) q m ↔ RaceLadder.Fault b p P q m :=
  Proofs.memory_fault maps

/-- Restrict the control vocabulary and compare observations in the original alphabet. -/
theorem memory_checked (maps : MemoryMaps M b) :
    Checked M sync p (P.map (Extension.inl x86Interface A)) q q' m (es.map Sum.inl) u ↔
      RaceLadder.Checked b p P q q' m es u :=
  Proofs.memory_checked maps

/-- For plain conflict UB the three underlying memory models coincide on this image. -/
theorem memory_conflict (maps : MemoryMaps M b) :
    Checked M sync .conflict (P.map (Extension.inl x86Interface A)) q q' m
      (es.map Sum.inl) u ↔ RaceUB.Runs .conflict P q q' m es u :=
  (memory_checked maps).trans RaceLadder.checked_conflict_iff

/-- One-way projection for mixed words. Every API step must be invisible
to the monitor and project to independent propagation on the core state. -/
theorem erase_checked (maps : MemoryMaps M b)
    (api : ∀ {t c r f s v}, M.model.extra t c r f s v →
      Relation.ReflTransGen (core b).env (maps.proj.fn s) (maps.proj.fn v))
    {C : Program (Extension.sum x86Interface A) T Q} {ws : List (XEvent T ⊕ F)}
    (h : Checked M (fun _ => none) p C q q' m ws u) :
    RaceLadder.Checked b p (Extension.hide C) q q' m (Extension.expand (fun _ => []) ws) u :=
  Proofs.erase_checked maps api h

/-- Both horizontal WW arrows and the diagonal to SC conflict UB, for the
same mixed word. Each vertical arrow is `base_to_checked`. -/
theorem ww_ladder (B : RaceLadder.Model → Profile A T F)
    {C : Program (Extension.sum x86Interface A) T Q} {ws : List (XEvent T ⊕ F)}
    (sc_tso : Replay (B .sc) (B .tso) sync .writesOnly C q m)
    (tso_ra : Replay (B .tso) (B .ra) sync .writesOnly C q m)
    (ra_sc : Replay (B .ra) (B .sc) sync .conflict C q m) :
    let ww := fun b => Checked (B b) sync .writesOnly C q q' m ws u
    (ww .sc → ww .tso) ∧ (ww .tso → ww .ra) ∧
      (ww .ra → Checked (B .sc) sync .conflict C q q' m ws u) :=
  ⟨checked_mono sc_tso, checked_mono tso_ra, mixed_to_conflict ra_sc⟩

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace
