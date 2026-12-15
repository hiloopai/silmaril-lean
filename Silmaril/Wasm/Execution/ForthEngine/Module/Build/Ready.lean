module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Module.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Prepare.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Session.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Build.Ready

/-! # Preparing the checked Forth engine in a shared Core store -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module
open Core Validation Numerics

variable {H : Type} {s : Store H} {P : Profile} {host : HostSemantics H} {as : List Nat}
  {b : Bounds} {ws : Words.Table} {reg : Bool} {pages : Option Nat} {m : Wasm.Module}
  {r u : Entry.Ready H}

theorem registered_shape (b : Bounds) (ws : Words.Table) (pages : Option Nat) :
    Register.Shape (engine b ws true pages) ws.length := Proofs.registered_shape b ws pages

theorem build_width (hb : build b ws reg pages = .ok m) :
    ws.length + 10 ≤ 2^32 ∧ (reg = true → ws.length + 10 < 2^32) := Proofs.width hb

theorem initial_rep (pages : Option Nat) : Memory.Rep (initialMemory pages) Image.zero := by
  simpa only [initialMemory, Nat.one_mul] using
    Memory.Rep.initial (mt := memory pages) rfl (k := 1) (by decide) (by decide)

/-- Core import compatibility suffices. No provider body runs at startup. -/
theorem ready_exists (P : Profile) (host : HostSemantics H) (hb : build b ws reg pages = .ok m)
    (hi : List.Forall₂ (ExternAddrOk s) (as.map .func) (ws.map fun d => .func d.sig.defined)) :
    ∃ r, Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r :=
  Proofs.ready_exists P host hb hi

theorem ready_iff (hb : build b ws reg pages = .ok m) :
    (∃ r, Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) ↔
      List.Forall₂ (ExternAddrOk s) (as.map .func) (ws.map fun d => .func d.sig.defined) :=
  ⟨fun ⟨_, h⟩ => Proofs.ready_imports hb h, ready_exists P host hb⟩

theorem ready_unique (hb : build b ws reg pages = .ok m)
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r)
    (k : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ u) : r = u :=
  Proofs.ready_unique hb h k

/-- Covers every ready instance, including the store after the declarative
segment has been dropped in registered mode. -/
theorem ready_allocated (hb : build b ws reg pages = .ok m)
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) :
    Allocated s r.store r.instance_ as ws (bodies b ws reg) (extra ws.length reg pages) :=
  Proofs.ready_allocated hb h

theorem ready_registered (hb : build b ws true pages = .ok m)
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) :
    Register.Rep r.store r.instance_ ws.length false := by
  rw [(build_iff.mp hb).2.1] at h
  exact (Register.readyAfter (registered_shape b ws pages) h).1

/-- A well-typed import store and Core's host contract give the store typing
needed for session entry. Each named provider retains its captured instance. -/
theorem loaded_exists (P : Profile) (hh : HostOk host) (hs : StoreOk s)
    (hb : build b ws reg pages = .ok m) {dict : Words.Dictionary}
    (hr : Words.resolveAll? s dict ws = some as) :
    ∃ r, Session.Loaded P host ⟨s, m, as.map .func⟩ r ∧
      Allocated s r.store r.instance_ as ws (bodies b ws reg) (extra ws.length reg pages) ∧
      Words.Installed r.store r.instance_ ws := by
  obtain ⟨r, h⟩ := ready_exists P host hb (Words.imports_ok hr)
  have ha := ready_allocated hb h
  exact ⟨r, Proofs.loaded hh hs h, ha, ha.words hr⟩

end Silmaril.Wasm.Execution.ForthEngine.Module
