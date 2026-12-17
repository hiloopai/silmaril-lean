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

/-! ## Arbitrary interpreter bodies with the standard optional registration table -/

namespace Assembled

variable {fs : Bodies}

/-- Validation, index width and ordered Core imports suffice. -/
theorem ready_iff (hm : m = assemble ws fs (extra ws.length reg pages)) (valid : ModuleValid m)
    (hn : ws.length + 10 ≤ 2^32 ∧ (reg = true → ws.length + 10 < 2^32)) :
    (∃ r, Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) ↔
      List.Forall₂ (ExternAddrOk s) (as.map .func) (ws.map fun d => .func d.sig.defined) :=
  ⟨fun ⟨_, h⟩ => Proofs.ready_imports hm hn.1 h, Proofs.ready_exists P host hm valid hn⟩

theorem ready_allocated (hm : m = assemble ws fs (extra ws.length reg pages))
    (hn : ws.length + 10 ≤ 2^32) (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) :
    Allocated s r.store r.instance_ as ws fs (extra ws.length reg pages) :=
  Proofs.ready_allocated hm hn h

theorem ready_unique (hm : m = assemble ws fs (extra ws.length reg pages))
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r)
    (k : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ u) : r = u :=
  Proofs.ready_unique hm h k

/-- Preparation has no guest calls or growth choices, even with a declarative segment. -/
theorem ready_uniform (hm : m = assemble ws fs (extra ws.length reg pages))
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) (Q : Profile) (other : HostSemantics H) :
    Entry.ReadyAfter Q other ⟨s, m, as.map .func⟩ r :=
  Proofs.ready_uniform hm h Q other

/-- Startup preserves typing even for a host that never answers a call. -/
theorem loaded (hm : m = assemble ws fs (extra ws.length reg pages)) (hs : StoreOk s)
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) :
    Session.Loaded P host ⟨s, m, as.map .func⟩ r := by
  have ok := Proofs.loaded SingleThreaded.divHost_ok hs (ready_uniform hm h P SingleThreaded.divHost)
  exact ⟨hs, ok.valid, h, ok.after⟩

end Assembled

/-! ## Checked Forth engine -/

theorem registered_shape (b : Bounds) (ws : Words.Table) (pages : Option Nat) :
    Register.Shape (engine b ws true pages) ws.length := Proofs.registered_shape (bodies b ws true) ws pages

theorem build_width (hb : build b ws reg pages = .ok m) :
    ws.length + 10 ≤ 2^32 ∧ (reg = true → ws.length + 10 < 2^32) := Proofs.width hb

theorem initial_rep (pages : Option Nat) : Memory.Rep (initialMemory pages) Image.zero := by
  simpa only [initialMemory, Nat.one_mul] using
    Memory.Rep.initial (mt := memory pages) rfl (k := 1) (by decide) (by decide)

/-- Core import compatibility suffices. No provider body runs at startup. -/
theorem ready_exists (P : Profile) (host : HostSemantics H) (hb : build b ws reg pages = .ok m)
    (hi : List.Forall₂ (ExternAddrOk s) (as.map .func) (ws.map fun d => .func d.sig.defined)) :
    ∃ r, Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r :=
  (Assembled.ready_iff (build_iff.mp hb).2.1 (build_valid hb) (build_width hb)).mpr hi

theorem ready_iff (hb : build b ws reg pages = .ok m) :
    (∃ r, Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) ↔
      List.Forall₂ (ExternAddrOk s) (as.map .func) (ws.map fun d => .func d.sig.defined) :=
  Assembled.ready_iff (build_iff.mp hb).2.1 (build_valid hb) (build_width hb)

theorem ready_unique (hb : build b ws reg pages = .ok m)
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r)
    (k : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ u) : r = u :=
  Assembled.ready_unique (build_iff.mp hb).2.1 h k

/-- Covers every ready instance, including the store after the declarative
segment has been dropped in registered mode. -/
theorem ready_allocated (hb : build b ws reg pages = .ok m)
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) :
    Allocated s r.store r.instance_ as ws (bodies b ws reg) (extra ws.length reg pages) :=
  Assembled.ready_allocated (build_iff.mp hb).2.1 (build_width hb).1 h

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
