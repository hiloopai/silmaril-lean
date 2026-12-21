module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Module.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Prepare.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Session.Defs

/-! Existence and precise layout of the actual Core ready instance. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
open Core Validation Numerics

variable {H : Type} {s t : Store H} {mi : ModuleInst} {P : Profile} {host : HostSemantics H}
  {b : Bounds} {ws : Words.Table} {reg : Bool} {pages : Option Nat} {m : Wasm.Module}
  {fs : Bodies} {as : List Nat} {r : Entry.Ready H}

theorem registered_shape (fs : Bodies) (ws : Words.Table) (pages : Option Nat) :
    Register.Shape (assemble ws fs (extra ws.length true pages)) ws.length := by
  refine ⟨Words.imports_length ws 0, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro im hi
  obtain ⟨⟨d, i⟩, _, rfl⟩ := List.mem_map.mp hi
  exact ⟨_, rfl⟩

theorem width (hb : build b ws reg pages = .ok m) :
    ws.length + 10 ≤ 2^32 ∧ (reg = true → ws.length + 10 < 2^32) := by
  have h := (Module.checkConfig_iff.mp (Module.build_iff.mp hb).1).2.2.1
  cases reg <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> simp <;> omega

private theorem allocate_engine (s : Store H)
    (hn : ws.length + 10 ≤ 2^32 ∧ (reg = true → ws.length + 10 < 2^32))
    (len : as.length = ws.length) (tables : List Ref) (elems : List (List Ref)) :
    ∃ t mi, allocModule? s (assemble ws fs (extra ws.length reg pages))
      (as.map .func) [] tables elems = some (t, mi) := by
  apply Module.allocation_exists s tables elems hn.1 len
  · cases reg
    · simp [extra]
    · intro f hf
      simp only [extra, ↓reduceIte, List.mem_singleton] at hf
      subst f
      exact ⟨_, Module.type_at ws _ _ hn.1 .reset⟩
  · cases reg
    · simp [extra]
    · intro e he
      simp only [extra, ↓reduceIte, List.mem_singleton] at he
      subst e
      refine ⟨_, rfl, ?_⟩
      have eq : (Words.idx (ws.length + 10)).toNat = ws.length + 10 :=
        Nat.mod_eq_of_lt (hn.2 rfl)
      rw [eq]
      exact Nat.lt_succ_self _

theorem ready_exists (P : Profile) (host : HostSemantics H)
    (hm : m = assemble ws fs (extra ws.length reg pages)) (valid : ModuleValid m)
    (hn : ws.length + 10 ≤ 2^32 ∧ (reg = true → ws.length + 10 < 2^32))
    (hi : List.Forall₂ (ExternAddrOk s) (as.map .func) (ws.map fun d => .func d.sig.defined)) :
    ∃ r, Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r := by
  have len : as.length = ws.length := by simpa using hi.length_eq
  subst m
  obtain ⟨mt, hv⟩ := valid
  rw [← Module.imports_eq hn.1 hv] at hi
  cases reg
  · obtain ⟨t, mi, a⟩ := allocate_engine (fs := fs) (pages := pages) s hn len [] []
    exact ⟨⟨t, mi⟩, Module.ready_direct_iff.mpr ⟨⟨mt, hv, hi⟩, a⟩⟩
  · obtain ⟨t, mi, a⟩ := allocate_engine (fs := fs) (pages := pages) s hn len [.null]
      [(ExternAddr.funcs (as.map .func)).map Ref.func]
    refine ⟨⟨t.setElem s.elems.length [], mi⟩,
      (Register.readyAfter_iff (registered_shape fs ws pages)).mpr ?_⟩
    exact ⟨⟨mt.exports, mt.imports, hv, hi⟩, by omega, t, a, rfl⟩

private theorem dropped {bs : Bodies} {x : Extra} (al : Allocated s t mi as ws bs x) :
    Allocated s (t.setElem s.elems.length []) mi as ws bs x :=
  ⟨al.installed.of_prefix (List.prefix_refl _), al.prefixFuncs, al.functions, al.types,
    al.memories, al.mems, al.exports, fun hf ht => al.localAt hf ht⟩

theorem ready_imports (hm : m = assemble ws fs (extra ws.length reg pages))
    (hn : ws.length + 10 ≤ 2^32)
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) :
    List.Forall₂ (ExternAddrOk s) (as.map .func) (ws.map fun d => .func d.sig.defined) := by
  obtain ⟨src, _, inst, _⟩ := h
  change Instantiate P host s m _ src at inst
  obtain ⟨xtE, xtI, hv, hi⟩ := inst.valid
  rw [hm] at hv
  have eq : xtI = _ := Module.imports_eq hn hv
  rwa [eq] at hi

theorem ready_allocated (hm : m = assemble ws fs (extra ws.length reg pages))
    (hn : ws.length + 10 ≤ 2^32)
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) :
    Allocated s r.store r.instance_ as ws fs (extra ws.length reg pages) := by
  have ha : as.length = ws.length := by simpa using (ready_imports hm hn h).length_eq
  rw [hm] at h
  cases reg
  · exact Module.allocated hn ha (Module.ready_direct_iff.mp h).2
  · obtain ⟨_, _, t, al, eq⟩ := (Register.readyAfter_iff (registered_shape fs ws pages)).mp h
    rw [eq]
    exact dropped (Module.allocated hn ha al)

theorem ready_uniform (hm : m = assemble ws fs (extra ws.length reg pages))
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) (Q : Profile) (other : HostSemantics H) :
    Entry.ReadyAfter Q other ⟨s, m, as.map .func⟩ r := by
  subst m
  cases reg
  · exact Module.ready_direct_iff.mpr (Module.ready_direct_iff.mp h)
  · have shape := registered_shape fs ws pages
    exact (Register.readyAfter_iff shape).mpr ((Register.readyAfter_iff shape).mp h)

theorem loaded (hh : HostOk host) (hs : StoreOk s)
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r) :
    Session.Loaded P host ⟨s, m, as.map .func⟩ r := by
  obtain ⟨src, dst, inst, steps, eq⟩ := h
  change Instantiate P host s m _ src at inst
  obtain ⟨_, _, hv, hi⟩ := inst.valid
  obtain ⟨_, ⟨ht, _⟩, _⟩ := (Steps.safe hh (inst.ok hh hs) steps.1).1
  exact ⟨hs, ⟨_, hv, hi⟩, ⟨src, dst, inst, steps, eq⟩, eq ▸ ht⟩

theorem ready_unique {u : Entry.Ready H} (hm : m = assemble ws fs (extra ws.length reg pages))
    (h : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ r)
    (k : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ u) : r = u := by
  rw [hm] at h k
  cases reg
  · have eq := (Module.ready_direct_iff.mp h).2.symm.trans (Module.ready_direct_iff.mp k).2
    obtain ⟨hs, hm⟩ := Prod.mk.inj (Option.some.inj eq)
    exact congrArg₂ Entry.Ready.mk hs hm
  · have shape := registered_shape fs ws pages
    obtain ⟨_, _, _, a, hr⟩ := (Register.readyAfter_iff shape).mp h
    obtain ⟨_, _, _, c, hu⟩ := (Register.readyAfter_iff shape).mp k
    obtain ⟨hs, hm⟩ := Prod.mk.inj (Option.some.inj (a.symm.trans c))
    rw [hs] at hr
    exact congrArg₂ Entry.Ready.mk (hr.trans hu.symm) hm

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
