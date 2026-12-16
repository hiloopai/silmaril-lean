module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Ready
public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Limits.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Build.Limits.Grant
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Build.Limits.Store

/-! Refusal of a named push at either the logical or physical limit. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs

open Core Numerics SingleThreaded SingleThreaded.Det
variable {H : Type} {P : Profile} {host : HostSemantics H} {ma base : Nat} {mi : MemInst}
  {cap : Option Nat} {b : Bounds} {im : Image} {inst : ModuleInst} {s t u : Store H}
  {ws : Words.Table} {reg : Bool} {as : List Nat} {m : Wasm.Module} {v : Entry.Ready H}
  {o : GrowOracle} {qs : List Session.Request} {rs : List Session.Reply} {r : Session.Reply}

private theorem push_effect (hb : b.valid) (h : PageLimit mi cap)
    (full : b.data ≤ im (.hdr .sp) ∨ cap.getD 65536 < Room.required (im (.hdr .sp))) (x : Cell) :
    Step.Effect P ma mi im ((Step.pushCmd b).plan im [x]) mi im
      (if im (.hdr .sp) < b.data then .allocation else .dataLimit) := by
  change Step.Effect P ma mi im
    (if decide ((im (.hdr .sp)).toNat < b.data.toNat)
     then .commit (some (im (.hdr .sp))) _
     else .done .dataLimit) _ _ _
  simp only [decide_eq_true_eq]
  by_cases hp : im (.hdr .sp) < b.data
  · have cond : (im (.hdr .sp)).toNat < b.data.toNat := hp
    rw [ite_eq_left hp, ite_eq_left cond]
    have hi : im (.hdr .sp) < maxSlots := Nat.lt_of_lt_of_le cond hb.2.1
    exact .fail ((over_limit h hi (full.resolve_left (Nat.not_le.mpr cond))).mpr rfl)
  · have cond : ¬ (im (.hdr .sp)).toNat < b.data.toNat := hp
    rw [ite_eq_right hp, ite_eq_right cond]
    exact .done _

private theorem push_failed (hb : b.valid) (hi : Installed t inst ws.length base (bodies b ws reg))
    (hm : inst.mems = [ma]) (ht : t.mems[ma]? = some mi) (hr : Memory.Rep mi im)
    (h : PageLimit mi cap)
    (full : b.data ≤ im (.hdr .sp) ∨ cap.getD 65536 < Room.required (im (.hdr .sp))) (x : Cell) :
    Session.Call P host inst t ⟨"push", [.i32 x]⟩ t
      (.done (.values [.i32 (if im (.hdr .sp) < b.data then Status.allocation else .dataLimit).code])) := by
  let f := Frame.forCall inst [.i32 x] []
  have mem : t.mem? f ⟨0⟩ = some (ma, mi) := by
    unfold Store.mem?
    rw [show f.module.mems = [ma] from hm]
    simp [Idx.toNat, ht]
  have eff := push_effect (P := P) (ma := ma) hb h full x
  have steps := Step.cmd_steps (host := host) (ext := []) mem hr (args := [x]) rfl
    (Step.push_safe hb x) (.ordinary eff)
  rw [Step.setMem_restore mem] at steps
  have ok : InvokeOk t (base + Export.push.ordinal) [.i32 x] :=
    hi.invokeOk .push (.cons (.num _) .nil)
  have body := hi.finishes .push (vs := [.i32 x]) rfl (by intro ys eq; cases eq; rfl) steps
  exact Session.Call.invoke (q := ⟨"push", [.i32 x]⟩) ⟨hi.lookup .push, ok⟩ body

theorem push_after_run (hb : build b ws reg cap = .ok m)
    (load : Session.Loaded (profile o) noHost ⟨s, m, as.map .func⟩ v)
    (run : Session.Run (Session.Call (profile o) noHost v.instance_) v.store qs t rs)
    (ht : t.mems[s.mems.length]? = some mi) (hr : Memory.Rep mi im)
    (full : b.data ≤ im (.hdr .sp) ∨ cap.getD 65536 < Room.required (im (.hdr .sp))) (x : Cell) :
    Session.Call (profile o) noHost v.instance_ t ⟨"push", [.i32 x]⟩ u r ↔ u = t ∧
      r = .done (.values [.i32 (if im (.hdr .sp) < b.data then Status.allocation else .dataLimit).code]) := by
  obtain ⟨ok, ext⟩ := run.preserves_noHost load.after
  obtain ⟨mm, hm, hm', h⟩ := limit_of_extend hb load.initialized ok ext
  have eq := Option.some.inj (hm'.symm.trans ht)
  subst mm
  have hi := (Module.ready_allocated hb load.initialized).installed.of_extend ext
  have valid := (Module.checkConfig_iff.mp (Module.build_iff.mp hb).1).1
  have call := push_failed (P := profile o) (host := noHost) valid hi hm ht hr h full x
  exact ⟨fun actual => actual.unique call, fun ⟨eu, er⟩ => eu.symm ▸ er.symm ▸ call⟩

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
