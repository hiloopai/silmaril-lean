module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Stock.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Step.Correspondence.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Thms
import Silmaril.Wasm.Execution.ForthEngine.Thms

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source.Stock.Proofs
open Core Numerics
open Silmaril.Calculi.Forth.Concrete (Prim)

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H}
  {f g : Frame} {ma : Nat} {mi : MemInst} {im : Image} {q q' : Machine.State}
  {p : Prim} {b : Bounds} {ext : Expr} {r : Result} {st : Status}

private theorem ordinary (h : Step.Resident b mi im q) (hp : q.fetch = some (stock p).pair)
    (id : Cell) : Step.stepPlan b im ≠ .external id := by
  intro eq
  have hx : Step.Basic.step.action b im = .inl (.external id) := congrArg Sum.inl eq
  have fetched := ((Step.basic_external_iff h.state h.fits id).mp hx).2
  rw [hp, Option.some.injEq] at fetched
  exact ne_builtin p (Op.tag_injective (congrArg Prod.fst fetched))

private theorem unchanged {out : MemInst} {im' : Image} {plan : Step.Plan}
    (eff : Step.Effect P ma mi im plan out im' st) (he : st ≠ .ok) : out = mi := by
  cases eff <;> first | rfl | contradiction

theorem core_complete (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (h : Step.Resident b mi im q)
    (hb : b.valid) (hp : q.fetch = some (stock p).pair) {permit : Nat → Bool}
    (alloc : Step.Allocator P ma mi permit)
    (src : applyResult q (result b { need := Machine.space mi.pages permit } p q.data) = (q', st)) :
    ∃ out im', Step.Resident b out im' q' ∧ out.pages = max mi.pages (Memory.pagesFor q'.size) ∧
      Steps P host ⟨s, f, expression (Step.stepBody b ext)⟩
        ⟨s.setMem ma out, f, vals [.i32 st.code]⟩ ∧ (st ≠ .ok → s.setMem ma out = s) := by
  let env : Machine.Env := { need := Machine.space mi.pages permit }
  have done : Step.Basic.step.source b env q = .inl (.done (q', st)) := by
    rw [Step.Basic.source, openStep_eq hp, src]
  obtain ⟨out, im', eff, res, pages⟩ :=
    Step.basic_complete h hb rfl alloc rfl (ordinary h hp) done
  refine ⟨out, im', res, pages, Step.step_steps hm h.memory h.live hb (.ordinary eff), ?_⟩
  intro he
  rw [unchanged eff he, Step.setMem_restore hm]

theorem core_sound (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (h : Step.Resident b mi im q)
    (hb : b.valid) (hp : q.fetch = some (stock p).pair)
    (run : Steps P host ⟨s, f, expression (Step.stepBody b ext)⟩ ⟨t, g, r.toAdmin⟩) :
    ∃ permit out im' q' st, Step.Allocator P ma mi permit ∧
      applyResult q (result b { need := Machine.space mi.pages permit } p q.data) = (q', st) ∧
      Step.Resident b out im' q' ∧ out.pages = max mi.pages (Memory.pagesFor q'.size) ∧
      t = s.setMem ma out ∧ g = f ∧ r = .values [.i32 st.code] ∧
      (st ≠ .ok → t = s ∧ q' = q) := by
  have den := (Step.Reflection.step_iff hm h.memory h.live hb
    (fun id he => (ordinary h hp id he).elim)).mp run
  generalize pick : Step.stepPlan b im = plan at den
  cases den with
  | external _ => exact (ordinary h hp _ pick).elim
  | ordinary eff =>
    have act : Step.Basic.step.action b im = .inl plan := congrArg Sum.inl pick
    obtain ⟨permit, alloc, matched⟩ := Step.basic_allocator h hb act eff
    let env : Machine.Env := { need := Machine.space mi.pages permit }
    obtain ⟨u, done, res, pages⟩ := Step.basic_sound (env := env) h rfl act eff matched
    simp only [Step.Basic.source, openStep_eq hp, Sum.inl.injEq, Machine.Action.done.injEq] at done
    refine ⟨permit, _, _, u, _, alloc, done, res, pages, rfl, rfl, rfl, ?_⟩
    intro he
    rw [unchanged eff he, Step.setMem_restore hm]
    rw [← step_eq hp] at done
    exact ⟨rfl, (congrArg Prod.fst done).symm.trans (fault hp (by rw [done]; exact he))⟩

theorem core_fault_iff (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (h : Step.Resident b mi im q)
    (hb : b.valid) (hp : q.fetch = some (stock p).pair) (he : st ≠ .ok) :
    Steps P host ⟨s, f, expression (Step.stepBody b ext)⟩ ⟨t, g, vals [.i32 st.code]⟩ ↔
      t = s ∧ g = f ∧ ∃ permit, Step.Allocator P ma mi permit ∧
        result b { need := Machine.space mi.pages permit } p q.data = .error st := by
  constructor
  · intro run
    obtain ⟨permit, _, _, _, u, alloc, src, _, _, _, frame, value, unchanged⟩ :=
      core_sound (r := .values [.i32 st.code]) hm h hb hp run
    simp [Val.i32] at value
    have eq : st = u := Status.code_injective (eq_of_heq (NumVal.mk.inj value).2)
    subst u
    rw [← step_eq hp] at src
    exact ⟨(unchanged he).1, frame, permit, alloc, (fault_iff hp he).mp (congrArg Prod.snd src)⟩
  · rintro ⟨rfl, rfl, permit, alloc, err⟩
    obtain ⟨_, _, _, _, run, same⟩ :=
      core_complete (host := host) (ext := ext) (q' := q) (st := st) hm h hb hp alloc (by rw [err]; rfl)
    rwa [same he] at run

end Silmaril.Wasm.Execution.ForthEngine.Source.Stock.Proofs
