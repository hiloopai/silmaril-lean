module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.Invocation
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Allocation

/-! Transport machine actions across a projection of the provider's world. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Single.Proofs

open Core Numerics SingleThreaded.Det

variable {H W : Type} {P : Profile} {host : HostSemantics H} {e : Engine}
  {view : Store H → W} {inv : Store H → Prop} {provider : Machine.Provider W Nat}
  {x y : State W} {s t : Store H} {mi : MemInst} {im : Image} {op : Step.Basic} {r : Result}

open Machine (Action Handles Reply Request)
open Builtin.Source (Provider requested returns)

theorem transport {V : Type} {p : Machine.Provider W Nat} {p' : Machine.Provider V Nat}
    {a : Action} {c d : Machine.Config W} {v : V} {sig : Machine.Signal Nat}
    (run : Handles p c a d sig) (R : W → V → Prop) (start : R c.world v)
    (call : ∀ req, a = .external req → ∀ w reply,
      (∀ ys, reply = .values ys → ys.length = req.outputs) →
      p c.world req.id req.args w reply → ∃ u, p' v req.id req.args u reply ∧ R w u) :
    ∃ u, Handles p' ⟨c.state, c.pages, v⟩ a ⟨d.state, d.pages, u⟩ sig ∧ R d.world u := by
  cases run with
  | «local» r => exact ⟨v, .local r, start⟩
  | values h len =>
    obtain ⟨u, invoke, keep⟩ := call _ rfl _ _ (by simpa using len) h
    exact ⟨u, .values invoke len, keep⟩
  | trap h =>
    obtain ⟨u, invoke, keep⟩ := call _ rfl _ _ (by simp) h
    exact ⟨u, .trap invoke, keep⟩
  | thrown h =>
    obtain ⟨u, invoke, keep⟩ := call _ rfl _ _ (by simp) h
    exact ⟨u, .thrown invoke, keep⟩

private theorem reply_injective : Function.Injective replyResult := by
  intro a b eq
  cases a <;> cases b <;> simp [replyResult] at eq ⊢
  · exact (List.map_inj_right (f := Val.i32) (fun _ _ h => by cases h; rfl)).mp eq
  · exact eq

variable {id : Cell} {d : Words.Descriptor} {out : Option MemInst} {req : Request}

private theorem accepted_word
    (pre : Machine.preflight e.bounds (Builtin.Source.env e.words x.ready mi out) x.vm id = .ok req) :
    ∃ d, e.words[req.id.toNat]? = some d ∧ req.args.length = d.sig.inputs := by
  obtain ⟨eq, sig, _⟩ := Machine.preflight_ok pre
  rw [eq]
  simp [Builtin.Source.env, Builtin.arity, Builtin.lookup, Option.map_eq_some_iff] at sig
  obtain ⟨d, entry, inp, _⟩ := sig
  exact ⟨d, entry.2, inp.symm⟩

theorem dispatch_pre {b : Bounds} {env : Machine.Env} {q : Machine.State}
    (h : Machine.dispatch b env q .builtin id = .external req) :
    Machine.preflight b env q id = .ok req := by
  simp only [Machine.dispatch] at h
  split at h
  · cases h
  · cases h; assumption

theorem provider_forward (ct : Contract P host e view inv provider) (old : Rep e view inv x s)
    (hb : e.bounds.valid) (h : Step.Resident e.bounds mi im x.vm)
    (res : Step.Reserve P e.ma mi (requested e.bounds e.words x.ready x.vm id) out)
    (pre : Machine.preflight e.bounds (Builtin.Source.env e.words x.ready mi out) x.vm id = .ok req)
    {w : W} {reply : Reply Nat} (arity : ∀ ys, reply = .values ys → ys.length = req.outputs)
    (call : provider x.world req.id req.args w reply) :
    ∃ u, Provider P host e.ma (out.getD mi) x.vm (s, frame e .step) req.id req.args u reply ∧
      inv u.1 ∧ view u.1 = w := by
  obtain ⟨d, entry, len⟩ := accepted_word pre
  obtain ⟨addr, bound, _⟩ := old.linked.installed _ _ entry
  let reserved := out.getD mi
  obtain ⟨hi, hw⟩ := ct.memory reserved old.invariant
  rw [← old.world, ← hw] at call
  obtain ⟨t, run, project⟩ := ct.forward hi entry bound len call
  obtain ⟨post, hp, _⟩ := ct.backward hi entry bound len run
  have actual : returns P host (s.setMem e.ma reserved) (frame e .step)
      req.id req.args t (replyResult reply) := ⟨addr, bound, run, hp.1⟩
  cases reply with
  | trap => exact ⟨_, .trap actual, post, project⟩
  | thrown a => exact ⟨_, .thrown actual, post, project⟩
  | values ys =>
    obtain ⟨next, m, eq, written⟩ := Builtin.Source.write_total (ys := ys.reverse)
      hb h.state h.fits h.memory h.live res pre (by simpa using arity ys rfl)
    have wr : Builtin.Source.written x.vm req.args ys.reverse reserved = some m := by
      simpa [reserved, eq] using written
    have values : returns P host (s.setMem e.ma reserved) (frame e .step) req.id req.args
        t (.values (Words.operands ys.reverse)) := by simpa [Words.operands, replyResult] using actual
    have lifted := Provider.values values wr
    rw [List.reverse_reverse] at lifted
    obtain ⟨valid, vw⟩ := ct.memory m post
    exact ⟨_, lifted, valid, vw.trans project⟩

private theorem project (ct : Contract P host e view inv provider) (old : Rep e view inv x s)
    (entry : e.words[req.id.toNat]? = some d) (len : req.args.length = d.sig.inputs)
    {m : MemInst} {reply : Reply Nat}
    (actual : returns P host (s.setMem e.ma m) (frame e .step)
      req.id req.args t (replyResult reply)) :
    inv t ∧ provider x.world req.id req.args (view t) reply := by
  obtain ⟨hi, hw⟩ := ct.memory m old.invariant
  obtain ⟨_, bound, run, _⟩ := actual
  obtain ⟨post, _, _, call, eq⟩ := ct.backward hi entry bound len run
  rw [reply_injective eq, hw, old.world] at call
  exact ⟨post, call⟩

theorem provider_backward (ct : Contract P host e view inv provider) (old : Rep e view inv x s)
    (pre : Machine.preflight e.bounds (Builtin.Source.env e.words x.ready mi out) x.vm id = .ok req)
    {u : Store H × Frame} {reply : Reply Nat}
    (call : Provider P host e.ma (out.getD mi) x.vm (s, frame e .step) req.id req.args u reply) :
    inv u.1 ∧ provider x.world req.id req.args (view u.1) reply := by
  obtain ⟨d, entry, len⟩ := accepted_word pre
  cases call with
  | trap run => exact project ct old entry len run
  | thrown run => exact project ct old entry len run
  | @values _ _ _ _ _ ys m run _ =>
    obtain ⟨post, reply⟩ := project (reply := .values ys.reverse) ct old entry len run
    obtain ⟨valid, eq⟩ := ct.memory m post
    exact ⟨valid, eq.symm ▸ reply⟩

end Silmaril.Wasm.Execution.ForthEngine.Single.Proofs
