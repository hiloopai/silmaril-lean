module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Defs
public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Thms
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Wasm.Execution.Core.InversionHost.Thms
import Silmaril.Wasm.Execution.Core.Typing.Store
import Silmaril.Wasm.Logic.Hoare.Thms

/-! # Divergence at direct calls and installed Wasm bodies -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
open Core Numerics Validation

variable {H : Type} {P : Profile} {host : HostSemantics H}
variable {s : Store H} {f g : Frame}

/-- A pending call has exactly its arguments, or the active callee frame.
Tail calls can change the arity even though the initial call is nullary. -/
private inductive Pending (s : Store H) : List Admin → Prop where
  | call {vs : List Val} {a : Nat} {c : Admin} {fi : FuncInst H} {ps rs : Ty (.list .val)}
      (hc : c.IsCallRef) (hf : s.funcs[a]? = some fi) (he : Expand fi.type (.func ps rs))
      (hn : vs.length = ps.length) : Pending s (vals vs ++ [.ref (.func a), c])
  | frame {n F b} : Pending s [.frame n F b]

private theorem noResult (r : Result) (h : Diverges P host ⟨s, f, r.toAdmin⟩) : False :=
  Step.result_stuck r (InfiniteTrace.unfold h).choose_spec.1

private theorem changeCaller {is : List Admin} (hp : Pending s is)
    (h : Diverges P host ⟨s, f, is⟩) : Diverges P host ⟨s, g, is⟩ := by
  let I (c : Config H) := c.frame = g ∧ Pending c.store c.code ∧
    Diverges P host ⟨c.store, f, c.code⟩
  refine InfiniteTrace.coinduct I ?_ ⟨rfl, hp, h⟩
  rintro ⟨t, _, body⟩ ⟨rfl, pending, div⟩
  obtain ⟨d, st, hd⟩ := InfiniteTrace.unfold div
  cases pending with
  | @call vs a c fi ps rs hc hf he hn =>
    cases code : fi.code with
    | wasm fn =>
      rw [st.callRef_wasm_inv_exact hc hf code he hn] at hd
      exact ⟨_, .callRefFunc hc hf he hn code, rfl, .frame, hd⟩
    | host hh =>
      obtain ⟨us, args, _, _, hv, he', hn', answer⟩ := st.callRef_host_inv hc hf code
      cases Expand.func_eq he he'
      obtain ⟨rfl, rfl⟩ := List.append_inj' (show [] ++ vs = us ++ args from hv) (hn.trans hn'.symm)
      rcases answer with ⟨_, r, _, rfl⟩ | ⟨hostDiv, _⟩
      · exact (noResult r hd).elim
      · exact ⟨_, .callRefHostDiv hc hf he hn code hostDiv, rfl, .call hc hf he hn, div⟩
  | @frame n F b =>
    rcases st.frame_inv with ⟨_, _, _, inner, rfl⟩ | ⟨_, exit, rfl⟩
    · exact ⟨_, .ctxtFrame inner, rfl, .frame, hd⟩
    cases exit with
    | vals | ret => exact (noResult (.values _) hd).elim
    | trap | returnCallNull => exact (noResult .trap hd).elim
    | throw a => exact (noResult (.throw a) hd).elim
    | returnCallAddr hc hf he hn =>
      exact ⟨_, .returnCallRefFrameAddr hc hf he hn, rfl,
        .call (Logic.Hoare.isCallRef_retToCallIn F.module hc) hf he hn, hd⟩

theorem call_div_iff {mi : ModuleInst} {idx : FuncIdx} {addr : Nat} {ready : Store H → Prop}
    (ok : StepOK P host mi idx addr ready) (hs : ready s) (hf : f.module = mi) :
    Diverges P host ⟨s, f, [.plain (.call idx)]⟩ ↔ Diverges P host (invoke s addr []) := by
  obtain ⟨fi, lookup, sig⟩ := ok.bound s hs
  have hx : f.module.funcs[idx.toNat]? = some addr := hf ▸ ok.index
  have hp : Pending s [.ref (.func addr), .callRefType fi.type] :=
    .call (vs := []) trivial lookup sig rfl
  simp only [invoke, lookup, Option.map_some, Option.getD_some]
  constructor
  · intro h
    obtain ⟨_, st, hd⟩ := InfiniteTrace.unfold h
    rw [Step.call_inv_of hx lookup st] at hd
    exact changeCaller hp hd
  · exact fun h => InfiniteTrace.fold (.call hx lookup) (changeCaller hp h)

/-- Once the body can only exit with a result, neither the enclosing
label nor the function frame can introduce a divergent continuation. -/
theorem invoke_div_iff {a : Nat} {fi : FuncInst H} {fn : Func} {ps rs : Ty (.list .val)}
    {args : List Val} (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm fn)
    (sig : Expand fi.type (.func ps rs)) (argc : args.length = ps.length)
    (exits : ResultExits P host rs.length
      ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩) :
    Diverges P host (invoke s a args) ↔
      Diverges P host ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩ := by
  simp only [invoke, lookup, Option.map_some, Option.getD_some]
  constructor
  · intro h
    obtain ⟨_, first, hd⟩ := InfiniteTrace.unfold h
    rw [Step.callRef_wasm_inv_exact (r := .callRefType fi.type) trivial lookup code sig argc first] at hd
    rcases Abstract.diverges_frame_seq_split (ws := []) (rest := []) hd with
      inside | ⟨⟨t, g, b⟩, run, stuck, tail⟩
    · exact inside
    obtain ⟨_, st, more⟩ := InfiniteTrace.unfold tail
    rcases st.frame_inv with ⟨_, _, _, label, rfl⟩ | ⟨_, exit, _⟩
    swap
    · exact (Abstract.frameExit_label exit rfl).elim
    rcases label.label_inv with ⟨_, _, _, inner, _⟩ | ⟨mid, lab, he⟩
    · exact (stuck _ inner).elim
    cases he
    obtain ⟨r, hb⟩ := exits run lab
    change b = _ at hb
    subst b
    obtain rfl := lab.of_result
    obtain ⟨_, st, last⟩ := InfiniteTrace.unfold more
    rcases st.frame_inv with ⟨_, _, _, inner, _⟩ | ⟨_, exit, rfl⟩
    · exact (Step.result_stuck r inner).elim
    · obtain ⟨rfl, _⟩ := exit.of_result
      exact (noResult r last).elim
  · exact fun h => InfiniteTrace.fold (.callRefFunc trivial lookup sig argc code) h.label.frame

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
