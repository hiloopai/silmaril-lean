module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Effect
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Instance
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Thms
import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms
import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Wasm.Execution.ForthEngine.Words.Thms
import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Structured.Thms
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Wasm.Behaviour.Refinement.Interpreter

/-! The concrete arithmetic words have unique exits even in an open shared store. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Proofs

open Core Numerics Register Validation

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {is js rest : List Admin} {vs : List Val} {x y : Cell} {mi : ModuleInst}

/-- Every observable exit restores both store and frame and has the same result.
No restriction is placed on other functions in the current store. -/
private def Fixed (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (is : List Admin) : Prop :=
  ∃ r : Result, ∀ {n : Nat} {d : Config H} {out : List Admin}, LabelExit n [] d.code out →
    Steps P host ⟨s, f, is⟩ d → d = ⟨s, f, r.toAdmin⟩

private theorem fixed_result (r : Result) : Fixed P host s f r.toAdmin := by
  refine ⟨r, fun _ run => ?_⟩
  rcases run.cases_head with he | ⟨_, st, _⟩
  · exact he.symm
  · exact (Core.Step.result_stuck r st).elim

private theorem fixed_pre (pre : Forced P host ⟨s, f, is⟩ ⟨s, f, js⟩) (h : Fixed P host s f js) :
    Fixed P host s f is := by
  obtain ⟨r, last⟩ := h
  exact ⟨r, fun e run => last e ((pre.reaches (Abstract.labelExit_stuck e)).mp run)⟩

private theorem fixed_get {i : LocalIdx} (hx : f.local? i = some (some (.i32 x)))
    (h : Fixed P host s f (vals (vs ++ [.i32 x]) ++ rest)) :
    Fixed P host s f (vals vs ++ .plain (.localGet i) :: rest) := by
  have pre := Forced.head (P := P) (host := host) (s := s) (i := .localGet i)
    (vs := vs) (args := []) (rest := rest) (by simp [SingleThreaded.Det.famOf]) trivial
    (.variable (.localGet hx))
  rw [List.append_nil] at pre
  rw [vals_append] at h
  exact fixed_pre pre h

private theorem fixed_bin (op : IntBinOp)
    (hx : f.local? ⟨0⟩ = some (some (.i32 x))) (hy : f.local? ⟨1⟩ = some (some (.i32 y)))
    (next : ∀ z, Fixed P host s f (vals (vs ++ [.i32 z]) ++ rest)) :
    Fixed P host s f (vals vs ++ expression (Providers.binary op) ++ rest) := by
  rw [List.append_assoc]
  refine fixed_get hx (fixed_get hy ?_)
  rw [List.append_assoc]
  have pre {is : List Admin} (h : NumericStep P
      [constI32 x, constI32 y, .plain (.intBinOp .i32 op)] is) :=
    Forced.head (P := P) (host := host) (s := s) (f := f) (i := .intBinOp .i32 op)
      (vs := vs) (args := [.i32 x, .i32 y]) (rest := rest)
      (by simp [SingleThreaded.Det.famOf]) trivial (.numeric h)
  cases h : intBinOp .i32 op x y with
  | ok z =>
    have go := next z
    rw [vals_append] at go
    exact fixed_pre (pre (.intBinOp h)) go
  | error _ =>
    refine fixed_pre (pre (.intBinOpTrap h)) ⟨.trap, fun exit_ run => ?_⟩
    exact (Entry.Invocation.continuation_iff (r := .trap) (Abstract.labelExit_stuck exit_)).mp run

private theorem fixed_assert (hx : f.local? ⟨0⟩ = some (some (.i32 x))) (sx : Signedness) :
    Fixed P host s f (expression (Providers.Word.assert.body sx)) := by
  have arm : Fixed P host s f (expression (if x = 0 then [.unreachable] else [])) := by
    split
    · have pre := Forced.head (P := P) (host := host) (s := s) (f := f) (i := .unreachable)
        (vs := []) (args := []) (rest := []) (by decide) trivial (.parametric .unreachable)
      exact fixed_pre pre (fixed_result .trap)
    · exact fixed_result (.values [])
  obtain ⟨r, last⟩ := arm
  refine fixed_get (vs := []) hx ⟨r, ?_⟩
  rintro n ⟨t, g, code⟩ out exit_ run
  obtain ⟨b, body, h⟩ := (Inversion.Structured.if_iff (bt := .empty) (ps := []) (rs := [])
    (args := []) (yes := []) (no := [.unreachable]) rfl rfl exit_).mp run
  have eq : (⟨t, g, b⟩ : Config H) = ⟨s, f, r.toAdmin⟩ := last h body
  cases eq
  exact congrArg (Config.mk s f) (LabelExit.of_result h)

variable {sx : Signedness} {w : Providers.Word} {xs : List Cell}

private theorem fixed_body (len : xs.length = w.signature.inputs) :
    Fixed P host s (Frame.forCall mi (xs.map Val.i32) []) (expression (w.body sx)) := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> cases w <;>
    simp [Providers.Word.signature, Providers.Word.descriptor] at len
  · exact fixed_result (.values [.i32 (Providers.maximum sx)])
  · exact fixed_assert (x := x) rfl sx
  · exact fixed_bin (vs := []) (rest := expression (Providers.binary (.div sx)))
      (x := x) (y := y) (.rem sx) rfl rfl fun rem =>
        fixed_bin (vs := [.i32 rem]) (rest := []) (x := x) (y := y) (.div sx) rfl rfl fun quot =>
          fixed_result (.values [.i32 rem, .i32 quot])
  · exact fixed_bin (vs := []) (rest := []) (x := x) (y := y) (.div sx) rfl rfl fun quot =>
      fixed_result (.values [.i32 quot])

variable {a : Nat} {dest : Config H} {raw : Result}

theorem provider_finishes_iff (hw : s.funcs[a]? = some ⟨w.signature.defined, mi, .wasm (w.func sx)⟩)
    (len : xs.length = w.signature.inputs) :
    Entry.Finishes P host (invoke s a (Words.operands xs)) dest raw ↔
      dest = ⟨s, {}, raw.toAdmin⟩ ∧ w.spec? sx xs.reverse = some raw := by
  have argc : xs.reverse.length = w.signature.inputs := by simpa only [List.length_reverse] using len
  obtain ⟨r, last⟩ := fixed_body (P := P) (host := host) (s := s) (mi := mi) (sx := sx) argc
  have uniq {q : Result} {d : Config H}
      (run : Entry.Finishes P host (invoke s a (Words.operands xs)) d q) :
      d = ⟨s, {}, q.toAdmin⟩ ∧ q = r := by
    have exits : ResultExits P host (Ty.ofList (List.replicate w.signature.outputs Ty.i32)).length
        ⟨s, Frame.forCall mi (Words.operands xs) [], expression (w.body sx)⟩ :=
      fun st ex => ⟨r, congrArg Config.code (last ex st)⟩
    obtain ⟨hf, hc, _, g, body⟩ := (Entry.Invocation.invoke_result_iff (args := Words.operands xs)
      hw rfl (Words.expand w.signature) (by simp [Words.operands, Ty.length_ofList, len]) exits).mp run
    have he : (⟨d.store, g, q.toAdmin⟩ : Config H) = ⟨s, Frame.forCall mi (Words.operands xs) [], r.toAdmin⟩ :=
      last (LabelExit.result (n := 0) q) body
    have hs : d.store = s := congrArg Config.store he
    have hr : q.toAdmin = r.toAdmin := congrArg Config.code he
    refine ⟨?_, ?_⟩
    · rw [← hs, ← hf, ← hc]
    · simpa only [SingleThreaded.Exec.BehaviourRefinement.codeOutcome?_toAdmin, Option.some.injEq]
        using congrArg SingleThreaded.Exec.codeOutcome? hr
  constructor
  · intro run
    obtain ⟨answer, ha⟩ := (Providers.accepts sx w xs.reverse).mpr argc
    obtain ⟨he, hr⟩ := uniq run
    have ha' := (uniq ⟨Providers.invoke_steps hw ha, rfl⟩).2
    exact ⟨he, (ha'.trans hr.symm) ▸ ha⟩
  · rintro ⟨rfl, ha⟩
    exact ⟨Providers.invoke_steps hw ha, rfl⟩

theorem provider_contract (hw : s.funcs[a]? = some ⟨w.signature.defined, mi, .wasm (w.func sx)⟩)
    (vm : ModuleInst) : Contract P host s vm a w.signature := by
  intro xs u raw len run
  obtain ⟨eq, spec⟩ := (provider_finishes_iff hw len).mp run
  have hs : u = s := congrArg Config.store eq
  subst u
  refine ⟨⟨List.prefix_rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro vs hv
  rcases Providers.result_shape spec with trap | ⟨ys, hey, hy⟩
  · cases hv.symm.trans trap
  · exact ⟨ys.reverse, by simpa [Words.operands] using Result.values.inj (hv.symm.trans hey),
      by simpa only [List.length_reverse] using hy⟩

variable {base i : Nat} {d : Words.Descriptor} {vm : ModuleInst}

theorem providers_contract (h : Providers.Installed sx s base)
    (prefix_ : Providers.addresses base <+: vm.funcs) (hd : Providers.table[i]? = some d)
    (ha : vm.funcs[i]? = some a) : Contract P host s vm a d.sig := by
  obtain ⟨tail, eq⟩ := prefix_
  have hi : i < Providers.words.length := by
    simpa [Providers.table] using (List.getElem?_eq_some_iff.mp hd).1
  let w := Providers.words[i]
  have hw : Providers.words[i]? = some w := List.getElem?_eq_getElem hi
  simp [Providers.table, hw] at hd
  rw [← eq, List.getElem?_append_left (by simpa [Providers.addresses] using hi)] at ha
  simp [Providers.addresses, hw] at ha
  subst a
  subst d
  exact provider_contract (h w) vm

theorem providers_conform {ma : Nat} {mem : MemInst} {im : Image} {b : Bounds} {ready : Bool}
    (h : Providers.Installed sx s base) (prefix_ : Providers.addresses base <+: f.module.funcs) :
    Builtin.Conforms P host s f ma mem im b Providers.table ready := by
  intro d next a check_ addr
  unfold check at check_
  generalize he : lookup Providers.table ready (selector im) = desc at check_
  cases check_
  cases ready <;> simp [lookup] at he
  exact (providers_contract (s := s.setMem ma next) h prefix_ he addr).conforms

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Proofs
