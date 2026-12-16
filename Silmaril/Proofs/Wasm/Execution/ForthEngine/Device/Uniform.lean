module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Instance.Defs
public import Silmaril.Wasm.SingleThreaded.Determinism.Head
public import Silmaril.Wasm.SingleThreaded.Profile
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Execution.ForthEngine.Words.Thms

/-! The device never invokes any other function or reads the numeric profile.
Only reachable code needs to be restricted. Other functions in the store,
in particular an engine using memory.grow, may contain arbitrary code. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Proofs

open Core Numerics SingleThreaded SingleThreaded.Det

variable {H : Type} {P Q : Profile} {host host' : HostSemantics H} {c d : Config H}

private def deviceOp : Instr → Prop
  | .intConst .. | .floatConst .. | .vecConst .. | .localGet .. | .unreachable
  | .intBinOp .. | .intRelOp .. | .intLoad _ none .. | .intStore _ none .. => True
  | .if_ _ yes no => yes = [] ∧ no = [.unreachable]
  | .block _ body => body = [] ∨ body = [.unreachable]
  | _ => False

/-- No branch instruction can reach a label continuation in this fragment. -/
private inductive Local : Admin → Prop where
  | plain {i} (h : deviceOp i) : Local (.plain i)
  | ref {r} : Local (.ref r)
  | trap : Local .trap
  | label {n cont body} (h : ∀ a ∈ body, Local a) : Local (.label n cont body)
  | frame {n f body} (h : ∀ a ∈ body, Local a) : Local (.frame n f body)

private def LocalCode (is : List Admin) : Prop := ∀ a ∈ is, Local a

private theorem local_plain {i} : Local (.plain i) ↔ deviceOp i :=
  ⟨fun | .plain h => h, .plain⟩

private theorem local_label {n cont body} : Local (.label n cont body) ↔ LocalCode body :=
  ⟨fun | .label h => h, .label⟩

private theorem local_frame {n f body} : Local (.frame n f body) ↔ LocalCode body :=
  ⟨fun | .frame h => h, .frame⟩

private theorem local_handler {n cs body} : ¬ Local (.handler n cs body) := by intro h; cases h

private theorem local_val (v : Val) : Local v.toAdmin := by
  rcases v with ⟨⟨_ | _⟩, _⟩ | _ | _ <;> first | exact .plain trivial | exact .ref

private theorem local_vals (vs : List Val) : LocalCode (vals vs) := by
  intro a h
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
  exact local_val v

private theorem local_nil : LocalCode [] := by simp [LocalCode]

private theorem local_cons {a as} : LocalCode (a :: as) ↔ Local a ∧ LocalCode as := by
  simp [LocalCode]

private theorem local_one {a} (h : Local a) : LocalCode [a] :=
  local_cons.mpr ⟨h, local_nil⟩

private theorem local_append {is js} : LocalCode (is ++ js) ↔ LocalCode is ∧ LocalCode js := by
  simp [LocalCode, or_imp, forall_and]

private theorem local_not_call {a : Admin} (h : a.IsCallRef ∨ a.IsReturnCallRef) : ¬ Local a := by
  intro ha
  cases ha <;> simp only [Admin.IsCallRef, Admin.IsReturnCallRef, or_self] at h
  case plain i hi => cases i <;> first | exact hi | exact h.elim id id

private theorem numeric {is js : List Admin} (h : NumericStep P is js) (hc : LocalCode is) :
    NumericStep Q is js ∧ LocalCode js := by
  cases h <;> simp only [local_cons, local_plain, deviceOp, false_and, and_false] at hc
  case intBinOp h => exact ⟨.intBinOp h, local_one (.plain trivial)⟩
  case intBinOpTrap h => exact ⟨.intBinOpTrap h, local_one .trap⟩
  case intRelOp => exact ⟨.intRelOp, local_one (.plain trivial)⟩

private theorem memory_step (h : MemoryStep P c d) (hc : LocalCode c.code) :
    MemoryStep Q c d ∧ LocalCode d.code := by
  cases h <;> simp only [local_cons, local_plain, deviceOp, false_and, and_false] at hc
  case loadIntVal hm hl => exact ⟨.loadIntVal hm hl, local_one (.plain trivial)⟩
  case storeIntVal hm hs => exact ⟨.storeIntVal hm hs, local_nil⟩
  case loadIntOob hm ho => exact ⟨.loadIntOob hm ho, local_one .trap⟩
  case storeIntOob hm ho => exact ⟨.storeIntOob hm ho, local_one .trap⟩

private theorem local_step (h : Step P host c d) (hc : LocalCode c.code) :
    Step Q host' c d ∧ LocalCode d.code := by
  induction h with
  | numeric h =>
    obtain ⟨h, hd⟩ := numeric (Q := Q) h hc
    exact ⟨.numeric h, hd⟩
  | memory h =>
    obtain ⟨h, hd⟩ := memory_step (Q := Q) h hc
    exact ⟨.memory h, hd⟩
  | «variable» h =>
    refine ⟨.variable h, ?_⟩
    cases h <;> simp only [local_cons, local_plain, deviceOp, false_and, and_false] at hc
    exact local_one (local_val _)
  | parametric h =>
    refine ⟨.parametric h, ?_⟩
    cases h <;> simp only [local_cons, local_plain, deviceOp, false_and, and_false] at hc
    exact local_one .trap
  | vector h | table h | reference h | aggregate h =>
    cases h <;> simp only [local_append, local_cons, local_plain, deviceOp, false_and, and_false] at hc
  | ctxtInstrs h ne ih =>
    simp only [local_append] at hc ⊢
    obtain ⟨h, hd⟩ := ih hc.1.2
    exact ⟨.ctxtInstrs h ne, ⟨hc.1.1, hd⟩, hc.2⟩
  | ctxtLabel h ih =>
    simp only [local_cons, local_label, local_nil, and_true] at hc ⊢
    obtain ⟨h, hd⟩ := ih hc
    exact ⟨.ctxtLabel h, hd⟩
  | ctxtFrame h ih =>
    simp only [local_cons, local_frame, local_nil, and_true] at hc ⊢
    obtain ⟨h, hd⟩ := ih hc
    exact ⟨.ctxtFrame h, hd⟩
  | labelVals => exact ⟨.labelVals, local_vals _⟩
  | frameVals hn => exact ⟨.frameVals hn, local_vals _⟩
  | ifTrue h =>
    refine ⟨.ifTrue h, ?_⟩
    simp only [local_cons, local_plain, deviceOp, local_nil, and_true] at hc ⊢
    exact .inl hc.2.1
  | ifFalse =>
    refine ⟨.ifFalse, ?_⟩
    simp only [local_cons, local_plain, deviceOp, local_nil, and_true] at hc ⊢
    exact .inr hc.2.2
  | block hb hn =>
    refine ⟨.block hb hn, ?_⟩
    simp only [local_cons, local_append, local_label, local_plain, deviceOp,
      local_nil, and_true] at hc ⊢
    refine ⟨hc.1, ?_⟩
    rcases hc.2 with rfl | rfl
    · exact local_nil
    · exact local_one (.plain trivial)
  | trapInstrs ne => exact ⟨.trapInstrs ne, local_one .trap⟩
  | trapLabel => exact ⟨.trapLabel, local_one .trap⟩
  | trapFrame => exact ⟨.trapFrame, local_one .trap⟩
  | callRefNull h | callRefFunc h _ _ _ _ | callRefHost h _ _ _ _ _ | callRefHostDiv h _ _ _ _ _ =>
    simp only [local_cons, local_append, local_not_call (.inl h), false_and, and_false] at hc
  | returnCallRefLabel h | returnCallRefFrameNull h | returnCallRefFrameAddr h _ _ _ =>
    simp only [local_cons, local_append, local_label, local_frame, local_not_call (.inr h),
      false_and, and_false] at hc
  | _ =>
    simp only [throwing, local_append, local_cons, local_plain, deviceOp, local_frame,
      local_label, local_handler, false_and, and_false] at hc

private theorem local_steps (h : Steps P host c d) (hc : LocalCode c.code) :
    Steps Q host' c d ∧ LocalCode d.code := by
  induction h with
  | refl => exact ⟨.refl, hc⟩
  | tail _ t ih =>
    obtain ⟨tail, hd⟩ := local_step (Q := Q) (host' := host') t ih.2
    exact ⟨ih.1.tail tail, hd⟩

private theorem local_diverges (h : Diverges P host c) (hc : LocalCode c.code) :
    Diverges Q host' c := by
  apply InfiniteTrace.of_map id (fun c : Config H => LocalCode c.code) ?_ hc h
  intro a b ha hs
  obtain ⟨hs, hb⟩ := local_step (Q := Q) (host' := host') hs ha
  exact ⟨b, hs, hb, rfl⟩

variable {s : Store H} {a n base addr : Nat} {w : Word} {vs : List Val}

/-- Invert the only call before applying the instruction invariant. -/
private theorem invoke_step (hf : s.funcs[a]? = some (w.instance_ n base addr))
    (argc : vs.length = w.signature.inputs) (h : Step P host (invoke s a vs) c) :
    Step Q host' (invoke s a vs) c ∧ LocalCode c.code := by
  let ps := Validation.Ty.ofList (List.replicate w.signature.inputs Validation.Ty.i32)
  have he := Words.expand w.signature
  have hn : vs.length = ps.length := by simpa [ps, Validation.Ty.length_ofList] using argc
  have eq := Step.callRef_wasm_inv_exact (r := .callRefType _) trivial hf rfl he hn h
  subst c
  refine ⟨.callRefFunc (c := .callRefType _) trivial hf he hn rfl, ?_⟩
  cases w <;> simp [expression, Word.func, Word.body, addressCode, local_cons,
    local_frame, local_label, local_plain, deviceOp, local_nil]

theorem uniform_steps (hf : s.funcs[a]? = some (w.instance_ n base addr))
    (argc : vs.length = w.signature.inputs) (h : Steps P host (invoke s a vs) d) :
    Steps (profile neverFail) noHost (invoke s a vs) d := by
  rcases h.cases_head with rfl | ⟨c, step, tail⟩
  · exact .refl
  · obtain ⟨step, hc⟩ := invoke_step (Q := profile neverFail) (host' := noHost) hf argc step
    exact .head step (local_steps tail hc).1

theorem uniform_diverges (hf : s.funcs[a]? = some (w.instance_ n base addr))
    (argc : vs.length = w.signature.inputs) (h : Diverges P host (invoke s a vs)) :
    Diverges (profile neverFail) noHost (invoke s a vs) := by
  obtain ⟨c, step, tail⟩ := InfiniteTrace.unfold h
  obtain ⟨step, hc⟩ := invoke_step (Q := profile neverFail) (host' := noHost) hf argc step
  exact InfiniteTrace.fold step (local_diverges tail hc)

end Silmaril.Wasm.Execution.ForthEngine.Device.Proofs
