module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Bytes.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Device.Instance.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Device.Memory.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Device.Execution
public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.State
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Invoke
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Contract
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Session

/-! # Stateful Forth imports, from emitted bytes to repeated execution -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {vm : ModuleInst}
  {n base addr : Nat} {d : State} {f g : Frame} {r : Result} {rs : List Session.Reply}

/-! ## Initialization and changes to the surrounding store -/

theorem table_ok : Words.check table = .ok () := by
  simp only [table, words, Words.check, List.map_cons, List.map_nil, Words.Descriptor.key,
    String.toLower, String.map_eq_internal]
  rfl

theorem index_eq (w : Word) : table[w.index]? = some w.descriptor := by cases w <;> rfl

theorem initial_live (hn : valid n) (s : Store H) :
    Live n s.funcs.length s.mems.length (initStore n s) State.zero :=
  Proofs.initial_live hn s

/-- Extending the function space and retaining this memory suffices to reuse the provider. -/
theorem live_transport (live : Live n base addr s d) (hf : s.funcs <+: t.funcs)
    (hm : t.mems[addr]? = s.mems[addr]?) : Live n base addr t d :=
  Proofs.live_transport live hf hm

theorem Live.setMem (live : Live n base addr s d) {ma : Nat} (hne : ma ≠ addr) (mi : MemInst) :
    Live n base addr (s.setMem ma mi) d :=
  live_transport live (List.prefix_refl _) (List.getElem?_set_ne hne)

theorem Live.initialize (live : Live n base addr s d) (vm : ModuleInst) (count : Nat) :
    Live n base addr (Register.installed s vm count) d :=
  live_transport live (List.prefix_refl _) rfl

/-- A new private memory at the end of the store cannot alias this one. -/
theorem Live.disjoint_fresh (live : Live n base addr s d) (hm : vm.mems = [s.mems.length]) :
    addr ∉ vm.mems := by
  obtain ⟨_, ha, _⟩ := live.memory
  simp [hm, Nat.ne_of_lt (List.getElem?_eq_some_iff.mp ha).1]

theorem import_installed (live : Live n base addr s d) (hp : addresses base <+: vm.funcs) :
    Words.Installed s vm table :=
  Proofs.import_installed live hp

/-! ## Word ABI and exact store changes -/

theorem accepts (w : Word) (xs : List Cell) :
    (∃ q : Call, q.word = w ∧ q.args = xs) ↔ xs.length = w.signature.inputs :=
  Proofs.accepts w xs

theorem output_arity (q : Call) {xs : List Cell} (h : (step n d q).2 = some xs) :
    xs.length = q.word.signature.outputs :=
  Proofs.output_arity q h

theorem trap_unchanged {q : Call} (h : (step n d q).2 = none) :
    (step n d q).1 = d ∧ post n addr s q = s :=
  Proofs.trap_unchanged h

theorem post_local (q : Call) :
    post n addr s q = s ∨ ∃ mi, post n addr s q = s.setMem addr mi :=
  Proofs.post_local q

theorem post_live (live : Live n base addr s d) (q : Call) :
    Live n base addr (post n addr s q) (step n d q).1 :=
  Proofs.post_live live q

theorem index_call {j : Nat} {desc : Words.Descriptor} {xs : List Cell}
    (hd : table[j]? = some desc) (hlen : xs.length = desc.sig.inputs) :
    ∃ q : Call, q.word.index = j ∧ q.word.descriptor = desc ∧ q.args = xs :=
  Proofs.index_call hd hlen

theorem invoke_ok (live : Live n base addr s d) (q : Call) :
    InvokeOk s (base + q.word.index) (q.args.map Val.i32) :=
  Proofs.invoke_ok live q

theorem post_ok (live : Live n base addr s d) (ok : StoreOk s) (q : Call) :
    StoreOk (post n addr s q) :=
  Proofs.post_ok live ok q

theorem preserves (q : Call) (disjoint : addr ∉ vm.mems) :
    Words.Preserves vm s (post n addr s q) :=
  Proofs.preserves q disjoint

theorem registration_kept {count : Nat} {ready : Bool} (reg : Register.Rep s vm count ready)
    (q : Call) : Register.Rep (post n addr s q) vm count ready := by
  rcases post_local (n := n) (addr := addr) (s := s) q with h | ⟨_, h⟩ <;> rw [h]
  · exact reg
  · exact reg.preserve rfl

/-! ## Calls in any profile, with any host and unrelated functions -/

theorem invoke_steps (live : Live n base addr s d) (q : Call) :
    Steps P host (q.source s base)
      ⟨post n addr s q, {}, (result (step n d q).2).toAdmin⟩ :=
  Proofs.invoke_steps live q

/-- Exact result, frame and store, also when the call traps. -/
theorem finishes_iff (live : Live n base addr s d) (q : Call) {dest : Config H} {r : Result} :
    Entry.Finishes P host (q.source s base) dest r ↔
      dest = ⟨post n addr s q, {}, (result (step n d q).2).toAdmin⟩ ∧ r = result (step n d q).2 :=
  Proofs.finishes_iff live q

theorem not_diverges (live : Live n base addr s d) (q : Call) :
    ¬ Diverges P host (q.source s base) :=
  Proofs.not_diverges live q

/-- The caller may import the word at any index. -/
theorem call_iff (live : Live n base addr s d) (q : Call) {x : FuncIdx}
    (hx : f.module.funcs[x.toNat]? = some (base + q.word.index)) :
    Steps P host ⟨s, f, vals (q.args.map Val.i32) ++ [.plain (.call x)]⟩ ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ t = post n addr s q ∧ r = result (step n d q).2 :=
  Proofs.call_iff live q hx

theorem callRef_iff (live : Live n base addr s d) (q : Call) {cr : Admin} (hc : cr.IsCallRef) :
    Steps P host ⟨s, f, vals (q.args.map Val.i32) ++ [.ref (.func (base + q.word.index)), cr]⟩
        ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ t = post n addr s q ∧ r = result (step n d q).2 :=
  Proofs.callRef_iff live q hc

/-- A registered slot and the matching function type suffice for the indirect call. -/
theorem registered_iff (live : Live n base addr s d) (q : Call) {j count : Nat} {ty : TypeIdx}
    (reg : Register.Rep s f.module count true) (hj : j < count)
    (hx : f.module.funcs[j]? = some (base + q.word.index))
    (ht : f.module.types[ty.toNat]? = some q.word.signature.defined) :
    Steps P host ⟨s, f, vals (q.args.map Val.i32) ++ expression (Register.callCode j ty)⟩
        ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ t = post n addr s q ∧ r = result (step n d q).2 :=
  Proofs.registered_iff live q reg hj hx ht

/-- Every invocation selected from the import prefix preserves the engine and
leaves the provider ready for another call, including after a trap. -/
theorem provider_preserves (live : Live n base addr s d) (hp : addresses base <+: vm.funcs)
    (disjoint : addr ∉ vm.mems) {j a : Nat} {desc : Words.Descriptor} {xs : List Cell} {dest : Config H}
    (hd : table[j]? = some desc) (hx : vm.funcs[j]? = some a) (hlen : xs.length = desc.sig.inputs)
    (run : Entry.Finishes P host (invoke s a (xs.map Val.i32)) dest r) :
    Words.Preserves vm s dest.store ∧ ∃ d', Live n base addr dest.store d' :=
  Proofs.provider_preserves live hp disjoint hd hx hlen run

/-! ## Named sessions -/

theorem named_iff (live : Live n base addr s d) (q : Call) {r : Session.Reply} :
    named P host base addr s q t r ↔ t = post n addr s q ∧ r = reply (step n d q).2 :=
  Proofs.named_iff live q

theorem exact_calls (P : Profile) (host : HostSemantics H) (n base addr : Nat) :
    Session.Exact (transition n) (named P host base addr) (fun d s => Live n base addr s d) :=
  Proofs.exact_calls P host n base addr

theorem executes_iff (live : Live n base addr s d) (qs : List Call) :
    Session.Run (Session.Call P host (modInst base addr)) s (qs.map Call.request) t rs ↔
      t = posts n addr s qs ∧ rs = (session n d qs).2.map reply :=
  Proofs.executes_iff live qs

theorem posts_live (live : Live n base addr s d) (qs : List Call) :
    Live n base addr (posts n addr s qs) (session n d qs).1 :=
  Proofs.posts_live live qs

theorem posts_preserve (disjoint : addr ∉ vm.mems) (qs : List Call) :
    Words.Preserves vm s (posts n addr s qs) :=
  Proofs.posts_preserve disjoint qs

/-- Decode, instantiate once, then call by export name. Both the entire reply
list and the entire final Core store are determined. See `emit_ok_iff` for emission. -/
theorem bytes_session_iff {bs : ByteArray} (h : emit n = .ok bs) (qs : List Call) :
    (∃ m inst, Binary.Core.decode? bs = some m ∧ Entry.ReadyAfter P host ⟨s, m, []⟩ inst ∧
      Session.Run (Session.Call P host inst.instance_) inst.store (qs.map Call.request) t rs) ↔
      t = posts n s.mems.length (initStore n s) qs ∧ rs = (session n State.zero qs).2.map reply :=
  Proofs.bytes_session_iff h qs

end Silmaril.Wasm.Execution.ForthEngine.Device
