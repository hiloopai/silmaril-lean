module

public import Silmaril.Wasm.Execution.ForthEngine.Providers.Client.Instance
public import Silmaril.Wasm.Execution.ForthEngine.Single.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Providers.Client.Contract

/-! # Installed Forth engines using either arithmetic dictionary -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Providers.Client

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H}
  {sx : Signedness} {base a i : Nat} {e : Single.Engine} {vm : ModuleInst}
  {id : Cell} {d : Words.Descriptor} {xs : List Cell} {dest : Config H} {r : Result}
  {before after : Unit} {reply : Machine.Reply Nat}

theorem ofResult?_replyResult (reply : Machine.Reply Nat) :
    ofResult? (Single.replyResult reply) = some reply :=
  Proofs.ofResult?_replyResult reply

/-- No arithmetic outcome is lost by decoding. -/
theorem replyResult_eq (sx : Signedness) (w : Word) (xs : List Cell) :
    (reply? sx w xs).map Single.replyResult = w.spec? sx xs :=
  Proofs.replyResult_eq sx w xs

theorem provider_iff {w : Word} (hw : words[id.toNat]? = some w) :
    provider sx before id xs after reply ↔
      after = before ∧ w.spec? sx xs = some (Single.replyResult reply) :=
  Proofs.provider_iff hw

theorem provider_at (w : Word) :
    provider sx before (BitVec.ofNat 32 w.index) xs after reply ↔
      after = before ∧ w.spec? sx xs = some (Single.replyResult reply) :=
  provider_iff (by cases w <;> rfl)

theorem accepts (sx : Signedness) (id : Cell) (xs : List Cell) :
    (∃ r, run? sx id xs = some r) ↔
      ∃ d, table[id.toNat]? = some d ∧ xs.length = d.sig.inputs :=
  Proofs.accepts sx id xs

theorem total (hd : table[id.toNat]? = some d) (len : xs.length = d.sig.inputs) :
    ∃ r, provider sx before id xs before r := by
  obtain ⟨r, h⟩ := (accepts sx id xs).mpr ⟨d, hd, len⟩
  exact ⟨r, rfl, h⟩

theorem unique {other : Unit} {q : Machine.Reply Nat}
    (h : provider sx before id xs after reply) (k : provider sx before id xs other q) :
    after = other ∧ reply = q :=
  ⟨h.1.trans k.1.symm, Option.some.inj (h.2.symm.trans k.2)⟩

theorem result_shape (hd : table[id.toNat]? = some d) (hr : run? sx id xs = some reply) :
    reply = .trap ∨ ∃ ys, reply = .values ys ∧ ys.length = d.sig.outputs :=
  Proofs.result_shape hd hr

/-- An imported word is at offset `i` within the provider's allocation. -/
theorem resolve_index (hp : addresses base <+: vm.funcs) (hd : table[i]? = some d) :
    ∃ w, words[i]? = some w ∧ w.index = i ∧ w.descriptor = d ∧ vm.funcs[i]? = some (base + i) :=
  Proofs.resolve_index hp hd

/-- The arithmetic client uses declaration order on both sides of the ABI. -/
theorem finishes_iff (inst : inv sx base s) (hp : addresses base <+: vm.funcs)
    (hd : table[id.toNat]? = some d) (ha : vm.funcs[id.toNat]? = some a) (len : xs.length = d.sig.inputs) :
    Entry.Finishes P host (invoke s a (xs.map Val.i32)) dest r ↔
      dest = ⟨s, {}, r.toAdmin⟩ ∧ ∃ reply, run? sx id xs = some reply ∧ Single.replyResult reply = r :=
  Proofs.finishes_iff inst hp hd ha len

/-- The invariant checks only the four provider functions. Memory growth and
stack commits preserve it. No other provider assumption is needed. -/
theorem contract (ht : e.words = table) (hp : addresses base <+: e.instance_.funcs) :
    Single.Contract P host e view (inv sx base) (provider sx) :=
  Proofs.contract ht hp

end Silmaril.Wasm.Execution.ForthEngine.Providers.Client
