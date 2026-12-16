module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Providers.Client.Replies
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Providers

/-! A provider contract for calls from every installed instance. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Providers.Client.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H}
  {sx : Signedness} {base a : Nat} {e : Single.Engine} {vm : ModuleInst}
  {id : Cell} {d : Words.Descriptor} {xs : List Cell} {dest : Config H} {r : Result}

theorem finishes_iff (inst : inv sx base s) (hp : addresses base <+: vm.funcs)
    (hd : table[id.toNat]? = some d) (ha : vm.funcs[id.toNat]? = some a) (len : xs.length = d.sig.inputs) :
    Entry.Finishes P host (invoke s a (xs.map Val.i32)) dest r ↔
      dest = ⟨s, {}, r.toAdmin⟩ ∧ ∃ reply, run? sx id xs = some reply ∧ Single.replyResult reply = r := by
  obtain ⟨w, hw, idx, rfl, addr⟩ := resolve_index hp hd
  have at_ : s.funcs[a]? = some (w.instance_ sx base) := by
    have he : a = base + w.index := by rw [idx]; exact Option.some.inj (ha.symm.trans addr)
    rw [he]
    exact inst w
  have exact_ := Builtin.Invoke.provider_finishes_iff (P := P) (host := host)
    (xs := xs.reverse) (dest := dest) (raw := r) at_
    (by simpa only [List.length_reverse, Word.signature] using len)
  simpa only [Words.operands, List.reverse_reverse, run?, hw, Option.bind_some,
    ← replyResult_eq, Option.map_eq_some_iff] using exact_

theorem contract (ht : e.words = table) (hp : addresses base <+: e.instance_.funcs) :
    Single.Contract P host e view (inv sx base) (provider sx) where
  memory := fun _ h => ⟨h, rfl⟩
  forward := by
    intro s id d a xs w reply inst hd ha len run
    rw [ht] at hd
    refine ⟨s, (finishes_iff inst hp hd ha len).mpr ⟨rfl, reply, run.2, rfl⟩, run.1.symm⟩
  backward := by
    intro s t id d a xs r inst hd ha len run
    rw [ht] at hd
    obtain ⟨he, reply, ran, hr⟩ := (finishes_iff inst hp hd ha len).mp run
    have eq : t = s := congrArg Config.store he
    subst t
    refine ⟨inst, ?_, reply, ⟨rfl, ran⟩, hr⟩
    exact Builtin.Invoke.providers_contract (P := P) (host := host) inst hp hd ha xs.reverse s r
      (by simpa only [List.length_reverse] using len)
      (by simpa only [Words.operands, List.reverse_reverse] using run)

end Silmaril.Wasm.Execution.ForthEngine.Providers.Client.Proofs
