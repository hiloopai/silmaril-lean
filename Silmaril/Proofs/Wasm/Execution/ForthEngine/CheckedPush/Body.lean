module

public import Silmaril.Wasm.Execution.ForthEngine.CheckedPush.Spec
public import Silmaril.Wasm.Execution.Core.Inversion.Structured.Defs
public import Silmaril.Wasm.Logic.Strategy.Defs
import Silmaril.Wasm.Logic.Words.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Structured.Total.Thms
import Silmaril.Wasm.Logic.Total.Thms
import Silmaril.Wasm.Logic.Hoare.Thms

public section
namespace Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.Core.Inversion.Structured
  Silmaril.Wasm.Execution.ForthEngine Silmaril.Wasm.Execution.ForthEngine.CheckedPush
  Silmaril.Wasm.Numerics Silmaril.Wasm.Logic.Words Silmaril.Wasm.Logic.Hoare

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {s : Store H} {mi : ModuleInst} {ma : Nat} {mt : MemoryType} {B : ByteArray} {limit v : Cell}

private def answer (t : Store H) (g : Frame) (r : Result) : Logic.Core.Post H :=
  fun s f o => s = t ∧ f = g ∧ o = Logic.Strategy.resultOutcome r

private theorem check_twp (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size) :
    TWP P host s (fr mi [limit, v]) (vals [] ++ expression check)
      (answer s (fr mi [limit, v]) (.values [.i32 (bool32 (decide ((depth B).toNat < limit.toNat)))])) := by
  unfold check
  wbegin
  wrun
  refine w_load (m := .total) hm (a := 4) (arg := ⟨2, 0⟩) header ?_
  wrun
  apply w_end (m := .total)
  exact ⟨rfl, rfl, rfl⟩

private theorem commit_twp (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size)
    (bound : limit ≤ maxSlots) (lt : (depth B).toNat < limit.toNat) :
    TWP P host s (fr mi [limit, v]) (vals [] ++ expression commit)
      (answer (after s ma mt B limit v) (fr mi [limit, v]) (result B limit)) := by
  have addr : ((depth B) * 16).toNat + 24 = slot B := by
    change limit.toNat ≤ 268435455 at bound
    change ((depth B) * 16).toNat + 24 = 16 * ((depth B).toNat + 1) + 8
    bv_omega
  unfold commit
  wbegin
  wrun
  refine w_load (m := .total) hm (a := 4) (arg := ⟨2, 0⟩) header ?_
  wrun
  refine w_load (m := .total) hm (a := 4) (arg := ⟨2, 0⟩) header ?_
  wrun
  by_cases room : slot B + 4 ≤ B.size
  swap
  · simp only [after, result, lt, room, and_false, ↓reduceIte]
    apply Wp.intStore_oob (a := .i32) (i := (depth B * 16 : Cell)) (t := .i32) (c := v)
      (us := [.i32 4, .i32 (depth B + 1)]) hm.mem?
    · change B.size < (depth B * 16).toNat + 24 + 4
      omega
    · exact ⟨rfl, rfl, rfl⟩
  simp only [after, result, lt, room, and_self, ↓reduceIte]
  refine w_store (m := .total) hm (arg := ⟨2, 24⟩) (a := depth B * 16) (v := v) ?_ ?_
  · change (depth B * 16).toNat + 24 + 4 ≤ B.size
    rw [addr]; exact room
  intro hm₁ sz
  refine w_store (m := .total) hm₁ (arg := ⟨2, 0⟩) (a := 4) (v := depth B + 1) (sz.symm ▸ header) ?_
  intro _ _
  wstep
  apply w_end (m := .total)
  refine ⟨?_, rfl, rfl⟩
  change (s.setMem ma ⟨mt, wr B ((depth B * 16).toNat + 24) v⟩).setMem ma
    ⟨mt, wr (wr B ((depth B * 16).toNat + 24) v) 4 (depth B + 1)⟩ = _
  rw [addr]
  simp [Store.setMem, pushed, Header.offset]

private theorem arm_twp (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size)
    (bound : limit ≤ maxSlots) :
    TWP P host s (fr mi [limit, v])
      (expression (if bool32 (decide ((depth B).toNat < limit.toNat)) = 0 then refuse else commit))
      (answer (after s ma mt B limit v) (fr mi [limit, v]) (result B limit)) := by
  by_cases h : (depth B).toNat < limit.toNat
  · simp [h, bool32]
    exact commit_twp hm header bound h
  · simp [result, after, h, bool32]
    exact Wp.of_vals (m := .total) (vs := [.i32 Status.dataLimit.code]) ⟨rfl, rfl, rfl⟩

private theorem arm_post {t : Store H} {g : Frame} {r : Result} {n : Nat}
    {s' : Store H} {f' : Frame} {o : Logic.Core.Outcome} (hq : answer t g r s' f' o) :
    labelPostT P host n [] [] (seqPostT P host [] (answer t g r)) s' f' o := by
  obtain ⟨rfl, rfl, rfl⟩ := hq
  cases r with
  | trap | throw => exact ⟨rfl, rfl, rfl⟩
  | values vs =>
    change TSafe P host _ ⟨_, _, vals vs ++ []⟩
    rw [List.append_nil]
    exact .exit (.normal vs) rfl ⟨rfl, rfl, rfl⟩

private theorem push_twp (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size)
    (bound : limit ≤ maxSlots) :
    TWP P host s (fr mi [limit, v]) (expression push.body)
      (answer (after s ma mt B limit v) (fr mi [limit, v]) (result B limit)) := by
  let k := bool32 (decide ((depth B).toNat < limit.toNat))
  change TWP P host s _ (expression (check ++ [.if_ (.value i32) commit refuse])) _
  rw [expression, List.map_append]
  apply TWP.seq
  refine TSafe.post_mono (check_twp (v := v) (limit := limit) hm header) ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  apply TWP.if_ (us := []) (c := k)
  rw [ite_not]
  apply TWP.block (vs := []) (us := []) (bt := .value i32) rfl rfl
  exact TSafe.post_mono (arm_twp hm header bound) (fun _ _ _ hq => arm_post hq)

theorem push_body (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size)
    (bound : limit ≤ maxSlots) :
    let src := Config.mk s (fr mi [limit, v]) (expression push.body)
    let dst := Config.mk (after s ma mt B limit v) (fr mi [limit, v]) (result B limit).toAdmin
    Steps P host src dst ∧ AtRest P host src (fun d => d = dst) := by
  exact exact_of_total (push_twp hm header bound)

theorem expands :
    Validation.Expand signature (.func (.cons .i32 (.cons .i32 .nil)) (.cons .i32 .nil)) :=
  Validation.Expand.iff.mpr rfl

theorem total {a : Nat} (hf : s.funcs[a]? = some ⟨signature, mi, .wasm push⟩)
    (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size) (bound : limit ≤ maxSlots) :
    TSafe P host (fun t g o => t = after s ma mt B limit v ∧ g = {} ∧
      o = Logic.Strategy.resultOutcome (result B limit))
      (invoke s a [.i32 limit, .i32 v]) := by
  apply total_invoke (fn := push) hf rfl expands rfl
  refine TSafe.post_mono (push_twp (v := v) hm header bound) ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  unfold result
  split <;> (try split) <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, rfl⟩

theorem not_diverges {a : Nat} (hf : s.funcs[a]? = some ⟨signature, mi, .wasm push⟩)
    (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size) (bound : limit ≤ maxSlots) :
    ¬ Diverges P host (invoke s a [.i32 limit, .i32 v]) :=
  (total hf hm header bound).not_diverges

theorem invoke_iff {a : Nat} (hf : s.funcs[a]? = some ⟨signature, mi, .wasm push⟩)
    (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size)
    (bound : limit ≤ maxSlots)
    (dest : Config H) (r : Result) :
    Entry.Finishes P host (invoke s a [.i32 limit, .i32 v]) dest r ↔
      dest = ⟨after s ma mt B limit v, {}, (result B limit).toAdmin⟩ ∧
        r = result B limit :=
  finishes_iff_of_total (total hf hm header bound) dest r

theorem pushed_spec (header : 8 ≤ B.size) (bound : limit ≤ maxSlots)
    (accept : (depth B).toNat < limit.toNat) (room : slot B + 4 ≤ B.size) :
    (pushed B v).size = B.size ∧ (depth (pushed B v)).toNat = (depth B).toNat + 1 ∧
    wd (pushed B v) (slot B) = v ∧
    ∀ a, (8 ≤ a ∨ a + 4 ≤ 4) → (slot B + 4 ≤ a ∨ a + 4 ≤ slot B) →
      wd (pushed B v) a = wd B a := by
  have sep : 8 ≤ slot B := by simp [slot, Loc.address, Lane.offset]
  have first := size_wr v room
  have second : 4 + 4 ≤ (wr B (slot B) v).size := first.symm ▸ header
  unfold pushed
  change limit.toNat ≤ 268435455 at bound
  refine ⟨(size_wr _ second).trans first, ?_, ?_, ?_⟩
  · change (wd (wr (wr B (slot B) v) 4 (depth B + 1)) 4).toNat = _
    rw [wd_wr_same _ second]
    bv_omega
  · exact (wd_wr_ne _ second (.inl sep)).trans (wd_wr_same _ room)
  · exact fun _ h₁ h₂ => (wd_wr_ne _ second h₁).trans (wd_wr_ne _ room h₂)

theorem after_bindings (hm : MemAt s mi ma mt B) :
    (after s ma mt B limit v).funcs = s.funcs ∧
      MemAt (after s ma mt B limit v) mi ma mt
        (if (depth B).toNat < limit.toNat ∧ slot B + 4 ≤ B.size then pushed B v else B) := by
  unfold after
  split
  · exact ⟨rfl, hm.setMem _⟩
  · exact ⟨rfl, hm⟩

end Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush
