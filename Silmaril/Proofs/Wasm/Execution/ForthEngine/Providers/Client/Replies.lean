module

public import Silmaril.Wasm.Execution.ForthEngine.Providers.Client.Instance
public import Silmaril.Wasm.Execution.ForthEngine.Single.Defs
import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms

/-! Dictionary resolution and agreement of cell arithmetic with Core replies. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Providers.Client.Proofs

open Core

theorem ofResult?_replyResult (r : Machine.Reply Nat) :
    ofResult? (Single.replyResult r) = some r := by
  cases r with
  | trap | thrown => rfl
  | values xs =>
    have h : (xs.map Val.i32).mapM ofValue? = some xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [List.mapM_cons, ofValue?, Val.i32, ih]
    simp only [Single.replyResult, ofResult?, h, Option.map_some]

theorem replyResult_eq (sx : Signedness) (w : Word) (xs : List Cell) :
    (reply? sx w xs).map Single.replyResult = w.spec? sx xs := by
  unfold reply?
  cases h : w.spec? sx xs with
  | none => rfl
  | some r =>
    rcases Providers.result_shape h with rfl | ⟨ys, rfl, _⟩
    · rfl
    · change (ofResult? (Single.replyResult (.values ys))).map Single.replyResult = _
      rw [ofResult?_replyResult]
      rfl

theorem accepts (sx : Signedness) (id : Cell) (xs : List Cell) :
    (∃ r, run? sx id xs = some r) ↔
      ∃ d, table[id.toNat]? = some d ∧ xs.length = d.sig.inputs := by
  cases h : words[id.toNat]? with
  | none => simp [run?, table, h]
  | some w =>
    have ha := Providers.accepts sx w xs
    rw [← replyResult_eq] at ha
    simpa [run?, table, h, Word.signature] using ha

variable {sx : Signedness} {id : Cell} {xs : List Cell} {reply : Machine.Reply Nat}
  {d : Words.Descriptor} {base i : Nat} {vm : ModuleInst}

theorem provider_iff {w : Word} {before after : Unit} (hw : words[id.toNat]? = some w) :
    provider sx before id xs after reply ↔
      after = before ∧ w.spec? sx xs = some (Single.replyResult reply) := by
  simp only [provider, run?, hw, Option.bind_some]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← replyResult_eq, h, Option.map_some]
  · rw [reply?, h, Option.bind_some, ofResult?_replyResult]

theorem result_shape (hd : table[id.toNat]? = some d) (hr : run? sx id xs = some reply) :
    reply = .trap ∨ ∃ ys, reply = .values ys ∧ ys.length = d.sig.outputs := by
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp (show (words[id.toNat]?).map Word.descriptor = some d from
    by simpa [table] using hd)
  simp only [run?, hw, Option.bind_some] at hr
  have h : w.spec? sx xs = some (Single.replyResult reply) := by rw [← replyResult_eq, hr]; rfl
  rcases Providers.result_shape h with trap | ⟨ys, he, len⟩
  · cases reply <;> simp [Single.replyResult] at trap
    exact .inl rfl
  · cases reply <;> simp only [Single.replyResult, reduceCtorEq] at he
    rename_i zs
    refine .inr ⟨zs, rfl, ?_⟩
    have eq := congrArg List.length (Result.values.inj he)
    simpa only [List.length_map, len, Word.signature] using eq

theorem resolve_index (hp : addresses base <+: vm.funcs) (hd : table[i]? = some d) :
    ∃ w, words[i]? = some w ∧ w.index = i ∧ w.descriptor = d ∧ vm.funcs[i]? = some (base + i) := by
  obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp (show (words[i]?).map Word.descriptor = some d from
    by simpa [table] using hd)
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  have order : words.map Word.index = List.range words.length := rfl
  have idx : w.index = i := by
    simpa [List.getElem?_range hi, hw] using congrArg (fun ws : List Nat => ws[i]?) order
  obtain ⟨tail, h⟩ := hp
  refine ⟨w, hw, idx, he, ?_⟩
  rw [← h, List.getElem?_append_left (by simpa [addresses] using hi)]
  simp [addresses, hw, idx]

end Silmaril.Wasm.Execution.ForthEngine.Providers.Client.Proofs
