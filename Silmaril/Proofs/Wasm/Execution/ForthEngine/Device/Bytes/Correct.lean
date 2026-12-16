module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Bytes.Defs
public import Silmaril.Wasm.Binary.Core.Decode
import Silmaril.Wasm.Execution.ForthEngine.Device.Memory.Thms
import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Wasm.Binaryen.Exe.EncodeSound
import Silmaril.Wasm.Binaryen.Exe.EncodeCodeGuardThms
import Silmaril.Wasm.Binaryen.Exe.EncodeGlobalsThms
import Silmaril.Wasm.Binaryen.Exe.EncodeExportsThms

/-! # Emission of the fixed-size cell provider

Only the page limits and the capacity literal vary. The unsigned LEB128
bounds handle both limits and the section lengths. The signed bound handles the
literal in each function body. Closed checks are confined to the fixed code
and module metadata. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Bytes.Proofs

open Binaryen.Exe

theorem sound {n : Nat} {bs : ByteArray} (h : emit n = .ok bs) :
    valid n ∧ Binary.Core.Encodes bs.data.toList (module n) := by
  unfold emit at h
  split at h
  · rename_i hn
    cases he : encodeModule? (module n) with
    | error e => rw [he] at h; contradiction
    | ok b =>
      rw [he] at h
      cases h
      exact ⟨hn, by simpa using encodeModule?_sound he⟩
  · contradiction

theorem decode {n : Nat} {bs : ByteArray} (h : emit n = .ok bs) :
    Binary.Core.decode? bs = some (module n) := by
  apply Binary.Core.decode?_complete (sound h).2
  intro f hf
  simp only [module, List.mem_map] at hf
  obtain ⟨w, _, rfl⟩ := hf
  simp [Word.func]

private theorem sized {x : Except String (List UInt8)} {k : Nat}
    (h : x.map List.length = .ok k) :
    ∃ bs, x = .ok bs ∧ bs.length = k := by
  cases x with
  | error e => contradiction
  | ok bs => exact ⟨bs, rfl, Except.ok.inj h⟩

private theorem body_ok (n : Nat) (w : Word) :
    ∃ bs, encExpr (w.body n) = .ok bs ∧ bs.length ≤ 25 := by
  let x : LocalIdx := match w with | .fetch => ⟨0⟩ | .store => ⟨1⟩
  let tail := (w.body 0).drop 2
  have split : w.body n = .localGet x :: .intConst .i32 (BitVec.ofNat 32 n) :: tail := by
    cases w <;> rfl
  have htail : (encInstrs tail).map List.length = .ok (14 + 2 * w.index) := by
    cases w <;> cbv
  have hindex : w.index ≤ 1 := by cases w <;> decide
  have hget : (encInstr (.localGet x)).map List.length = .ok 2 := by
    cases w <;> cbv
  have hc := i32Const_length_le (BitVec.ofNat 32 n)
  obtain ⟨g, hg, hgl⟩ := sized hget
  obtain ⟨t, ht, htl⟩ := sized htail
  rw [split, encExpr, encInstrs, hg, encInstrs, ht]
  simp only [encInstr]
  refine ⟨g ++ (([0x41] ++ encS (BitVec.ofNat 32 n).toInt) ++ t) ++ [0x0B], rfl, ?_⟩
  simp only [List.length_append, List.length_singleton] at hc ⊢
  omega

private theorem code_ok (n : Nat) (w : Word) :
    ∃ bs, encCode (w.func n) = .ok bs ∧ bs.length ≤ 31 := by
  obtain ⟨b, hb, hl⟩ := body_ok n w
  have hloc : encLocals (w.func n).locals = .ok [0] := by
    change encLocals [] = .ok [0]
    cbv
  have hlen : ([0] ++ b).length < 2 ^ 32 := by simp; omega
  have he := encCode_eq_of_parts hloc hb (by simp [Word.func]) hlen
  refine ⟨_, he, ?_⟩
  have := encU_length_le_five hlen
  simp only [List.length_append, List.length_singleton] at this ⊢
  omega

private theorem memory_ok {n : Nat} (hn : valid n) :
    ∃ bs, encVec encMemory [memory n] = .ok bs ∧ bs.length ≤ 12 := by
  have hp := Memory.pages_le hn
  have h32 : pages n < 2 ^ 32 := by omega
  have h64 : pages n < 2 ^ 64 := by omega
  have hs : encMemory (memory n) = .ok ([1] ++ encU (pages n) ++ encU (pages n)) := by
    simp only [encMemory, memory, Fin.val_ofNat, Nat.mod_eq_of_lt h64, encU32, h32, ↓reduceIte]
    rfl
  have he1 : encU32 1 = .ok [1] := by cbv
  simp only [encVec, encList, hs, List.length_singleton, he1, bind, Except.bind, pure,
    Except.pure, List.append_nil]
  refine ⟨_, rfl, ?_⟩
  have := encU_length_le_five h32
  simp only [List.length_append, List.length_singleton]
  omega

private theorem code_vec (n : Nat) :
    ∃ bs, encVec encCode (module n).funcs = .ok bs ∧ bs.length ≤ 63 := by
  obtain ⟨b, hb, bl⟩ := code_ok n .fetch
  obtain ⟨c, hc, cl⟩ := code_ok n .store
  have he2 : encU32 2 = .ok [2] := by cbv
  change ∃ bs, encVec encCode [Word.fetch.func n, Word.store.func n] = .ok bs ∧ _
  simp only [encVec, encList, List.length_cons, List.length_nil, Nat.reduceAdd, he2, hb, hc,
    bind, Except.bind, pure, Except.pure, List.append_nil]
  refine ⟨_, rfl, ?_⟩
  simp only [List.length_append, List.length_singleton]
  omega

private def FitsSection (x : Except String (List UInt8)) : Prop :=
  ∃ bs, x = .ok bs ∧ bs.length < 2 ^ 32

private theorem of_length {x : Except String (List UInt8)} {k : Nat}
    (hl : x.map List.length = .ok k) (hk : k < 2 ^ 32) : FitsSection x := by
  obtain ⟨bs, hb, rfl⟩ := sized hl
  exact ⟨bs, hb, hk⟩

private theorem section_ok (id : UInt8) (count : Nat) {x : Except String (List UInt8)}
    (h : FitsSection x) : ∃ bs out, x = .ok bs ∧ encSection id count bs = .ok out := by
  obtain ⟨bs, hb, hl⟩ := h
  cases count with
  | zero => exact ⟨bs, [], hb, rfl⟩
  | succ k => exact ⟨bs, _, hb, (encSection_eq_ok ..).mpr (.inr ⟨by omega, hl, rfl⟩)⟩

private theorem bind_ok {a b : Type} (v : a) (f : a → Except String b) :
    (Except.ok v >>= f) = f v := rfl

private theorem vec_empty {a : Type} (f : a → Except String (List UInt8)) :
    encVec f [] = .ok [0] := by
  have h : encU32 0 = .ok [0] := by cbv
  simp [encVec, encList, h]

private theorem section_empty (id : UInt8) (bs : List UInt8) :
    encSection id 0 bs = .ok [] := rfl

private theorem nodata (n : Nat) :
    Binary.Core.codesDataIdxs ((module n).funcs.map fun f => (f.locals, f.body)) = [] := by
  simp [module, words, Word.func, Word.body, addressCode, Binary.Core.codesDataIdxs,
    Binary.Core.Expr.dataIdxs, Binary.Core.Instr.dataIdxs]

private theorem sections (m : Wasm.Module)
    (hi : m.imports = []) (ht : m.tags = []) (hg : m.globals = [])
    (hd : m.data = []) (hb : m.tables = []) (he : m.elems = []) (hs : m.start = none)
    (hz : Binary.Core.codesDataIdxs (m.funcs.map fun f => (f.locals, f.body)) = [])
    (h1 : FitsSection (encVec encRecType m.types))
    (h3 : FitsSection (encVec (fun f => pure (encIdx f.type)) m.funcs))
    (h5 : FitsSection (encVec encMemory m.memories))
    (h7 : FitsSection (encVec encExport m.exports))
    (h10 : FitsSection (encVec encCode m.funcs)) :
    ∃ bs, encodeModule? m = .ok bs := by
  obtain ⟨_, _, e1, s1⟩ := section_ok 1 m.types.length h1
  obtain ⟨_, _, e3, s3⟩ := section_ok 3 m.funcs.length h3
  obtain ⟨_, _, e5, s5⟩ := section_ok 5 m.memories.length h5
  obtain ⟨_, _, e7, s7⟩ := section_ok 7 m.exports.length h7
  obtain ⟨_, _, e10, s10⟩ := section_ok 10 m.funcs.length h10
  simp only [encodeModule?, encodeModuleWith?, hd, hi, ht, hg, hb, he, hs, hz, List.isEmpty_nil,
    Bool.or_true, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    Option.isSome_none, List.length_nil, show encU32 0 = .ok [0] by cbv,
    vec_empty, section_empty, bind_ok, e1, e3, e5, e7, e10, s1, s3, s5, s7, s10]
  exact ⟨_, rfl⟩

private theorem encoded {n : Nat} (hn : valid n) :
    ∃ bs, encodeModule? (module n) = .ok bs := by
  apply sections (module n) rfl rfl rfl rfl rfl rfl rfl (nodata n)
  · change FitsSection (encVec encRecType (module 0).types)
    exact of_length (k := 11) (by cbv) (by decide)
  · change FitsSection (encVec (fun f => pure (encIdx f.type)) (module 0).funcs)
    exact of_length (k := 3) (by cbv) (by decide)
  · obtain ⟨v, hv, hl⟩ := memory_ok hn
    exact ⟨v, hv, by omega⟩
  · change FitsSection (encVec encExport (module 0).exports)
    exact of_length (k := 17) (by cbv) (by decide)
  · obtain ⟨v, hv, hl⟩ := code_vec n
    exact ⟨v, hv, by omega⟩

theorem complete {n : Nat} (hn : valid n) : ∃ bs, emit n = .ok bs := by
  obtain ⟨b, hb⟩ := encoded hn
  refine ⟨⟨b.toArray⟩, ?_⟩
  unfold emit
  rw [ite_eq_left (show n ≤ 2 ^ 30 from hn), hb]
  rfl

end Silmaril.Wasm.Execution.ForthEngine.Device.Bytes.Proofs
