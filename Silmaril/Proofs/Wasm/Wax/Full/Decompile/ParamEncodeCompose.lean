module

public import Silmaril.Wasm.Binaryen.Exe.EncodeBase
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEncode
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

theorem encU32_ok_of_lt {n : Nat} (h : n < 2 ^ 32) :
    ∃ bs, encU32 n = .ok bs := by
  have h' : n < 4294967296 := by norm_num at h ⊢; exact h
  refine ⟨encU n, ?_⟩
  unfold encU32
  split
  · rfl
  · omega

theorem encVec_singleton_ok {α : Type} {f : α → Except String (List UInt8)}
    {x : α} (h : ∃ bs, f x = .ok bs) :
    ∃ out, encVec f [x] = .ok out := by
  obtain ⟨bs, hbs⟩ := h
  refine ⟨encU 1 ++ bs, ?_⟩
  simp [encVec, encList, encU32, hbs]

theorem encSection_ok_of_count_pos {n : UInt8} {count : Nat} {body : List UInt8}
    (hc : count ≠ 0) (hbody : body.length < 2 ^ 32) :
    ∃ out, encSection n count body = .ok out := by
  have hbody' : body.length < 4294967296 := by norm_num at hbody ⊢; exact hbody
  refine ⟨[n] ++ encU body.length ++ body, ?_⟩
  unfold encSection
  split
  · contradiction
  · unfold encU32
    split
    · rfl
    · omega

theorem constI32_body_bytes_bound (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧ body.length ≤ 7 := by
  refine ⟨[intTypeBase .i32 0x41 0x42] ++ encS b.toInt ++ [0x0B], ?_, ?_⟩
  · simp only [encExpr, encInstrs, encInstr, Except.bind, Except.pure, bind, pure]
    simp only [List.append_nil]
    rfl
  · have h := encS_i32_length_le b
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
