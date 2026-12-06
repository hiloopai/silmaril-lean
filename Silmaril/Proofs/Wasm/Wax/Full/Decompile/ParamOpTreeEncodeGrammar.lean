module

public import Silmaril.Wasm.Binaryen.Exe.EncodeSound
public import Silmaril.Wasm.Binary.Core.Readback.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthDefs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeThms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binary.Core.Decode
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem encLocals_empty_ok : encLocals ([] : List ValType) = .ok [0] := by
  simp [encLocals, encVec, encList, encU32, encValType, groupLocals]
  rw [encU.eq_1]
  simp
  rfl

theorem encCode_tree_readback (t : IntType) (e : OpTree)
    (hsize : instrBound e + 2 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧ body.length ≤ instrBound e + 1 ∧
      encCode (Func.mk ⟨⟨0, by decide⟩⟩ [] (e.code t)) =
        .ok (encU ([0] ++ body).length ++ ([0] ++ body)) ∧
      Code Forms.all (encU ([0] ++ body).length ++ ([0] ++ body))
        ([], e.code t) ∧
      ReadsBack readCode (encU ([0] ++ body).length ++ ([0] ++ body))
        ([], e.code t) := by
  obtain ⟨body0, hbody0, hlen⟩ := encExpr_tree_bound t e
  obtain ⟨body, hbody, hentry⟩ :=
    Silmaril.Wasm.Wax.Full.Decompile.Param.encCode_tree_eq t e hsize
  have heq : body = body0 := by
    apply Except.ok.inj
    exact hbody.symm.trans hbody0
  subst body0
  have hgrammar : Code Forms.all (encU ([0] ++ body).length ++ ([0] ++ body))
      ([], e.code t) := encCode_sound hentry
  have hread := readCode_complete hgrammar (by simp)
  exact ⟨body, hbody, hlen, hentry, hgrammar, hread⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode
