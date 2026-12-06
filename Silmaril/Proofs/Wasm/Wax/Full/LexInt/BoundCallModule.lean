module

public import Silmaril.Wasm.Wax.Full.LexInt.CallModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms

@[expose] public section

/-! # Proofs: lex the two-parameter `run` module whose body is generated flat call statements

The two-parameter header is `OpTreeModule.seg_prefix` (`modPrefix t`, as for operator trees),
the statements are `CallModule.seg_lit`, and the tail `;\n}\n` is `ManyConst.seg_D`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundCallModule

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule (seg_prefix modPrefix_length prefixKinds
  localName_zero localName_one)
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule (seg_lit callLit_ascii flatCall_head)
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU (ascii)

theorem prefixKinds_eq (t : Silmaril.Wasm.IntType) : prefixKinds t = boundPrefixKinds t := by
  cases t <;> simp [prefixKinds, boundPrefixKinds, tyName, funcName_zero, localName_zero,
    localName_one] <;> with_unfolding_all decide

/-- **The two-parameter `run` module with call statements.** -/
theorem lex_boundCallModule (t : Silmaril.Wasm.IntType) (c : FlatCall) (cs : List FlatCall) :
    ∃ ts, lex (String.ofList ((modPrefix t).toList ++ callLit c cs ++ ";\n}\n".toList)).toUTF8 =
      .ok ts ∧ ts.toList.map (·.tok) = boundModKinds t (callLitKinds c cs ++ [.semi]) := by
  generalize hT : (modPrefix t).toList ++ callLit c cs ++ ";\n}\n".toList = T
  have ha : ascii (String.ofList T).toList = true := by
    rw [String.toList_ofList, ← hT]
    have hp : (modPrefix t).toList.all (fun c => decide (c.toNat < 128)) = true := by
      cases t <;> decide
    refine List.all_eq_true.mpr fun x hx => ?_
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · simpa using List.all_eq_true.mp hp x hx
    · simpa using callLit_ascii c cs x hx
    · simpa using List.all_eq_true.mp (show ";\n}\n".toList.all (·.toNat < 128) = true by decide)
        x hx
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  rw [String.toList_ofList] at hX
  have hdsize : d.size = T.length := by rw [← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2), (String.ofList T).toUTF8.size⟩ : LexSource) = src at hX ⊢
  subst hT
  obtain ⟨r, hr⟩ := flatCall_head c
  have s1 := seg_prefix (src := src) t (x0 := 'f')
    (X := r ++ cs.flatMap (fun e => ";\n    ".toList ++ (flatCall e).text) ++ ";\n}\n".toList)
    (by rw [hX]; simp [callLit, hr]) (by decide) (by decide)
  obtain ⟨n2, s2⟩ := seg_lit (src := src) c cs (pre := (modPrefix t).toList)
    (post := "\n}\n".toList) (by rw [hX]; simp)
  have s3 := ManyConst.seg_D (src := src) (pre := (modPrefix t).toList ++ callLit c cs) (X := [])
    (by rw [hX]; simp [ManyConst.FD])
  have s := RunSeg.seq (RunSeg.seq s1 s2 (modPrefix_length t).symm) s3 (by simp)
  have hsize : ((modPrefix t).toList ++ callLit c cs).length + 4 = src.chars.size := by
    rw [← Array.length_toList, hX]; simp; omega
  have hlen : ((modPrefix t).toList ++ callLit c cs ++ ";\n}\n".toList).length =
      (modPrefix t).toList.length + (callLit c cs).length + 4 := by simp; omega
  obtain ⟨ts, hrun, hts⟩ := RunSeg.finish s hsize (d.size + 1 - (54 + n2 + 4))
  rw [show d.size + 2 = (d.size + 1 - (54 + n2 + 4)) + 1 + (54 + n2 + 4) by
    rw [hdsize, hlen, modPrefix_length]; have := s.1; simp [modPrefix_length] at this; omega]
  refine ⟨ts, hrun, ?_⟩
  rw [hts, prefixKinds_eq]
  simp [boundModKinds]

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundCallModule
