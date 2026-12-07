module

public import Silmaril.Wasm.Wax.Full.LexInt.TextSeq.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Thms
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.StringLit

@[expose] public section

/-! # Proofs: composing context-free text segments -/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.TextSeq

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

theorem joinText_cons (p : TextPiece) (ps : List TextPiece) :
    TextPiece.joinText (p :: ps) = p.text ++ TextPiece.joinText ps := by
  simp [TextPiece.joinText, String.join_cons]

theorem seg_join {src : LexSource} : ∀ (ps : List TextPiece) (pre rest : List Char),
    (∀ p ∈ ps, TextSeg p.text p.kinds) →
    src.chars.toList = pre ++ (TextPiece.joinText ps).toList ++ rest →
    ∃ n, RunSeg src pre.length (pre.length + (TextPiece.joinText ps).length) n
      (TextPiece.joinKinds ps)
  | [], pre, _, _, _ => ⟨0, (RunSeg.refl _).congr rfl (by simp [TextPiece.joinText]) rfl
      (by simp [TextPiece.joinKinds])⟩
  | p :: ps, pre, rest, hs, hX => by
    rw [joinText_cons] at hX ⊢
    obtain ⟨n₁, s1⟩ := hs p (List.mem_cons_self ..) src pre
      ((TextPiece.joinText ps).toList ++ rest) (by rw [hX]; simp)
    obtain ⟨n₂, s2⟩ := seg_join ps (pre ++ p.text.toList) rest
      (fun q hq => hs q (List.mem_cons_of_mem _ hq)) (by rw [hX]; simp)
    refine ⟨_, (RunSeg.seq s1 s2 (by simp [String.length_toList])).congr rfl ?_ rfl
      (by simp [TextPiece.joinKinds])⟩
    simp [String.length_toList]; omega

theorem run_join {src : LexSource} {ps : List TextPiece}
    (hs : ∀ p ∈ ps, TextSeg p.text p.kinds)
    (hX : src.chars.toList = (TextPiece.joinText ps).toList) :
    ∃ n, ∀ f, ∃ ts : Array LToken, Lex.run src (f + 1 + n) 0 #[] = .ok ts ∧
      ts.toList.map (·.tok) = TextPiece.joinKinds ps ++ [.eof] := by
  obtain ⟨n, s⟩ := seg_join (src := src) ps [] [] hs (by simpa using hX)
  refine ⟨n, fun f => RunSeg.finish s ?_ f⟩
  rw [← Array.length_toList, hX]; simp [String.length_toList]

theorem lex_join {ps : List TextPiece} (hs : ∀ p ∈ ps, TextSeg p.text p.kinds)
    (ha : ∀ c ∈ (TextPiece.joinText ps).toList, c.toNat < 128) :
    ∃ ts : Array LToken, lex (TextPiece.joinText ps).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = TextPiece.joinKinds ps ++ [.eof] := by
  have ha' : Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU.ascii
      (TextPiece.joinText ps).toList = true :=
    List.all_eq_true.mpr fun c hc => by simpa using ha c hc
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha'
  have hdsize : d.size = (TextPiece.joinText ps).toList.length := by
    rw [← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2), (TextPiece.joinText ps).toUTF8.size⟩ : LexSource) =
    src at hX ⊢
  obtain ⟨n, s⟩ := seg_join (src := src) ps [] [] hs (by simpa using hX)
  have hle := s.1
  simp only [List.length_nil, Nat.zero_add] at hle
  have hlen : (TextPiece.joinText ps).toList.length = (TextPiece.joinText ps).length :=
    String.length_toList
  obtain ⟨ts, hrun, hk⟩ := RunSeg.finish s (by
    rw [← Array.length_toList, hX]; simp [String.length_toList]) (d.size + 1 - n)
  refine ⟨ts, ?_, hk⟩
  rw [show d.size + 2 = d.size + 1 - n + 1 + n by omega]
  simpa using hrun

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.TextSeq
