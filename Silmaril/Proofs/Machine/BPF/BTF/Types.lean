module

public import Silmaril.Machine.BPF.BTF.Types
import Silmaril.Proofs.Machine.BPF.BTF.Wire

public section

namespace Silmaril.Proofs.Machine.BPF.BTF
open Silmaril.Machine.BPF.BTF Wire

theorem member (f : Bool) (m : Member) (ws : Words) (h : m.fits f) :
    readMember f (m.words ++ ws) = some (m, ws) := by
  cases m; cases f <;> simp [Member.fits] at h <;>
    simp [Member.words, readMember] <;> omega

theorem members (f : Bool) (ms : List Member) (ws : Words) (h : ms.all (Member.fits f)) :
    readMany (readMember f) ms.length (ms.flatMap Member.words ++ ws) = some (ms, ws) :=
  many _ _ _ _ (fun m hm t => member f m t (List.all_eq_true.mp h m hm))

theorem enumerators (w : Bool) (vs : List Enumerator) (ws : Words) :
    readMany (readEnumerator w) vs.length (vs.flatMap (Enumerator.words w) ++ ws) =
      some (vs, ws) := by
  apply many
  intro v _ t
  cases v; cases w <;> simp [Enumerator.words, readEnumerator, Nat.mod_add_div]

theorem params (ps : List Param) (ws : Words) :
    readMany readParam ps.length (ps.flatMap Param.words ++ ws) = some (ps, ws) :=
  many _ _ _ _ (fun _ _ _ => rfl)

theorem vars (vs : List VarInfo) (ws : Words) :
    readMany readVarInfo vs.length (vs.flatMap VarInfo.words ++ ws) = some (vs, ws) :=
  many _ _ _ _ (fun _ _ _ => rfl)

theorem signed (i : Int) (lo : -0x80000000 ≤ i) (hi : i < 0x80000000) :
    signed32 (i % 0x100000000).toNat = i := by
  unfold signed32; split <;> omega

theorem kind (k : Kind) (ws : Words) (h : k.packedFits) :
    readKind k.frame.code k.frame.flag k.frame.vlen k.frame.sizeOrType
      (k.frame.extra ++ ws) = some (k, ws) := by
  cases k <;> simp [Kind.packedFits] at h
  all_goals simp [Kind.frame, readKind, params, vars, enumerators]
  case declTag => exact signed _ h.1 h.2
  case struct_ | union_ => rw [members _ _ _ (List.all_eq_true.mpr h)]; rfl
  case int s e o b =>
    have ok : 0x1000000 * e + 0x10000 * o + b < 0x10000000 ∧
        (0x1000000 * e + 0x10000 * o + b) % 0x10000 < 256 := by omega
    simp [ok, guard]; omega

theorem frame (f : Frame) (hc : f.code < 32) (hv : f.vlen < 0x10000) :
    f.info / 0x1000000 % 32 = f.code ∧ decide (f.info ≥ 0x80000000) = f.flag ∧
    f.info % 0x10000 = f.vlen := by
  cases hf : f.flag <;> simp [Frame.info, hf] <;> omega

theorem node (t : Node) (ws : Words) (h : t.fits) :
    readNode (t.words ++ ws) = some (t, ws) := by
  simp only [Node.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc : t.kind.frame.code < 32 := by cases t.kind <;> simp [Kind.frame]
  obtain ⟨hk, hf, hv⟩ := frame _ hc h.1
  simp [Node.words, readNode, hk, hf, hv, kind _ ws h.2, guard]

theorem graph (e : Endian) (g : Graph) (h : g.wireFits) :
    (encode e g).bind decode = some (e, g) := by
  simp only [encode, h, guard, List.append_assoc]
  simp only [Graph.wireFits, Bool.and_eq_true] at h
  have hn := allRecords Node.words readNode g.types g.typeWords.length
    (fun n hm t => node n t (List.all_eq_true.mp h.1.1 n hm)) (by simp [Node.words]) (Nat.le_refl _)
  change readAll readNode g.typeWords.length g.typeWords = some g.types at hn
  have hh := words e g.header (putWords e g.typeWords ++ g.strings) h.2
  have ht := words e g.typeWords g.strings h.1.2
  simp only [Graph.header, List.length_cons, List.length_nil] at hh
  simp [decode, pre, Graph.header, hh, ht, hn, guard]

end Silmaril.Proofs.Machine.BPF.BTF
