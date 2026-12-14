module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Relation
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Laws
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Lift
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Macro

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
open Vex

theorem forward : toCodec bs = some is ↔ Paired bs is := Proofs.forward

theorem backward : toVex is = some bs ↔ Paired bs is := Proofs.backward

/-- Both exact syntax round trips, including ordering and marker metadata. -/
theorem inverse : toCodec bs = some is ↔ toVex is = some bs :=
  forward.trans backward.symm

theorem unit : toCodec [] = some [] ∧ toVex [] = some [] := ⟨rfl,rfl⟩

theorem codec_append (a b : List Raw.Block) :
    toCodec (a ++ b) = (toCodec a).bind fun u => (toCodec b).map (u ++ ·) :=
  Proofs.append _ _ _ _ _

theorem vex_append (a b : List Codec.Instr) :
    toVex (a ++ b) = (toVex a).bind fun u => (toVex b).map (u ++ ·) :=
  Proofs.append _ _ _ _ _

theorem Program.append (h : Program f bs is) (k : Program f cs js) :
    Program f (bs ++ cs) (is ++ js) := by
  induction h with
  | nil => exact k
  | cons step _ ih => exact .cons step ih

theorem rejectV : toCodec bs = none ↔ ¬ ∃ is, Paired bs is := by
  simp only [← forward]
  cases toCodec bs <;> simp

theorem rejectC : toVex is = none ↔ ¬ ∃ bs, Paired bs is := by
  simp only [← backward]
  cases toVex is <;> simp

theorem simulation (h : Paired bs is) : Program regs bs is := Proofs.program h

theorem run (h : Program f bs is) (l : Codec.Layout) (n pc : Nat) (g : Guest) (s : Codec.State) :
    observe f (execute .withMemory bs l n pc g s) = Codec.execute is l n pc (f g) s :=
  Proofs.run h l n pc g s

theorem preserves (h : toCodec bs = some is ∨ toVex is = some bs)
    (l : Codec.Layout) (n pc : Nat) (g : Guest) (s : Codec.State) :
    observe regs (execute .withMemory bs l n pc g s) = Codec.execute is l n pc (regs g) s :=
  run (simulation (h.elim forward.mp backward.mp)) l n pc g s

theorem aligned (h : Macro B R limit bs is l) (hb : B pc) (hr : R g r) (s : Codec.State) (n : Nat) :
    ∃ m, n ≤ m ∧ m ≤ limit * n ∧
      Result R (execute .withMemory bs l n pc g s) (Codec.execute is l m pc r s) :=
  Proofs.aligned h hb hr s n

theorem single (h : Program f bs is) :
    Macro (fun _ => True) (fun g r => f g = r) 1 bs is l :=
  Proofs.single h

theorem reflects (h : Macro B R limit bs is l) (hb : B pc) (hr : R g r)
    (hc : Codec.execute is l n pc r s = .ok (t,u)) :
    ∃ a, execute .withMemory bs l n pc g s = .ok (a,u) ∧ R a t :=
  Proofs.reflects h hb hr hc

theorem transports (h : Macro B R limit bs is l) (hb : B pc) (hr : R g r)
    (hv : execute .withMemory bs l n pc g s = .ok (a,u)) :
    ∃ t, Codec.execute is l (limit*n) pc r s = .ok (t,u) ∧ R a t :=
  Proofs.transports h hb hr hv

theorem roundV (a : Macro B R k bs is l) (b : Macro C S j cs is l)
    (hp : B pc) (hq : C pc) (hr : R g r) (hs : S z r)
    (hv : execute .withMemory bs l n pc g s = .ok (v,u)) :
    ∃ w t, execute .withMemory cs l (k*n) pc z s = .ok (w,u) ∧ R v t ∧ S w t :=
  Proofs.roundV a b hp hq hr hs hv

theorem roundC (a : Macro B R k bs is l) (b : Macro C S j bs js l)
    (hp : B pc) (hq : C pc) (hr : R g r) (hs : S g z)
    (hc : Codec.execute is l n pc r s = .ok (v,u)) :
    ∃ w t, Codec.execute js l (j*n) pc z s = .ok (w,u) ∧ R t v ∧ S t w :=
  Proofs.roundC a b hp hq hr hs hc

theorem splitReturn (p : Nat) (R : Rel) :
    Macro (· = p) R 2 [(Node.mk p 1 .ret).vex]
      [⟨p,1,[]⟩,(Node.mk (p+1) 1 .ret).codec] l :=
  Proofs.splitReturn p R

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
