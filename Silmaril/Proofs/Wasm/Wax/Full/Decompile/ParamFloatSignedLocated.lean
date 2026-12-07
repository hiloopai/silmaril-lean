module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Thms

@[expose] public section

/-! # Proofs: the parsed signed float is `signedFloatAt`

Relocation keeps each hint field's `none`/`some` shape, so the parse's empty hints are recovered
syntactically.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL Silmaril.Wasm.Wax.Full.LexInt

theorem hints_of_reloc {h : Hints} (hh : relocHints Loc.dummy h = {}) : h = {} := by
  obtain ⟨b, f, t⟩ := h
  cases b <;> cases f <;> cases t <;> simp_all [relocHints]

theorem reloc_float_inv {e : Instr Loc} {s : String}
    (h : relocInstr Loc.dummy e = .mk (.float s) Loc.dummy {}) :
    ∃ lo, e = .mk (.float s) lo {} := by
  obtain ⟨d, l, hh⟩ := e
  simp only [relocInstr, Instr.mk.injEq] at h
  obtain ⟨hd, -, hhh⟩ := h
  cases d <;> simp [relocDesc] at hd
  subst hd; rw [hints_of_reloc hhh]; exact ⟨_, rfl⟩

theorem signedFloatAt_dummy (neg : Bool) (mag : String) :
    signedFloatAt neg mag Loc.dummy Loc.dummy Loc.dummy = signedFloat neg mag := by
  cases neg <;> rfl

theorem reloc_signedFloat_inv {e : Instr Loc} {neg : Bool} {mag : String}
    (h : relocInstr Loc.dummy e = signedFloat neg mag) :
    ∃ lo lop li, e = signedFloatAt neg mag lo lop li := by
  cases neg
  · obtain ⟨lo, rfl⟩ := reloc_float_inv h
    exact ⟨lo, Loc.dummy, Loc.dummy, rfl⟩
  · obtain ⟨d, l, hh⟩ := e
    rw [show signedFloat true mag =
      .mk (.unOp ⟨.neg, Loc.dummy⟩ (.mk (.float mag) Loc.dummy {})) Loc.dummy {} from rfl] at h
    simp only [relocInstr, Instr.mk.injEq] at h
    obtain ⟨hd, -, hhh⟩ := h
    cases d <;> simp [relocDesc] at hd
    rename_i o a
    obtain ⟨ho, ha⟩ := hd
    obtain ⟨od, ol⟩ := o
    simp only [relocLocated, Located.mk.injEq] at ho
    obtain ⟨rfl, -⟩ := ho
    obtain ⟨li, rfl⟩ := reloc_float_inv ha
    rw [hints_of_reloc hhh]
    exact ⟨_, _, _, rfl⟩

theorem expr_float_signed_located {ts : Array LToken} {i n : Nat} {neg : Bool} {mag : String}
    {u : Token} {r : List Token} (h : (KL ts).drop i = floatSignedKinds neg mag ++ u :: r)
    (hu : Stops 0 u) :
    ∃ lo lop li, frun (expr ts (n + 4) 0 false) i =
      .ok ((signedFloatAt neg mag lo lop li, .plain), i + (floatSignedKinds neg mag).length) := by
  obtain ⟨e, hp, hr⟩ := expr_float_signed (n := n) h hu
  obtain ⟨lo, lop, li, rfl⟩ := reloc_signedFloat_inv hr
  exact ⟨lo, lop, li, hp⟩

theorem reloc_floatLit_f64_inv {e : Instr Loc} {b : BitVec 64}
    (h : relocInstr Loc.dummy e = Convert.floatLit .f64 b) :
    ∃ lo lop li, e = signedFloatAt (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat) lo lop li :=
  reloc_signedFloat_inv (h.trans (floatLit_f64 b))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated
