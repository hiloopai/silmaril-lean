module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32FloatLitCompose.Thms

@[expose] public section

/-! # Proofs: the parsed `f32` literal is `f32LitAt`

Relocation to `Loc.dummy` keeps every hint field's `none`/`some` shape, so a node relocating to a
hint-free node is itself hint-free: syntactically `{}`, not just `Lower.Hints.isEmpty`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLit

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab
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

theorem reloc_f32CastAt_inv {e : Instr Loc} {s : String}
    (h : relocInstr Loc.dummy e = f32CastAt s Loc.dummy {} Loc.dummy {}) :
    ∃ lo lc, e = f32CastAt s lo {} lc {} := by
  obtain ⟨d, l, hh⟩ := e
  simp only [relocInstr, f32CastAt, Instr.mk.injEq] at h
  obtain ⟨hd, -, hhh⟩ := h
  cases d <;> simp [relocDesc] at hd
  rename_i v t
  obtain ⟨hv, ht⟩ := hd
  obtain ⟨lo, rfl⟩ := reloc_float_inv hv
  cases t <;> simp [relocCastType] at ht
  rename_i t; cases t <;> simp [relocValType] at ht
  rw [hints_of_reloc hhh]; exact ⟨_, _, rfl⟩

theorem reloc_f32NegCastAt_inv {e : Instr Loc} {s : String}
    (h : relocInstr Loc.dummy e =
      f32NegCastAt s Loc.dummy {} Loc.dummy Loc.dummy {} Loc.dummy {}) :
    ∃ li lop lo lc, e = f32NegCastAt s li {} lop lo {} lc {} := by
  obtain ⟨d, l, hh⟩ := e
  simp only [relocInstr, f32NegCastAt, negFloatAt, Instr.mk.injEq] at h
  obtain ⟨hd, -, hhh⟩ := h
  cases d <;> simp [relocDesc] at hd
  rename_i v t
  obtain ⟨hv, ht⟩ := hd
  obtain ⟨vd, vl, vh⟩ := v
  simp only [relocInstr, Instr.mk.injEq] at hv
  obtain ⟨hvd, -, hvh⟩ := hv
  cases vd <;> simp [relocDesc] at hvd
  rename_i o a
  obtain ⟨ho, ha⟩ := hvd
  obtain ⟨od, ol⟩ := o
  simp only [relocLocated, Located.mk.injEq] at ho
  obtain ⟨rfl, -⟩ := ho
  obtain ⟨li, rfl⟩ := reloc_float_inv ha
  cases t <;> simp [relocCastType] at ht
  rename_i t; cases t <;> simp [relocValType] at ht
  rw [hints_of_reloc hhh, hints_of_reloc hvh]
  exact ⟨_, _, _, _, rfl⟩

theorem reloc_f32LitAt_inv {e : Instr Loc} {b : BitVec 32}
    (h : relocInstr Loc.dummy e = Decompile.Convert.floatLit .f32 b) :
    ∃ lo lop li lc, e = f32LitAt b lo lop li lc := by
  cases hn : floatNeg 8 23 b.toNat
  · rw [F32FloatLitCompose.floatLit_f32_pos b hn] at h
    obtain ⟨lo, lc, rfl⟩ := reloc_f32CastAt_inv h
    exact ⟨lo, Loc.dummy, Loc.dummy, lc, by simp [f32LitAt, hn]⟩
  · rw [F32FloatLitCompose.floatLit_f32_neg b hn] at h
    obtain ⟨li, lop, lo, lc, rfl⟩ := reloc_f32NegCastAt_inv h
    exact ⟨lo, lop, li, lc, by simp [f32LitAt, hn]⟩

theorem expr_f32LitAt (b : BitVec 32) {ts : Array LToken} {n i : Nat} {r : List Token}
    (h : (KL ts).drop i =
      f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat) ++ .semi :: r) :
    ∃ lo lop li lc, frun (Parse.expr ts (n + 8) 0 false) i = .ok ((f32LitAt b lo lop li lc, .plain),
      i + (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)).length) := by
  obtain ⟨e, hp, hr⟩ := exprF32Lit b ts n i r h
  obtain ⟨lo, lop, li, lc, rfl⟩ := reloc_f32LitAt_inv hr
  exact ⟨lo, lop, li, lc, hp⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLit
