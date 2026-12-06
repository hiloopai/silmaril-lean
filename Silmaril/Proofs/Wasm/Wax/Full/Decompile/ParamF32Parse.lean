module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Parse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Thms

@[expose] public section

/-! # Proofs: the `f32` literal's AST and tokens, and the reduction of its module parse

* `floatLit_f32`, `reloc_ascribed`, `reloc_f32`: the literal's AST, and the relocation of a parsed
  ascription node;
* `f32LitKinds_eq`, `bodyHead_f32`, `drop_inner`: its token window;
* `parseTokens_constF32_of`, `parseString_render_constF32_of`, `sourcePrefix_constF32_of`: the
  module read-back, from `ConstModuleParse` with the body hypothesis `Task.exprF32Lit b`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32Parse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

theorem floatLit_f32 (b : BitVec 32) :
    Convert.floatLit .f32 b = Convert.mk (.cast
      (signedFloat (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)) (.ascribed .f32)) := rfl

theorem reloc_ascribed {e lit : Instr Loc} (st : SType) (l : Loc)
    (h : relocInstr Loc.dummy e = lit) :
    relocInstr Loc.dummy (mkI (.cast e (.ascribed st.full)) l) =
      Convert.mk (.cast lit (.ascribed st.full)) := by
  subst h
  cases st <;>
    simp [mkI, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc, relocHints,
      relocCastType, relocValType, SType.full]

theorem f32LitKinds_eq (neg : Bool) (mag : String) :
    f32LitKinds neg mag =
      .lparen :: (floatSignedKinds neg mag ++ [.colon, .ident SType.f32.name, .rparen]) := rfl

theorem bodyHead_f32 (neg : Bool) (mag : String) : BodyHead (f32LitKinds neg mag) :=
  ⟨.lparen, _, rfl, Or.inr (Or.inl rfl)⟩

/-- The inner window: after `(`, the signed float, then `: f32 )`. -/
theorem drop_inner {ts : Array LToken} {i : Nat} {neg : Bool} {mag : String} {r : List Token}
    (h : (KL ts).drop i = f32LitKinds neg mag ++ r) :
    (KL ts).drop (i + 1) =
        floatSignedKinds neg mag ++ .colon :: .ident SType.f32.name :: .rparen :: r ∧
      (KL ts).drop (i + 1 + (floatSignedKinds neg mag).length) =
        .colon :: .ident SType.f32.name :: .rparen :: r := by
  have h1 : (KL ts).drop (i + 1) =
      floatSignedKinds neg mag ++ .colon :: .ident SType.f32.name :: .rparen :: r :=
    fdrop_succ (t := .lparen) (by rw [h, f32LitKinds_eq]; simp)
  exact ⟨h1, fdrop_add h1⟩

/-- An ascribed parse of the inner signed float is the decompiled `f32` literal. -/
theorem reloc_f32 (b : BitVec 32) {e : Instr Loc} (l : Loc)
    (h : relocInstr Loc.dummy e = signedFloat (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)) :
    relocInstr Loc.dummy (mkI (.cast e (.ascribed SType.f32.full)) l) =
      Convert.floatLit .f32 b := by
  rw [reloc_ascribed .f32 l h, floatLit_f32]; rfl

theorem parseTokens_constF32_of {ts : Array LToken} (b : BitVec 32) (hT : Task.exprF32Lit b)
    (h : ts.toList.map (·.tok) = constModKinds "f32"
      (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat))) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .f32 (Convert.floatLit .f32 b) :=
  parseTokens_constBody_from (st := .f32) (d := 4) (bodyHead_f32 _ _)
    (fun n i r hn hd => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      exact hT ts m i r hd)
    (by decide) h

theorem parseString_render_constF32_of (b : BitVec 32) (hT : Task.exprF32Lit b) :
    ∃ s p, Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .f32 (Convert.floatLit .f32 b) := by
  obtain ⟨s, ts, hr, hl, hk⟩ := renderLex_constF32 b
  obtain ⟨p, hp, hrel⟩ := parseTokens_constF32_of b hT hk
  exact ⟨s, p, hr, by simp only [parseString, parseBytes, hl, hp], hrel⟩

theorem sourcePrefix_constF32_of (b : BitVec 32) (hT : Task.exprF32Lit b) :
    (RoundTrip.sourcePrefix (constF32 b)).map (relocModule Loc.dummy) =
      .ok (constModuleAst .f32 (Convert.floatLit .f32 b)) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constF32_of b hT
  rw [RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_constF32 b) hr hp]
  simp [Except.map, hrel]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32Parse
