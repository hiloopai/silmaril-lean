module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: a module equal to `lcAst fs` up to locations is the located `ktreesAstAt`

`fieldW i t name B` is `lcFnField`'s field with the body `B`. Relocating `lcAst fs` to
`Loc.dummy` relocates only the bodies (`reloc_lcAst`). Inverting field by field, as for
`ktreesAst` (`KTreesLowerPrefix`), gives the located module `ktreesAstAt (mK (lcFns fs))`, whose
bodies relocate to the relocated `lcWax f`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallLowerInv

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `lcFnField`'s field shape with the body `B`. -/
def fieldW (i : Nat) (t : Silmaril.Wasm.IntType) (name : String) (B : List (Instr Loc)) :
    Located (ModuleField Loc) :=
  let vt := Convert.numType (.int t)
  Convert.L (.func (Convert.ident (Convert.funcName i))
    (some (Convert.ident (Convert.typeName (tyNum t))))
    (some ⟨[Convert.L (some (Convert.ident (Convert.localName 0)), vt),
      Convert.L (some (Convert.ident (Convert.localName 1)), vt)], [vt]⟩)
    (none, B) [Convert.stringAttr "export" name])

theorem reloc_binTypeField (t : Silmaril.Wasm.IntType) :
    relocLocatedField Loc.dummy (binTypeField t) = binTypeField t := by
  cases t <;> rfl

theorem reloc_lcFnField (i : Nat) (f : LCFn) (name : String) :
    relocLocatedField Loc.dummy (lcFnField i f name) =
      fieldW i f.t name (relocInstrs Loc.dummy (lcWax f)) := by
  cases h : f.t <;>
    simp [lcFnField, fieldW, h, relocLocatedField, relocField, relocIdent, Convert.ident,
      Convert.L, Located.noLoc, relocFuncType, relocValType, Convert.numType, Convert.stringAttr,
      relocAttribute, relocOptInstr, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc,
      relocHints, Convert.noLoc]

theorem ident_inv {x : Ident} {s : String} (h : relocIdent Loc.dummy x = Convert.ident s) :
    x = ⟨s, x.loc⟩ := by
  obtain ⟨d, l⟩ := x
  simp only [relocIdent, Convert.ident, Convert.L, Located.noLoc, Located.mk.injEq] at h
  simp [h.1]

theorem valType_num {v : ValType} {t : Silmaril.Wasm.IntType}
    (h : relocValType Loc.dummy v = Convert.numType (.int t)) : v = Convert.numType (.int t) := by
  cases t <;> cases v <;> simp_all [relocValType, Convert.numType]

theorem ktypeAt_of_reloc (t : Silmaril.Wasm.IntType) (f : Located (ModuleField Loc))
    (hf : relocLocatedField Loc.dummy f = binTypeField t) : ∃ L, f = ktypeAt t L := by
  obtain ⟨d, floc⟩ := f
  simp only [relocLocatedField, binTypeField, Convert.L, Located.noLoc, Located.mk.injEq] at hf
  obtain ⟨hd, -⟩ := hf
  cases d <;> simp only [relocField, reduceCtorEq, ModuleField.type_.injEq] at hd
  rename_i r
  rcases r with _ | ⟨⟨⟨x, ⟨ty, sup, fin, desc, descr⟩⟩, le⟩, _ | _⟩ <;>
    simp [relocRecType] at hd
  obtain ⟨hx, hs⟩ := hd
  have hx' := ident_inv (s := Convert.typeName (tyNum t)) (by simpa [Convert.ident, Convert.L,
    Located.noLoc] using hx)
  simp only [relocSubType, SubType.mk.injEq] at hs
  obtain ⟨hty, hsup, hfin, hdesc, hdescr⟩ := hs
  cases sup <;> simp at hsup
  cases desc <;> simp at hdesc
  cases descr <;> simp at hdescr
  subst hfin
  cases ty <;> simp only [relocCompType, reduceCtorEq, CompType.func.injEq] at hty
  rename_i s
  obtain ⟨ps, rs⟩ := s
  simp only [relocFuncType, FuncType.mk.injEq] at hty
  obtain ⟨hp, hr⟩ := hty
  rcases ps with _ | ⟨⟨⟨o0, v0⟩, l0⟩, _ | ⟨⟨⟨o1, v1⟩, l1⟩, _ | _⟩⟩ <;> simp at hp
  rcases rs with _ | ⟨r0, _ | _⟩ <;> simp at hr
  cases o0 <;> cases o1 <;> simp at hp
  obtain ⟨h0, h1⟩ := hp
  refine ⟨⟨floc, le, x.loc, l0, l1⟩, ?_⟩
  rw [hx', valType_num h0, valType_num h1, valType_num hr]
  rfl

theorem kfnAt_of_reloc (i : Nat) (t : Silmaril.Wasm.IntType) (name : String)
    (B : List (Instr Loc)) (f : Located (ModuleField Loc))
    (hf : relocLocatedField Loc.dummy f = fieldW i t name B) :
    ∃ L, f = kfnAt i ⟨t, .param 0⟩ name L ∧ relocInstrs Loc.dummy L.body = B := by
  obtain ⟨d, floc⟩ := f
  simp only [relocLocatedField, fieldW, Convert.L, Located.noLoc, Located.mk.injEq] at hf
  obtain ⟨hd, -⟩ := hf
  cases d <;> simp only [relocField, reduceCtorEq] at hd
  rename_i x ty s body as
  obtain ⟨lb, bs⟩ := body
  simp only [ModuleField.func.injEq, Prod.mk.injEq] at hd
  obtain ⟨hx, hty, hs, ⟨hlb, hbs⟩, has⟩ := hd
  have hx' := ident_inv hx
  cases ty <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hty
  rename_i ty
  have hty' := ident_inv hty
  cases s <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hs
  rename_i s
  cases lb <;> simp only [Option.map, reduceCtorEq] at hlb
  obtain ⟨ps, rs⟩ := s
  simp only [relocFuncType, FuncType.mk.injEq] at hs
  obtain ⟨hp, hr⟩ := hs
  rcases ps with _ | ⟨⟨⟨o0, v0⟩, l0⟩, _ | ⟨⟨⟨o1, v1⟩, l1⟩, _ | _⟩⟩ <;> simp at hp
  rcases rs with _ | ⟨r0, _ | _⟩ <;> simp at hr
  cases o0 <;> cases o1 <;> simp at hp
  rename_i x0 x1
  obtain ⟨⟨h00, h01⟩, h10, h11⟩ := hp
  have hx0 := ident_inv (s := Convert.localName 0) (by simpa [Convert.ident, Convert.L,
    Located.noLoc] using h00)
  have hx1 := ident_inv (s := Convert.localName 1) (by simpa [Convert.ident, Convert.L,
    Located.noLoc] using h10)
  rcases as with _ | ⟨⟨an, av, ag, asp⟩, _ | _⟩ <;> simp [Convert.stringAttr] at has
  simp only [relocAttribute, Attribute.mk.injEq] at has
  obtain ⟨han, hav, hag, -⟩ := has
  subst han
  cases ag <;> simp at hag
  cases av <;> simp [relocOptInstr] at hav
  rename_i v
  obtain ⟨lv, rfl⟩ := ConstReloc.string_inv (l' := Loc.dummy)
    (by simpa [Convert.mk, Instr.noLoc, Instr.ofDesc] using hav)
  refine ⟨⟨floc, x.loc, ty.loc, x0.loc, x1.loc, l0, l1, lv, asp, bs⟩, ?_, hbs⟩
  rw [hx', hty', hx0, hx1, valType_num h01, valType_num h11, valType_num hr]
  rfl

theorem fields_of_reloc : ∀ (fs : List (String × LCFn)) (k : Nat)
    (ps : List (Located (ModuleField Loc))),
    relocLocatedFields Loc.dummy ps =
      (fs.zipIdx k).map (fun x => fieldW x.2 x.1.2.t x.1.1 (relocInstrs Loc.dummy (lcWax x.1.2))) →
    ∃ Ls : List KFnLocs,
      ps = (((mK (lcFns fs)).zipIdx k).zip Ls).map (fun y => kfnAt y.1.2 y.1.1.2 y.1.1.1 y.2) ∧
      Ls.length = fs.length ∧ LCBodiesOk fs Ls
  | [], k, ps, h => by
    cases ps with
    | nil => exact ⟨[], rfl, rfl, by simp [LCBodiesOk]⟩
    | cons p ps => simp [relocLocatedFields] at h
  | (name, f) :: fs, k, ps, h => by
    cases ps with
    | nil => simp [relocLocatedFields] at h
    | cons p ps =>
      simp only [relocLocatedFields, List.zipIdx_cons, List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨L, rfl, hL⟩ := kfnAt_of_reloc k f.t name _ p h1
      obtain ⟨Ls, rfl, hlen, hok⟩ := fields_of_reloc fs (k + 1) ps h2
      refine ⟨L :: Ls, by simp [mK, lcFns, LCFn.toM], by simp [hlen], ?_⟩
      intro x hx
      simp only [List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hL
      · exact hok x hx

theorem relocLocatedFields_map (l : Loc) :
    ∀ ps : List (Located (ModuleField Loc)),
      relocLocatedFields l ps = ps.map (relocLocatedField l)
  | [] => by simp [relocLocatedFields]
  | p :: ps => by simp [relocLocatedFields, relocLocatedFields_map l ps]

/-- **Inversion**: a module equal to `lcAst fs` up to locations is the located module, with
bodies relocating to the relocated statements. -/
theorem lcAstAt_of_sameUpToLoc (fs : List (String × LCFn)) {p : Module Loc}
    (h : SameUpToLoc p (lcAst fs)) :
    ∃ T0 T1 Ls, p = ktreesAstAt (mK (lcFns fs)) T0 T1 Ls ∧ Ls.length = fs.length ∧
      LCBodiesOk fs Ls := by
  have h' := (sameUpToLoc_iff Loc.dummy).mp h
  rcases p with _ | ⟨p0, _ | ⟨p1, ps⟩⟩ <;>
    simp [relocModule, relocLocatedFields, lcAst, reloc_binTypeField] at h'
  obtain ⟨h0, h1, h2⟩ := h'
  obtain ⟨T0, rfl⟩ := ktypeAt_of_reloc .i32 p0 h0
  obtain ⟨T1, rfl⟩ := ktypeAt_of_reloc .i64 p1 h1
  obtain ⟨Ls, rfl, hlen, hok⟩ := fields_of_reloc fs 0 ps (by
    rw [h2, relocLocatedFields_map, List.map_map]
    exact List.map_congr_left fun x _ => reloc_lcFnField x.2 x.1.2 x.1.1)
  exact ⟨T0, T1, Ls, rfl, hlen, hok⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallLowerInv
