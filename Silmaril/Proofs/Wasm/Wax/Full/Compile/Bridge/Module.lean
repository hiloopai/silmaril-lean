module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Instr

public section

/-! # Bridge: the module embedding and projection are inverse

`toCoreModule t = .ok (m, l) ↔ toTargetModule m l = .ok t`, field by field.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Bridge

theorem toCoreExternType_eq_ok {d : Target.ImportDesc} {e : Silmaril.Wasm.ExternType} :
    toCoreExternType d = .ok e ↔ toTargetExternType e = d := by
  rcases d with ⟨_ | _, t⟩ | t | l | g | t <;> cases e <;>
    simp [toCoreExternType, toTargetExternType, toCoreIdx_eq_ok, toCoreTableType_eq_ok,
      toCoreMem_eq_ok, toCoreGlobalType_eq_ok]

theorem toCoreImport_eq_ok {t : Target.Import} {i : Silmaril.Wasm.Import} :
    toCoreImport t = .ok i ↔ toTargetImport i = t := by
  obtain ⟨m, n, d⟩ := t
  obtain ⟨m', n', e⟩ := i
  simp only [toCoreImport, toTargetImport, bind_eq_ok, ok_eq_ok, toCoreExternType_eq_ok,
    Target.Import.mk.injEq]
  constructor
  · rintro ⟨e', rfl, he⟩; cases he; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨e, rfl, rfl⟩

theorem toCoreExport_eq_ok {t : Target.Export} {e : Silmaril.Wasm.Export} :
    toCoreExport t = .ok e ↔ toTargetExport e = t := by
  obtain ⟨n, k, x⟩ := t
  obtain ⟨n', i⟩ := e
  cases k <;> cases i <;>
    simp [toCoreExport, toTargetExport, toCoreIdx_eq_ok] <;> grind

theorem toCoreFuncs_eq_ok : ∀ (ts : List Nat) (cs : List Target.Code)
    (fs : List Silmaril.Wasm.Func), toCoreFuncs ts cs = .ok fs ↔ toTargetFuncs fs = .ok (ts, cs)
  | [], [], fs => by cases fs <;> simp [toCoreFuncs, toTargetFuncs]
  | [], _ :: _, fs => by
    cases fs <;> simp [toCoreFuncs, toTargetFuncs]
  | _ :: _, [], fs => by
    cases fs <;> simp [toCoreFuncs, toTargetFuncs]
  | t :: ts, c :: cs, fs => by
    obtain ⟨ls, b⟩ := c
    have hl := mapRes_eq_ok (fun _ _ => toCoreVal_eq_ok) ls
    cases fs with
    | nil => simp [toCoreFuncs, toTargetFuncs]
    | cons f fs =>
      obtain ⟨ty, ls', b'⟩ := f
      simp only [toCoreFuncs, toTargetFuncs, bind_eq_ok, ok_eq_ok, toCoreIdx_eq_ok, hl,
        toCoreInstrs_eq_ok]
      constructor
      · rintro ⟨ty', rfl, ls'', rfl, b'', hb, fs', hr, he⟩
        simp only [List.cons.injEq] at he
        obtain ⟨hf, rfl⟩ := he
        cases hf
        rw [toCoreFuncs_eq_ok] at hr
        exact ⟨_, hb, _, hr, rfl⟩
      · rintro ⟨b'', hb, ⟨ts', cs'⟩, hr, he⟩
        simp only [Prod.mk.injEq, List.cons.injEq, Target.Code.mk.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := he
        rw [← toCoreFuncs_eq_ok] at hr
        exact ⟨ty, rfl, ls', rfl, b', hb, _, hr, rfl⟩

theorem tableHasDefaultInit_iff (t : Silmaril.Wasm.Table) :
    tableHasDefaultInit t = true ↔ t.init = [.refNull t.type.element.heap] := by
  obtain ⟨ty, init⟩ := t
  unfold tableHasDefaultInit
  split <;> simp_all

theorem toCoreTable_eq_ok {t : Target.Table} {c : Silmaril.Wasm.Table} {a : Bool} :
    toCoreTable t = .ok (c, a) ↔ toTargetTable c a = .ok t := by
  obtain ⟨ty, init⟩ := t
  obtain ⟨ty', init'⟩ := c
  have hd := tableHasDefaultInit_iff ⟨ty', init'⟩
  cases init <;> cases a <;>
    simp_all [toCoreTable, toTargetTable, toTargetTableInit, toCoreTableType_eq_ok,
      toCoreInstrs_eq_ok] <;> grind

theorem toCoreTables_eq_ok : ∀ (ts : List Target.Table) (cs : List Silmaril.Wasm.Table)
    (as : List Bool), toCoreTables ts = .ok (cs, as) ↔ toTargetTables cs as = .ok ts
  | [], cs, as => by cases cs <;> cases as <;> simp [toCoreTables, toTargetTables]
  | t :: ts, cs, as => by
    cases cs with
    | nil => cases as <;> simp [toCoreTables, toTargetTables]
    | cons c cs =>
      cases as with
      | nil => simp [toCoreTables, toTargetTables]
      | cons a as =>
        simp only [toCoreTables, toTargetTables, bind_eq_ok, ok_eq_ok]
        constructor
        · rintro ⟨⟨c', a'⟩, hc, ⟨cs', as'⟩, hr, he⟩
          simp only [Prod.mk.injEq, List.cons.injEq] at he
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
          exact ⟨t, toCoreTable_eq_ok.mp hc, ts, (toCoreTables_eq_ok ts _ _).mp hr, rfl⟩
        · rintro ⟨t', ht, ts', hr, he⟩
          simp only [List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨(c, a), toCoreTable_eq_ok.mpr ht, (_, _),
            (toCoreTables_eq_ok _ _ _).mpr hr, rfl⟩

theorem toCoreGlobal_eq_ok {t : Target.Global} {g : Silmaril.Wasm.Global} :
    toCoreGlobal t = .ok g ↔ toTargetGlobal g = .ok t := by
  obtain ⟨ty, init⟩ := t
  obtain ⟨ty', init'⟩ := g
  simp only [toCoreGlobal, toTargetGlobal, bind_eq_ok, ok_eq_ok, toCoreGlobalType_eq_ok,
    toCoreInstrs_eq_ok]
  constructor
  · rintro ⟨_, rfl, i, hi, he⟩
    cases he
    exact ⟨init, hi, rfl⟩
  · rintro ⟨i, hi, he⟩
    cases he
    exact ⟨ty', rfl, init', hi, rfl⟩


theorem mapRes_toCoreInstrs_eq_ok (l : List (List Target.BInstr))
    (l' : List (List Silmaril.Wasm.Instr)) :
    mapRes toCoreInstrs l = .ok l' ↔ mapRes toTargetInstrs l' = .ok l :=
  mapRes_iff (fun a b => toCoreInstrs_eq_ok a b) l l'

theorem toCoreElem_eq_ok {t : Target.Elem} {e : Silmaril.Wasm.Elem} :
    toCoreElem t = .ok e ↔ toTargetElem e = .ok t := by
  obtain ⟨ty, init, mode⟩ := t
  obtain ⟨ty', init', mode'⟩ := e
  cases mode <;> cases mode' <;>
    simp [toCoreElem, toTargetElem, toCoreRef_eq_ok, mapRes_toCoreInstrs_eq_ok,
      toCoreIdx_eq_ok, toCoreInstrs_eq_ok] <;> grind

theorem toCoreData_eq_ok {t : Target.Data} {d : Silmaril.Wasm.Data} :
    toCoreData t = .ok d ↔ toTargetData d = .ok t := by
  obtain ⟨b, mode⟩ := t
  obtain ⟨b', mode'⟩ := d
  cases mode <;> cases mode' <;>
    simp [toCoreData, toTargetData, toCoreIdx_eq_ok, toCoreInstrs_eq_ok] <;> grind


/-! ## Modules -/

set_option maxHeartbeats 1000000 in
theorem toCoreModule_eq_ok (t : Target.Module) (m : Silmaril.Wasm.Module) (l : Layout) :
    toCoreModule t = .ok (m, l) ↔ toTargetModule m l = .ok t := by
  have hTy := mapRes_iff (fun a b => (toCoreRec_eq_ok (t := a) (r := b)))
  have hIm := mapRes_eq_ok (fun a b => (toCoreImport_eq_ok (t := a) (i := b)))
  have hMe := mapRes_eq_ok (fun a b => (toCoreMem_eq_ok (l := a) (m := b)))
  have hTg := mapRes_eq_ok (fun a b =>
    (toCoreIdx_eq_ok (w := "type index") (n := a) (i := (b : Silmaril.Wasm.TypeIdx))))
  have hGl := mapRes_iff (fun a b => (toCoreGlobal_eq_ok (t := a) (g := b)))
  have hEx := mapRes_eq_ok (fun a b => (toCoreExport_eq_ok (t := a) (e := b)))
  have hSt := optRes_eq_ok (fun a b =>
    (toCoreIdx_eq_ok (w := "function index") (n := a) (i := (b : Silmaril.Wasm.FuncIdx))))
  have hEl := mapRes_iff (fun a b => (toCoreElem_eq_ok (t := a) (e := b)))
  have hDa := mapRes_iff (fun a b => (toCoreData_eq_ok (t := a) (d := b)))
  obtain ⟨types, imports, functions, tables, memories, tags, globals, exports, start, elem,
    code, data⟩ := t
  obtain ⟨mtypes, mimports, mtags, mglobals, mmemories, mtables, mfuncs, mdata, melems,
    mstart, mexports⟩ := m
  obtain ⟨ltables⟩ := l
  simp only [toCoreModule, toTargetModule, bind_eq_ok, ok_eq_ok]
  constructor
  · rintro ⟨ty, hty, im, him, fs, hfc, ⟨tbs, abs⟩, htb, mems, hmem, tgs, htg, gls, hgl,
      exs, hex, st, hst, els, hel, dts, hdt, he⟩
    simp only [Prod.mk.injEq, Silmaril.Wasm.Module.mk.injEq, Layout.mk.injEq] at he
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := he
    refine ⟨types, (hTy _ _).mp hty, (functions, code), (toCoreFuncs_eq_ok _ _ _).mp hfc,
      tables, (toCoreTables_eq_ok _ _ _).mp htb, globals, (hGl _ _).mp hgl, elem,
      (hEl _ _).mp hel, data, (hDa _ _).mp hdt, ?_⟩
    rw [(hIm _ _).mp him, (hMe _ _).mp hmem, (hTg _ _).mp htg, (hEx _ _).mp hex,
      (hSt _ _).mp hst]
  · rintro ⟨ty, hty, ⟨fs, cs⟩, hfc, tbs, htb, gls, hgl, els, hel, dts, hdt, he⟩
    simp only [Target.Module.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨mtypes, (hTy _ _).mpr hty, mimports, (hIm _ _).mpr rfl, mfuncs,
      (toCoreFuncs_eq_ok _ _ _).mpr hfc, (mtables, ltables), (toCoreTables_eq_ok _ _ _).mpr htb,
      mmemories, (hMe _ _).mpr rfl, mtags, (hTg _ _).mpr rfl, mglobals, (hGl _ _).mpr hgl,
      mexports, (hEx _ _).mpr rfl, mstart, (hSt _ _).mpr rfl, melems, (hEl _ _).mpr hel,
      mdata, (hDa _ _).mpr hdt, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge
