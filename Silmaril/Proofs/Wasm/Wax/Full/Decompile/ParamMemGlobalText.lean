module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalText.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalText

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open FieldSeqParse FieldRoundTrip MemPrefix ExportGlobalRoundTrip

private def segment (mt : Wasm.MemoryType) (i : Nat) : FieldSeg × String :=
  let x := Convert.memName i
  let a := MemPlain.waxAddr mt.address
  let lo := UInt64.ofNat mt.limits.min.val
  let hi := mt.limits.max.map fun h => UInt64.ofNat h.val
  (MemPlain.memSeg x a lo hi, MemPlain.memText x a lo hi)

public theorem renderParse (ms : List Wasm.MemoryType) (k : Nat) (tail : List (FieldSeg × String))
    (ht : ∀ t ∈ tail, FieldRT t.1 t.2) :
    let m := fields ms k ++ tail.map (fun t => t.1.target)
    ∃ s p, Render.render m = .ok s ∧ parseString s = .ok p ∧ relocModule Loc.dummy p = m := by
  let segs := (ms.zipIdx k).map (fun (mt, i) => segment mt i) ++ tail
  have ok : ∀ t ∈ segs, FieldRT t.1 t.2 := by
    intro t h
    simp only [segs, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨mt, i⟩, _, rfl⟩ | h
    · exact MemPlain.fieldRT_mem _ _ _ _ (MemPlainFuncSource.memIdent i ':' (by decide))
    · exact ht t h
  have target (mt : Wasm.MemoryType) (i : Nat) : (segment mt i).1.target = Convert.memField {} i mt := by
    obtain ⟨a, lim⟩ := mt; cases a <;> rfl
  simpa [segs, fields, Function.comp_def, target] using parseString_render_fields segs ok

public theorem splitLocated (ms : List Wasm.MemoryType) (k : Nat) (tail p : Module Loc)
    (h : relocModule Loc.dummy p = fields ms k ++ tail) :
    ∃ sites : List Site, ∃ q, sites.map Site.key = ms.zipIdx k ∧
      p = sites.map Site.field ++ q ∧ relocModule Loc.dummy q = tail := by
  unfold relocModule fields at h
  induction ms generalizing k p with
  | nil => exact ⟨[], p, rfl, rfl, h⟩
  | cons mt ms ih =>
    cases p <;> simp [relocLocatedFields] at h
    rename_i f fs
    have hf : relocModule Loc.dummy [f] = [MemPlain.memTarget (Convert.memName k)
        (MemPlain.waxAddr mt.address) (UInt64.ofNat mt.limits.min.val)
        (mt.limits.max.map fun x => UInt64.ofNat x.val)] := by
      rw [relocModule, relocLocatedFields, h.1]; rfl
    obtain ⟨l, a, ha⟩ := MemPlain.memAstAt_of_reloc hf
    obtain ⟨ss, q, keys, rfl, hq⟩ := ih (k + 1) fs h.2
    refine ⟨⟨(mt, k), l, a⟩ :: ss, q, by simp [keys], ?_, hq⟩
    exact congrArg (· :: _) (List.cons.inj ha).1

variable (rs : List MemGlobal.Row) (b : BitVec 32) (n : String)

public theorem text : ∃ s p, Render.render (MemGlobal.ast rs b n) = .ok s ∧
    parseString s = .ok p ∧ relocModule Loc.dummy p = MemGlobal.ast rs b n := by
  have name : Convert.globalName 0 = "g_0" := by
    simp only [Convert.globalName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
    rfl
  have lit : Convert.unascribe (Convert.intLit .i32 b) = litWax .i32 b := by
    erw [← intLit_eq_litWax .i32 b]
    simp only [Convert.intLit]
    split <;> rfl
  let t := (exportI32GlobalSeg n false "g_0" b, exportI32GlobalText n false "g_0" b)
  have ok : FieldRT t.1 t.2 := fieldRT_exportI32Global n false "g_0" b (by decide)
  have eq : fields (rs.map Prod.snd) 0 ++ [t.1.target] = MemGlobal.ast rs b n := by
    unfold MemGlobal.ast; rw [lit, name]; rfl
  simpa only [List.map_cons, List.map_nil, eq] using
    renderParse (rs.map Prod.snd) 0 [t] (by simpa using ok)

public theorem sourcePrefix (hv : ∀ r ∈ rs, r.2.Valid) :
    ∃ p, RoundTrip.sourcePrefix (MemGlobal.core rs b n) = .ok p ∧
      relocModule Loc.dummy p = MemGlobal.ast rs b n := by
  obtain ⟨s, p, hr, hp, he⟩ := text rs b n
  refine ⟨p, ?_, he⟩
  simp [RoundTrip.sourcePrefix, MemGlobal.decompile rs b n hv, hr, hp, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalText
