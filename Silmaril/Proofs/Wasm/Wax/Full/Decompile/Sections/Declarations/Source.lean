module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Sections.Source.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Stack.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Sections Declarations
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Lex FieldRoundTrip Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Validation
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

private theorem globalChars (i : Nat) :
    (Convert.globalName i).toList = 'g' :: '_' :: Nat.toDigits 10 i := by
  simp [Convert.globalName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits]; rfl

public theorem globalIdent (i : Nat) (c : Char) (hc : idCont c = false) :
    IdentOk (Convert.globalName i) c = true := by
  have noPrefix : fixedTokens.all (fun p => !(p.1.toList.take 2 == ['g', '_'])) = true := by decide
  have free : (fixedTokens.map (·.1)).contains (Convert.globalName i) = false := by
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
    rintro ⟨p, hp, he⟩
    have h := List.all_eq_true.mp noPrefix p hp
    rw [he, globalChars] at h
    simp at h
  have longer : NoLonger ('g' :: '_' :: Nat.toDigits 10 i) c = true := by
    unfold NoLonger
    rw [List.all_eq_true]
    intro p hp
    have h := List.all_eq_true.mp noPrefix p hp
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    right
    rw [Bool.eq_false_iff]
    intro hh
    obtain ⟨_, hx⟩ := List.isPrefixOf_iff_prefix.mp hh
    rw [← hx] at h
    simp at h
  simp only [IdentOk, globalChars, free, longer, hc]
  simp [List.all_eq_true, PlainStart]
  exact ⟨⟨⟨by decide, by decide⟩, by decide, (fun x hx => (MemPlainFuncSource.digit i x hx).1)⟩,
    (fun x hx => (MemPlainFuncSource.digit i x hx).2)⟩

variable (ms : List Wasm.MemoryType) (gs : List Cell)

private theorem globals (C : Context) :
    ∃ ts, globalsCheck? tyOkC constC C (gs.map Cell.global) = some ts := by
  induction gs generalizing C with
  | nil => exact ⟨[], rfl⟩
  | cons g gs ih =>
    let gt := C.closeGlobalType g.global.type
    have h : globalCheck? tyOkC constC C g.global = some gt := by with_unfolding_all rfl
    obtain ⟨ts, ht⟩ := ih { C with globals := C.globals ++ [gt] }
    exact ⟨gt :: ts, by simp only [List.map_cons, globalsCheck?, h, ht]⟩

public theorem validates_iff : (validate? (core ms gs)).isSome ↔ ∀ mt ∈ ms, mt.Valid := by
  obtain ⟨ts, ok⟩ := globals gs (moduleCtx' (core ms gs) [] [] [])
  unfold core at ok
  simp [validate?, checkModule?, core, defaultCheckers, ok, allPairs, memCheck, memTypeCheck,
    typesCheck?]

private theorem initEq (b : BitVec 32) :
    Convert.unascribe (Convert.intLit .i32 b) = intLitAt b Loc.dummy Loc.dummy Loc.dummy := by
  change Convert.unascribe (intLitAt b _ _ _) = _
  unfold intLitAt; split <;> rfl

private theorem globalEq (g : Cell) (i : Nat) :
    Convert.globalField (core ms gs) i g.global = .ok (Site.field { key := (g, i) }) := by
  obtain ⟨m, b⟩ := g
  cases m <;> simp only [Site.field, ← initEq] <;> with_unfolding_all rfl

public theorem fields (hv : ∀ mt ∈ ms, mt.Valid) : Fields (core ms gs) (ast ms gs) := by
  have valid := validate?_isSome_iff.mp ((validates_iff ms gs).mpr hv)
  obtain ⟨bs, hb, hflat⟩ := Stack.foldModule_of_valid valid
  have he : ExportOrder.ExportsInFieldOrder (core ms gs) := by
    simp [ExportOrder.ExportsInFieldOrder, Convert.loweredExports, core]
  refine ⟨⟨valid, he, by simp [core], rfl, rfl, rfl, rfl⟩, bs, hb, hflat,
    [], [], gs.zipIdx.map (fun x => Site.field { key := x }), [], .nil, .nil, ?_, ?_, ?_⟩
  · have aux (xs : List Cell) (k : Nat) :
        List.Forall₂ (fun x f => Convert.globalField (core ms gs) x.2 x.1 = .ok f)
          ((xs.map Cell.global).zipIdx k) ((xs.zipIdx k).map (fun x => Site.field { key := x })) := by
      induction xs generalizing k with
      | nil => exact .nil
      | cons g xs ih => exact .cons (globalEq ms gs g k) (ih (k+1))
    simpa [ExportOrder.ngi, core] using aux gs 0
  · simp [core]
  · simp [ast, MemPrefix.fields, core]; intros; rfl

public theorem readable : Readable (ast ms gs) := by
  intro f h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨mt, i⟩, _, rfl⟩ := List.mem_map.mp h
    have hi := MemPlainFuncSource.memIdent i ':' (by decide)
    have hrt := MemPlain.fieldRT_mem _ (MemPlain.waxAddr mt.address)
      (UInt64.ofNat mt.limits.min.val) (mt.limits.max.map fun x => UInt64.ofNat x.val) hi
    refine ⟨_, _, ?_, hrt⟩
    cases mt with
    | mk a lim => cases a <;> rfl
  · obtain ⟨⟨g, i⟩, _, rfl⟩ := List.mem_map.mp h
    refine ⟨_, _, ?_, GlobalRoundTrip.fieldRT_i32Global g.isMut _ g.bits (globalIdent i ':' (by decide))⟩
    have lit : intLitAt g.bits Loc.dummy Loc.dummy Loc.dummy = litWax .i32 g.bits := by
      erw [← intLit_eq_litWax .i32 g.bits]; rfl
    simp only [Site.field, lit]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations
