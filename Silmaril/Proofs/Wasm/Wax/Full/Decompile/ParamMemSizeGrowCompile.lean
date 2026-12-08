module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFunc.Thms

/-! # Instantiate the plain-memory function shell with size and growth. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowCompile

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow

open Lower

variable (e : Chain)

private theorem preorder : Target.preorderList (symbolic e) = symbolic e := by
  have app (xs ys : List Target.TInstr) :
      Target.preorderList (xs ++ ys) = Target.preorderList xs ++ Target.preorderList ys := by
    induction xs <;> simp_all [Target.preorderList]
  induction e <;> simp_all [symbolic, Target.preorderList, Target.Instr.preorder]

private theorem noRefs : (symbolic e).flatMap typeRefs = [] ∧ refFuncs (symbolic e) = [] := by
  unfold refFuncs
  induction e <;> simp_all [symbolic, typeRefs]

private theorem sugar : SugarExpand.instrs (symbolic e) = symbolic e ∧
    SugarExpand.checkInstrs (symbolic e) = .ok () := by
  have app (xs ys : List Target.TInstr) :
      SugarExpand.instrs (xs ++ ys) = SugarExpand.instrs xs ++ SugarExpand.instrs ys ∧
      SugarExpand.checkInstrs (xs ++ ys) = (SugarExpand.checkInstrs xs >>= fun _ => SugarExpand.checkInstrs ys) := by
    induction xs <;> simp_all [SugarExpand.instrs, SugarExpand.checkInstrs, bind_assoc]
  induction e <;> simp_all [symbolic, SugarExpand.instrs, SugarExpand.instr,
    SugarExpand.checkInstrs, SugarExpand.checkInstr]
  rfl

private theorem detach : Target.detachHints (resolved e) = (resolved e, []) := by
  have acc (xs : List Target.BInstr) (n : Nat) :
      Target.detachList (resolved e ++ xs) n =
        let z := Target.detachList xs (n + (resolved e).length)
        (resolved e ++ z.1, z.2) := by
    induction e generalizing n xs with
    | size x => simp [resolved, Target.detachList, Target.detachInstr]
    | grow x d ih =>
      simp only [resolved, List.append_assoc, ih]
      simp [Target.detachList, Target.detachInstr, Nat.add_assoc]
  simpa [Target.detachHints, Target.detachList] using congrArg (fun z => (z.1, z.2.2)) (acc [] 0)

private theorem labels : Resolve.labelNames (symbolic e) = [] := by
  have aux (f : Target.TInstr → Option (Option String))
      (hs : ∀ x, f (.memorySize x) = none) (hg : ∀ x, f (.memoryGrow x) = none) :
      (symbolic e).filterMap f = [] := by
    induction e <;> simp_all [symbolic]
  unfold Resolve.labelNames
  rw [preorder, aux] <;> intros <;> rfl

private theorem resolves (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (ht : e.Typed ms a) : MemPlainFunc.Resolves ms (symbolic e) (resolved e) := by
  have ref : Resolve.refFuncs (symbolic e) = [] := by
    clear ht
    rw [Resolve.refFuncs, preorder]
    induction e <;> simp_all [symbolic]
  exact ⟨preorder e, (noRefs e).1, (noRefs e).2, (sugar e).1, (sugar e).2,
    ref, labels e, resolve_body ms a e ht, detach e⟩

public theorem located (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (p : Module Loc)
    (hp : relocModule Loc.dummy p = ast ms a e) :
    ∃ t o, Lower.lowerModule p = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      o.payload = payload ms a (resolved e) ∧ RoundTrip.compileCore p = .ok (core ms a e) :=
  MemPlainFunc.located ms a e.wax (symbolic e) (resolved e) e.code hv
    (fun i hi refs env hm loc => by
      obtain ⟨y, store, he, hl⟩ := located_function ms a e ht i hi refs false env hm loc
      exact ⟨y, store, he, fun L info st => by rw [hl L]; rfl⟩)
    (resolves ms a e ht) (project_body e) p hp

public theorem normalized (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (bound : Fits ms e)
    (b : ByteArray) (hb : Wasm.Binary.Core.Decode.decodeModule b = .ok (core ms a e)) :
    ∃ p, Convert.decompileBytes b = .ok (ast ms a e) ∧
      Render.render (ast ms a e) = .ok (source ms a e) ∧
      parseString (source ms a e) = .ok p ∧ RoundTrip.compileCore p = .ok (core ms a e) ∧
      (RoundTrip.compileCore p >>= Wasm.Binaryen.Exe.encodeModule?) = .ok (fileBytes ms a e) ∧
      Wasm.Binary.Core.canonical? b = some (fileBytes ms a e) := by
  obtain ⟨p, _, hr, hp, hloc, read⟩ := MemSizeGrowParse.source_prefix ms a e hv ht
  obtain ⟨_, _, _, _, _, hc⟩ := located ms a e hv ht p hloc
  obtain ⟨hw, _, _, _, _, hall⟩ := bytes_output ms a e hv ht bound
  exact ⟨p, read b hb, hr, hp, hc, by rw [hc]; exact hw, (hall b hb).2⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowCompile
