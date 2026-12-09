module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnResolve

@[expose] public section

/-! # Proofs: the resolver's full output for multi-function modules

See `Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Thms` for the statements.
`MultiFnResolveP.module_out` gives the resolver's output with its `name` maps as
`Resolve.named` of the index spaces. The closed forms here turn those into `multiNames`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnOutputP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP

theorem named_range (g : Nat → String) (n : Nat) :
    Resolve.named ((List.range n).map fun i => some (g i)).toArray =
      (List.range n).map fun i => (i, g i) := by
  simp only [Resolve.named, List.zipIdx_map, List.filterMap_map]
  rw [show ((fun x : Option String × Nat => Option.map (fun y => (x.2, y)) x.1) ∘
      Prod.map (fun i => some (g i)) id) = some ∘ (fun x => (x.2, g x.1)) from rfl,
    List.filterMap_eq_map]
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [List.getElem_zipIdx]

theorem zipIdx_zipIdx_map {α β : Type} (l : List α) (F : Nat → α → β) :
    l.zipIdx.zipIdx.map (fun p => (p.2, F p.2 p.1.1)) =
      l.zipIdx.map fun x => (x.2, F x.2 x.1) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [List.getElem_zipIdx]

theorem mout_eq (fs : List (String × MFn)) (R : MFn → List Target.BInstr) :
    mout fs R = multiOutput fs R := by
  have hl := zipIdx_zipIdx_map fs fun _ p =>
    (List.range (2 + p.2.nl)).map fun k => (k, Convert.localName k)
  simp only [mout, multiOutput, multiNames, mpayload_eq, fnSpace, dSpace, named_range]
  rw [hl]
  rfl

/-- **The resolver's full output** of `multiLowered fs`. -/
theorem module_output (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2)) :
    Resolve.module_ {} (multiLowered fs) = .ok (multiOutput fs R) := by
  rw [module_out fs R h, mout_eq]

/-- The `KTree` instance: the resolver's output of `ktreesLowered fs`, with each resolved body
projecting to the tree's code. -/
theorem module_output_ktrees (fs : List (String × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    ∃ R : MFn → List Target.BInstr,
      Resolve.module_ {} (ktreesLowered fs) =
        .ok (multiOutput (fs.map fun p => (p.1, kmfn p.2)) R) ∧
      ∀ p ∈ fs, Bridge.toCoreInstrs (R (kmfn p.2)) = .ok p.2.2.code := by
  have hR : ∀ p ∈ fs, resolvedOf fs.length (kmfn p.2) = KTreesSpaces.kbcode p.2.2 :=
    fun p hp => resolvedOf_eq (ktree (by simp [kmfn]) p.2.2 (hc p hp))
  refine ⟨resolvedOf fs.length, ?_, fun p hp => ?_⟩
  · rw [ktreesLowered_eq]
    refine module_output _ _ fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simp only [List.length_map]
    rw [hR q hq]
    exact ktree (by simp [kmfn]) q.2.2 (hc q hq)
  · rw [hR p hp]
    exact KTreesSpaces.toCore_kbcode hlen p.2.2 (hc p hp)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnOutputP
