module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValid.Thms

/-! Proofs for `Param/SourceKTrees`: composing the landed parse, lowering and resolve/validate
statements of the `KTree` profile. -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTrees

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem toOutput_of_same_total {fs : List (String × KFn)} (hnd : (fs.map Prod.fst).Nodup)
    (hcalls : callsOk fs = true)
    {p : Module Loc} (hp : SameUpToLoc p (ktreesAst fs)) :
    ∃ o, Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o := by
  have hE : KTreesElabsTo fs := ktreesElabsTo_of_callsOk fs hcalls
  have hl := lowerKTrees_of_ktreesElabsTo_total fs hnd hE p hp
  obtain ⟨o, ho, hv⟩ := resolve_validate_ktrees fs ((ktreesTyped_iff fs).2 hcalls) hnd
    (Lower.customDescriptorsOn p (Pipeline.moduleOptions {}))
  refine ⟨o, ?_, ho⟩
  have hm : Pipeline.moduleOptions {} = {} := rfl
  have hr : Pipeline.resolveOptions {} = {} := rfl
  simp only [Pipeline.toOutput, hm, hr, hl, ho, Except.mapError, bind, Except.bind]
  rw [hm] at hv
  simp [hv, pure, Except.pure]

/-! ## Compatibility with the bounded statements -/

theorem toOutput_of_same {fs : List (String × KFn)} (hnd : (fs.map Prod.fst).Nodup)
    (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel)
    {p : Module Loc} (hp : SameUpToLoc p (ktreesAst fs)) :
    ∃ o, Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  let _ := hd
  toOutput_of_same_total hnd hcalls hp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTrees
