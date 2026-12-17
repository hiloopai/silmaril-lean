module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports.Shape
public import Silmaril.Wasm.Wax.Full.Compile.Text.DeclareRefs.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Sugar.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports

open Silmaril.Wasm.Wax.Full

private abbrev Refs := List Target.TIdx × List Target.TIdx × Nat

private theorem bodyEmpty {fs : List Target.Text.ModuleField} (hf : Fields fs)
    {step : Target.Text.ModuleField → Refs → Id (ForInStep Refs)} {z : Id Refs}
    (h : forIn fs (([], [], 0) : Refs) step = z)
    (each : ∀ x, Field x → ∀ s : Refs, s.1 = [] →
      ∃ t : Refs, step x s = pure (.yield t) ∧ t.1 = []) : z.run.1 = [] := by
  obtain ⟨t, ht, pt⟩ := loop (fun s : Refs => s.1 = []) fs ([], [], 0) step rfl
    (fun x hx => each x (hf x hx))
  rw [← h, ht]
  exact pt

-- With no functions, the reference declaration pass never accumulates a body reference.
private theorem declare (t : Target.Text.Module) (hf : Fields t.fields) :
    Resolve.declareRefs t = t := by
  unfold Resolve.declareRefs
  simp only [Id.run, bind]
  generalize he : forIn (m := Id) t.fields (([], [], 0) : Refs) _ = z
  have hb := bodyEmpty hf he (by
    intro x hx s hs
    cases hx <;> exact ⟨_, rfl, hs⟩)
  change z.1 = [] at hb
  simp [hb]
  rfl

public theorem preparedFields {t u : Target.Text.Module} (hf : Fields t.fields)
    (h : SugarExpand.expandChecked t = .ok u) : Fields (Resolve.declareRefs u).fields := by
  unfold SugarExpand.expandChecked at h
  obtain ⟨_, _, h⟩ := bindOk h
  cases h
  have hex : Fields (SugarExpand.expand t).fields := by
    intro x hx
    obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp hx
    cases hf f hmem <;> simp only [SugarExpand.field] <;> constructor
  rw [declare _ hex]
  exact hex

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports
