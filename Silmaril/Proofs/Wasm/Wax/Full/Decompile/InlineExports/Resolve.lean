module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports.Prepare
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.InlineExports Resolve

private abbrev Scan := List Target.Export × List (Target.ExternKind × Nat)

/-- Before the next global, every global export already seen has a smaller index. -/
private def Inv (s : Scan) : Prop :=
  GlobalOrder s.1 ∧ ∀ e ∈ s.1, e.kind = .global → e.index < count s.2 .global

/-- The resolver appends one entry per name with the same current counter. -/
private theorem emit (ns : List String) (es : List Target.Export)
    (k : Target.ExternKind) (i : Nat) :
    forIn ns es (fun n acc => (pure (.yield (acc ++ [⟨n, k, i⟩])) : MM _)) =
      pure (es ++ ns.map fun n => ⟨n, k, i⟩) := by
  induction ns generalizing es with
  | nil => simp
  | cons n ns ih =>
    simp only [List.forIn_cons, pure_bind, ih, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append]

private theorem advance (z : Scan) (hz : Inv z) (k : Target.ExternKind) (ns : List String) :
    Inv (z.1 ++ ns.map (fun n => ⟨n, k, count z.2 k⟩), bump z.2 k) := by
  have inc : count z.2 .global ≤ count (bump z.2 k) .global := by
    by_cases hk : k = .global
    · subst k; exact Nat.le_succ _
    · rw [count_bump_other _ hk]
  refine ⟨List.pairwise_append.mpr ⟨hz.1, List.pairwise_map.mpr
    (List.pairwise_of_forall (fun _ _ _ _ => Nat.le_refl _)), ?_⟩, ?_⟩
  · intro a ha b hb ga gb
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hb
    change k = .global at gb
    subst k
    exact Nat.le_of_lt (hz.2 a ha ga)
  · intro e he ge
    rcases List.mem_append.mp he with hm | hm
    · exact Nat.lt_of_lt_of_le (hz.2 e hm ge) inc
    · obtain ⟨n, _, rfl⟩ := List.mem_map.mp hm
      change k = .global at ge
      subst k
      exact Nat.lt_succ_self _

private theorem noStart {fs : List Target.Text.ModuleField} (hf : Fields fs) :
    fs.findSome? (fun | .start f => some f | _ => none) = none := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have ht := ih (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    cases hf f (by simp) <;> exact ht

private theorem scan {fs : List Target.Text.ModuleField} (hf : Fields fs)
    {step : Target.Text.ModuleField → Scan → MM (ForInStep Scan)}
    {s : Scan} {u v : TypeUses}
    (h : (forIn fs (([], []) : Scan) step).run u = .ok (s, v))
    (each : ∀ f, Field f → ∀ z, Inv z → ∃ z', step f z = pure (.yield z') ∧ Inv z') :
    GlobalOrder s.1 := by
  obtain ⟨t, ht, pt⟩ := loop Inv fs ([], []) step (by simp [Inv, GlobalOrder])
    (fun x hx => each x (hf x hx))
  rw [ht] at h
  cases h
  exact pt.1

private theorem runOk {α β : Type} {x : MM α} {k : α → MM β} {b : β} {u v : TypeUses}
    (h : (x >>= k).run u = .ok (b, v)) :
    ∃ a w, x.run u = .ok (a, w) ∧ (k a).run w = .ok (b, v) := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, w⟩, ha, hk⟩ := bindOk h
  exact ⟨a, w, ha, hk⟩

public theorem resolve {t : Target.Text.Module} {o : Target.Output}
    (hf : Fields t.fields) (h : module_ {} t = .ok o) : GlobalOrder o.payload.exports := by
  unfold module_ at h
  obtain ⟨u, hu, h⟩ := bindOk h
  have hp : Fields (prepared {} u).fields := preparedFields hf hu
  -- Index spaces, explicit types, imports and function declarations.
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := bindOk h
  obtain ⟨⟨_, _⟩, _, h⟩ := bindOk h
  obtain ⟨⟨_, _⟩, _, h⟩ := bindOk h
  obtain ⟨⟨out, st⟩, hr, h⟩ := bindOk h
  cases h
  -- Skip body, table and initializer results. Keep the actual export loop equation.
  obtain ⟨_, _, _, hr⟩ := runOk hr
  obtain ⟨_, _, _, hr⟩ := runOk hr
  obtain ⟨_, _, _, hr⟩ := runOk hr
  obtain ⟨s, _, he, hr⟩ := runOk hr
  have ho := scan hp he (by
    intro f hfield z hz
    cases hfield
    · simp only [fieldImports, List.forIn_nil, pure_bind, emit]
      exact ⟨_, rfl, advance z hz .memory _⟩
    · simp only [fieldImports, List.forIn_nil, pure_bind, emit]
      exact ⟨_, rfl, advance z hz .global _⟩
    · exact ⟨z, rfl, hz⟩
    · exact ⟨z, rfl, hz⟩)
  -- Elements, data, tags and the final state read leave the export list unchanged.
  erw [noStart hp] at hr
  simp only [pure_bind] at hr
  obtain ⟨_, _, _, hr⟩ := runOk hr
  obtain ⟨_, _, _, hr⟩ := runOk hr
  obtain ⟨_, _, _, hr⟩ := runOk hr
  obtain ⟨_, _, _, hr⟩ := runOk hr
  cases hr
  exact ho

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports
