module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports.Shape
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.InlineExports Lower

private abbrev SpliceState := List (String × SubType) × Module Loc

private theorem spliceLoop {p : Module Loc} (hp : PlainInlineI32 p)
    (s : SpliceState) (f : Located (ModuleField Loc) → SpliceState →
      Except String (ForInStep SpliceState))
    (step : ∀ x, PlainField x.desc → ∀ z, f x z = pure (.yield (z.1, z.2 ++ [x]))) :
    forIn p s f = pure (s.1, s.2 ++ p) := by
  induction p generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons, step x (hp _ (by simp)), pure_bind]
    simpa using ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)) (s.1, s.2 ++ [x])

private theorem splices {p : Module Loc} (hp : PlainInlineI32 p) :
    expandSplices p = .ok p := by
  simp only [expandSplices]
  rw [spliceLoop hp]
  · rfl
  · rintro ⟨d, l⟩ hd z
    change PlainField d at hd
    cases hd <;> rfl

private theorem features {p : Module Loc} (hp : PlainInlineI32 p) :
    featureAnnotations p = .ok [] := by
  unfold featureAnnotations
  rw [List.flatMap_eq_nil_iff.mpr]
  · rfl
  · rintro ⟨d, l⟩ hf
    have h : PlainField d := hp _ hf
    cases h <;> rfl

private theorem noGuard {attrs : List Attribute} (ha : Inline attrs)
    (k : Target.ExternKind) (n : String) : guardedExportFields k n attrs = .ok [] := by
  unfold guardedExportFields
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro a h
    simp [(ha a h).2]

private theorem add {xs : List Target.Text.ModuleField} {x : Target.Text.ModuleField}
    (hs : Fields xs) (hx : Field x) : Fields (xs ++ [x]) := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · exact hs _ h
  · rwa [List.mem_singleton.mp h]

private theorem okBind {α β : Type} (a : α) (k : α → Except String β) :
    (Except.ok a >>= k) = k a := rfl

-- Invert successful field lowering. The code and the names can be arbitrary.
-- Only the absence of guarded sibling fields matters for this invariant.
private theorem step {st st' : FieldState} {C : FieldCtx} {f : Located (ModuleField Loc)}
    (hp : PlainField f.desc) (hs : Fields st.out) (ho : C.opts.owners = none)
    (h : lowerLocatedRec f st C = .ok st') : Fields st'.out := by
  obtain ⟨d, l⟩ := f
  change PlainField d at hp
  cases hp with
  | memory ha =>
    simp only [lowerLocatedRec, lowerField.eq_def, noGuard ha, okBind, segmentFields,
      List.mapM_nil, pure_bind, List.append_nil] at h
    obtain ⟨_, _, h⟩ := bindOk h
    cases h
    exact add hs .memory
  | global ha =>
    rw [lowerLocatedRec, lowerField] at h
    simp only [ho, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      noGuard ha, okBind, List.append_nil] at h
    obtain ⟨_, _, h⟩ := bindOk h
    obtain ⟨_, _, h⟩ := bindOk h
    cases h
    exact add hs .global

private theorem pass {p : Module Loc} (hp : PlainInlineI32 p) {st st' : FieldState}
    {C : FieldCtx} (ho : C.opts.owners = none) (hs : Fields st.out)
    (h : lowerFieldsRec p st C = .ok st') : Fields st'.out := by
  induction p generalizing st with
  | nil => rw [lowerFieldsRec] at h; cases h; exact hs
  | cons f fs ih =>
    rw [lowerFieldsRec] at h
    obtain ⟨s, he, ht⟩ := bindOk h
    exact ih (fun g hg => hp g (List.mem_cons_of_mem _ hg))
      (step (hp f (by simp)) hs ho he) ht

private theorem synth (r : String → String) (s : List (String × FuncType))
    (fs : List Target.Text.ModuleField) (d : Bool) : Fields (synthesizedFields r s fs d) := by
  intro f hf
  unfold synthesizedFields at hf
  rcases List.mem_append.mp hf with he | he
  · obtain ⟨n, _, hn⟩ := List.mem_filterMap.mp he
    split at hn
    · cases hn; constructor
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hn
      constructor
  · split at he
    · contradiction
    · obtain rfl := List.mem_singleton.mp he
      constructor

private theorem reorder {fs : List Target.Text.ModuleField} (hf : Fields fs) :
    reorderGuarded fs = fs := by
  have flat (xs : List Target.Text.ModuleField) (hx : Fields xs) :
      flattenGuarded xs [] 0 = (xs.map ([], ·), 0) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have ht := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      cases hx x (by simp) <;> simp [flattenGuarded, flattenGuardedField, ht]
  have need : reorderGuardedNeeded fs = false := by
    unfold reorderGuardedNeeded
    rw [flat fs hf]
    simp only [List.foldl_map]
    generalize ([] : List Guard) = ds
    induction fs generalizing ds with
    | nil => rfl
    | cons f fs ih =>
      have hi : isImportField f = false := by cases hf f (by simp) <;> rfl
      rw [List.foldl_cons]
      simp only [hi, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _
  simp [reorderGuarded, need]

public theorem lower {p : Module Loc} {t : Target.Text.Module}
    (hp : PlainInlineI32 p) (h : lowerModule p = .ok t) : Fields t.fields := by
  unfold lowerModule lowerModuleProv at h
  cases hm : lowerModuleAll p {} <;> simp [hm, Except.map] at h
  subst t
  unfold lowerModuleAll at hm
  simp only [splices hp, features hp, okBind, pure_bind, List.nil_append] at hm
  obtain ⟨_, _, hm⟩ := bindOk hm
  obtain ⟨⟨types, env⟩, _, hm⟩ := bindOk hm
  obtain ⟨_, _, hm⟩ := bindOk hm
  obtain ⟨_, _, hm⟩ := bindOk hm
  -- The first pass supplies the environment. The second pass supplies the emitted fields.
  obtain ⟨pre, _, hm⟩ := bindOk hm
  obtain ⟨st, hst, hm⟩ := bindOk hm
  have hout := pass hp (st := {env := env}) (st' := st) (C := _) rfl (by simp [Fields]) hst
  -- A recursive-type reuse error cannot contribute a successful output.
  split at hm
  · contradiction
  cases hm
  have finish (r s d) : Fields (reorderGuarded (st.out ++ synthesizedFields r s st.out d)) := by
    have hf : Fields (st.out ++ synthesizedFields r s st.out d) := by
      intro f h
      exact (List.mem_append.mp h).elim (hout f) (synth r s st.out d f)
    rwa [reorder hf]
  exact finish _ _ _

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports
