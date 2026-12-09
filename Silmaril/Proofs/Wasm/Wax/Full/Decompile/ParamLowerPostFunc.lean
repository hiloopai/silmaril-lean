module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPostFunc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Thms

@[expose] public section

/-! # Proofs: the post-pass on an emitted function field -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param



theorem flatten_plain : ∀ (fs : List Target.Text.ModuleField) (g : Lower.Guard) (n : Nat),
    (∀ f ∈ fs, isModuleIf f = false) → Lower.flattenGuarded fs g n = (fs.map (g, ·), n) := by
  intro fs; induction fs with
  | nil => intro g n _; rfl
  | cons f fs ih =>
    intro g n h
    have hf := h f (List.mem_cons_self ..)
    rw [Lower.flattenGuarded]
    have : Lower.flattenGuardedField f g n = ([(g, f)], n) := by
      cases f <;> first | rfl | (simp [isModuleIf] at hf)
    rw [this]
    simp only
    rw [ih g n (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem foldl_noImport : ∀ (l : List (Lower.Guard × Target.Text.ModuleField)) (defs : List Lower.Guard),
    (∀ p ∈ l, Lower.isImportField p.2 = false) →
    (l.foldl (fun (acc : List Lower.Guard × Bool) (gf : Lower.Guard × Target.Text.ModuleField) =>
      if Lower.isImportField gf.2 then (acc.1, acc.2 || acc.1.any (!Lower.mutuallyExclusive · gf.1))
      else (if Lower.isDefiningField gf.2 then gf.1 :: acc.1 else acc.1, acc.2)) (defs, false)).2 = false := by
  intro l; induction l with
  | nil => intro _ _; rfl
  | cons p l ih =>
    intro defs h
    simp only [List.foldl_cons, h p (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
    exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem reorderNeeded_false (fs : List Target.Text.ModuleField) (h : ∀ f ∈ fs, NoImportIf f) :
    Lower.reorderGuardedNeeded fs = false := by
  unfold Lower.reorderGuardedNeeded
  rw [flatten_plain fs [] 0 (fun f hf => (h f hf).2)]
  exact foldl_noImport _ _ (by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
    exact (h f hf).1)
theorem reorder_id (fs : List Target.Text.ModuleField) (h : ∀ f ∈ fs, NoImportIf f) :
    Lower.reorderGuarded fs = fs := by
  unfold Lower.reorderGuarded
  rw [reorderNeeded_false fs h]
  rfl

theorem synth_noImportIf (remap : String → String) (sigs : List (String × Silmaril.Wasm.Wax.Full.FuncType))
    (fs : List Target.Text.ModuleField) (d : Bool) :
    ∀ f ∈ Lower.synthesizedFields remap sigs fs d, NoImportIf f := by
  intro f hf
  unfold Lower.synthesizedFields at hf
  simp only [List.mem_append, List.mem_filterMap] at hf
  rcases hf with ⟨n, -, hn⟩ | hf
  · split at hn
    · cases hn; exact ⟨rfl, rfl⟩
    · obtain ⟨sg, -, rfl⟩ := Option.map_eq_some_iff.mp hn
      exact ⟨rfl, rfl⟩
  · split at hf
    · simp at hf
    · simp only [List.mem_singleton] at hf; subst hf; exact ⟨rfl, rfl⟩
theorem post_func (remap : String → String) (P : Pipeline.Provenance.Piece) (id : Option String)
    (tu : Target.TTypeUse) (ls : List (Option String × Target.TValType))
    (code : List Target.TInstr) (es : List String) (pr : Option Target.Priority) :
    let field : Target.Text.ModuleField := .func id tu ls code es pr
    let out := [constTypesField remap, field]
    postPassOf remap (Lower.FieldState.mk constEnv out none [] [.leaf 0, P]
        (!([field].any isModuleIf)) [] []) = (do
      recSentinel out
      let synth := Lower.synthesizedFields remap [] out
      pure ({ name := none, fields := out ++ synth }, [.leaf 0, P] ++ synth.map fun _ => .leaf 0,
        true, [], [])) := by
  intro field out
  have hno : ∀ f ∈ out ++ Lower.synthesizedFields remap [] out, NoImportIf f := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · simp only [out, field, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact synth_noImportIf _ _ _ _ f hf
  unfold postPassOf recSentinel
  dsimp only
  simp only [Bool.not_false]
  rw [reorder_id _ hno, reorderNeeded_false _ hno]
  cases List.find? (fun x => x.startsWith "<rec-reuse:")
      (List.flatMap (fun f => Lower.fieldTypeRefs f ++ List.flatMap Lower.typeRefs (Lower.fieldInstrs f)) out) with
  | none => simp [field, isModuleIf, out]
  | some n =>
    have hbt : ∀ {α β : Type} (e : String) (f : α → Except String β),
        ((throw e : Except String α) >>= f) = throw e := fun _ _ => rfl
    simp only [hbt]
theorem lowerFuncWith_func {lanes t name typ sign body attrs label f}
    (h : Lower.lowerFuncWith lanes t name typ sign body attrs label = .ok f) :
    ∃ id tu ls code es pr, f = Target.Text.ModuleField.func id tu ls code es pr := by
  unfold Lower.lowerFuncWith at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨_, _, _, _, _, _, rfl⟩
theorem lowerModuleAll_constAst_out (b : BitVec 32) : Lower.lowerModuleAll (constAst b) {} = (do
    let (typed, store) ← Lower.liftDiag (Elab.run constEnv
      (Elab.elabFuncWith (constFieldCtx b).cfg [] [.i32] [Decompile.Convert.intLit .i32 b] Loc.dummy none))
    let field ← Lower.lowerFuncWith (constFieldCtx b).lanes
      ⟨store, { remap := (constFieldCtx b).info.remap, structFields := (constFieldCtx b).info.structFields }⟩
      (Located.noLoc "f_0") (some (Located.noLoc "t_0")) (some ⟨[], [.i32]⟩) typed [exportRun] none
    let out := [constTypesField (constFieldCtx b).info.remap, field]
    recSentinel out
    let synth := Lower.synthesizedFields (constFieldCtx b).info.remap [] out
    pure ({ name := none, fields := out ++ synth },
      [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])] ++ synth.map fun _ => .leaf 0,
      true, [], [])) := by
  rw [lowerModuleAll_constAst_elab]
  refine congrArg (fun k => _ >>= k) (funext fun p => ?_)
  obtain ⟨typed, store⟩ := p
  dsimp only
  generalize hl : Lower.lowerFuncWith _ _ _ _ _ _ _ _ = x
  cases x with
  | error e => rfl
  | ok f =>
    obtain ⟨id, tu, ls, code, es, pr, rfl⟩ := lowerFuncWith_func hl
    exact post_func _ _ id tu ls code es pr

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
