module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Stack.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Sections
open Silmaril.Wasm.Wax.Full.Decompile.ExportOrder

variable {α β : Type}

private theorem bind_ok (a : Convert.M α) (k : α → Convert.M β) (b : β) :
    (a >>= k) = .ok b ↔ ∃ x, a = .ok x ∧ k x = .ok b := by
  cases a <;> simp [bind, Except.bind]

private theorem pure_ok (a b : α) : (pure a : Convert.M α) = .ok b ↔ b = a := by
  change Except.ok a = (Except.ok b : Convert.M α) ↔ _
  rw [Except.ok.injEq, eq_comm]

private theorem map_ok (f : α → Convert.M β) (xs : List α) (ys : List β) :
    xs.mapM f = .ok ys ↔ List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil => simp [List.forall₂_nil_left_iff, pure_ok]
  | cons x xs ih =>
    simp only [List.mapM_cons, bind_ok, pure_ok, ih, List.forall₂_cons_left_iff]
    exact ⟨fun ⟨y, hy, zs, hz, he⟩ => ⟨y, zs, hy, hz, he⟩,
      fun ⟨y, zs, hy, hz, he⟩ => ⟨y, hy, zs, hz, he⟩⟩

private def step (m : Wasm.Module) (acc : Module Loc × Nat × Nat) (im : Wasm.Import) :
    Convert.M (Module Loc × Nat × Nat) := do
  let (fs, c) := acc
  let (f, c') ← Convert.importField m c im
  pure (fs ++ [f], c')

private theorem fold_imports (m : Wasm.Module) (ims : List Wasm.Import)
    (pre out : Module Loc) (c : Nat × Nat) :
    (∃ last, ims.foldlM (step m) (pre, c) = .ok (out, last)) ↔
      ∃ fs, Imports m c ims fs ∧ out = pre ++ fs := by
  induction ims generalizing pre c with
  | nil =>
    constructor
    · rintro ⟨last, h⟩
      cases h
      exact ⟨[], .nil, (List.append_nil _).symm⟩
    · rintro ⟨fs, h, rfl⟩
      cases h
      exact ⟨c, by rw [List.append_nil]; rfl⟩
  | cons im ims ih =>
    constructor
    · rintro ⟨last, h⟩
      rw [List.foldlM_cons, bind_ok] at h
      obtain ⟨acc, hs, ht⟩ := h
      unfold step at hs
      rw [bind_ok] at hs
      obtain ⟨⟨f, c'⟩, hf, ha⟩ := hs
      cases ha
      obtain ⟨fs, hfs, he⟩ := (ih _ c').mp ⟨last, ht⟩
      exact ⟨f :: fs, .cons hf hfs, by simpa using he⟩
    · rintro ⟨_, h, he⟩
      cases h with
      | @cons _ _ f c' _ fs hf hfs =>
        obtain ⟨last, ht⟩ := (ih (pre ++ [f]) c').mpr ⟨fs, hfs, by simpa using he⟩
        refine ⟨last, ?_⟩
        rw [List.foldlM_cons, bind_ok]
        exact ⟨_, (bind_ok ..).mpr ⟨_, hf, rfl⟩, ht⟩

private theorem guard_ok (P : Prop) [Decidable P] (a : Convert.M α) (s : String) (x : α) :
    (if P then a else (do Convert.unsupported s; a)) = .ok x ↔ P ∧ a = .ok x := by
  by_cases h : P
  · simp [h]
  · simp only [h, ↓reduceIte, false_and]
    exact iff_of_false (by intro e; cases e) id

theorem decompile_iff {m : Wasm.Module} {d : Module Loc} :
    Convert.decompile m = .ok d ↔ Fields m d := by
  by_cases hv : Validation.ModuleValid m
  · obtain ⟨v, hi⟩ := Input.ofModule_ok_iff.mpr hv
    obtain ⟨bs, hb, hflat⟩ := Stack.foldModule_of_valid hv
    simp only [Fields, Layout, hv, hb, Option.some.injEq, exists_eq_left', hflat, true_and]
    unfold Convert.decompile
    simp only [hi, hb]
    rw [guard_ok, beq_iff_eq]
    rw [and_assoc]
    refine and_congr Iff.rfl ?_
    cases m.start
    case' some s =>
      simp only [Option.some.injEq, forall_eq']
      split
      · rename_i h
        exact iff_of_false (by intro e; cases e) (fun e => (Nat.not_le.mpr h) e.1.1)
      rename_i h
      simp only [show nfi m ≤ s.toNat from Nat.le_of_not_lt h, true_and]
    case' none => simp only [reduceCtorEq, false_implies, forall_true_iff, true_and]
    all_goals
      simp only [bind_ok, guard_ok, pure_ok, map_ok, Bool.and_eq_true, List.isEmpty_iff,
        and_assoc]
      constructor
      · rintro ⟨ts, ht, ⟨ims, c⟩, hi', gs, hg, fs, hf, ht', hd, he, hj, rfl⟩
        obtain ⟨is, his, eq⟩ := (fold_imports m m.imports [] ims (0, 0)).mp ⟨c, hi'⟩
        exact ⟨ht', hd, he, hj, ts, is, gs, fs, ht, his, hg, hf, by simp [eq]⟩
      · rintro ⟨ht', hd, he, hj, ts, is, gs, fs, ht, his, hg, hf, rfl⟩
        obtain ⟨c, hc⟩ := (fold_imports m m.imports [] is (0, 0)).mpr ⟨is, his, rfl⟩
        exact ⟨ts, ht, (is, c), hc, gs, hg, fs, hf, ht', hd, he, hj, rfl⟩
  · have hi : ¬ ∃ v, Input.ofModule m = .ok v := mt Input.ofModule_ok_iff.mp hv
    cases he : Input.ofModule m with
    | ok v => exact (hi ⟨v, he⟩).elim
    | error e =>
      simp only [Fields, Layout, hv, false_and, Convert.decompile, he]
      exact iff_of_false (by intro h; cases h) id

theorem decompile_invalid {m : Wasm.Module} (h : ¬ Validation.ModuleValid m) :
    Convert.decompile m = .error (.input .invalid) := by
  cases hi : Input.ofModule m with
  | ok v => exact (h (Input.ofModule_ok_iff.mp ⟨v, hi⟩)).elim
  | error e =>
    obtain ⟨rfl, _⟩ := Input.ofModule_error hi
    unfold Convert.decompile
    rw [hi]
    rfl

theorem decompileBytes_eq (b : ByteArray) :
    Convert.decompileBytes b = match Binary.Core.Decode.decodeModule b with
      | .error e => .error (.input (.undecodable e))
      | .ok m => Convert.decompile m := by
  unfold Convert.decompileBytes
  cases hd : Binary.Core.Decode.decodeModule b with
  | error e => rw [Input.ofBytes_undecodable_iff.mpr hd]; rfl
  | ok m =>
    by_cases hv : Validation.ModuleValid m
    · obtain ⟨v, hi, he⟩ := Input.ofBytes_complete hd hv
      simp only [hi, he]
    · rw [Input.ofBytes_invalid_iff.mpr ⟨m, hd, hv⟩]
      exact (decompile_invalid hv).symm

theorem decompileBytes_iff {b : ByteArray} {d : Module Loc} :
    Convert.decompileBytes b = .ok d ↔ ∃ m, Binary.Core.Encodes b.data.toList m ∧
      Binary.Core.WithinLocalsLimit m ∧ Fields m d := by
  simp only [← and_assoc, ← Binary.Core.decode?_eq_some_iff', ← decompile_iff,
    decompileBytes_eq, Binary.Core.decode?]
  cases Binary.Core.Decode.decodeModule b <;> simp

/-! ## Erasing the output witnesses -/

private def Succeeds (a : Convert.M α) : Prop := ∃ x, a = .ok x

private theorem succeeds_bind (a : Convert.M α) (k : α → Convert.M β) :
    Succeeds (a >>= k) ↔ ∃ x, a = .ok x ∧ Succeeds (k x) := by
  cases a <;> simp [Succeeds, bind, Except.bind]

private theorem succeeds_pure (x : α) : Succeeds (pure x) := ⟨x, rfl⟩

private theorem fails (s : String) : ¬ Succeeds (Convert.unsupported (α := α) s) := by
  rintro ⟨x, h⟩
  cases h

private theorem succeeds_map (f : α → Convert.M β) (xs : List α) :
    Succeeds (xs.mapM f) ↔ ∀ x ∈ xs, Succeeds (f x) := by
  induction xs with
  | nil => simp [succeeds_pure]
  | cons x xs ih =>
    simp only [List.mapM_cons, succeeds_bind, succeeds_pure, and_true, List.forall_mem_cons,
      exists_and_right]
    exact and_congr Iff.rfl ih

private theorem val_ok (t : Wasm.ValType) : Succeeds (Convert.valType t) ↔ Numeric t := by
  cases t <;> simp [Convert.valType, Numeric, succeeds_pure, fails]

private theorem sign_ok (ft : Wasm.FuncType) (names : Option (List String)) :
    Succeeds (Convert.funcType ft names) ↔ Signature ft := by
  simp only [Convert.funcType, succeeds_bind, succeeds_pure, and_true, exists_and_right]
  exact and_congr (succeeds_map .. |>.trans (by simp only [val_ok]))
    (succeeds_map .. |>.trans (by simp only [val_ok]))

private theorem group_ok (i : Nat) (r : Wasm.RecType) :
    Succeeds (Convert.typeField i r) ↔ TypeGroup r := by
  unfold Convert.typeField
  split
  · simp only [succeeds_bind, succeeds_pure, and_true]
    exact sign_ok _ _
  · simp only [TypeGroup, fails]

private theorem lookup (m : Wasm.Module) (t : Wasm.TypeIdx) (ft : Wasm.FuncType) :
    Convert.funcTypeOf m t = .ok ft ↔ Convert.funcTypeAt m.typeDefinitions t.toNat = some ft := by
  unfold Convert.funcTypeOf Convert.funcTypeAt
  split
  · simp [pure, Except.pure]
  · exact iff_of_false (by intro h; cases h) (by intro h; cases h)

private theorem import_ok (m : Wasm.Module) (c : Nat × Nat) (im : Wasm.Import) :
    Succeeds (Convert.importField m c im) ↔ Importable m im := by
  rcases im with ⟨env, name, t⟩
  cases t <;> simp only [Convert.importField, Importable, succeeds_bind, succeeds_pure, and_true,
    fails, lookup, Option.isSome_iff_exists]
  · exact val_ok _
  · split <;> simp_all [succeeds_pure, fails]

private theorem imports_ok (m : Wasm.Module) (c : Nat × Nat) (ims : List Wasm.Import) :
    (∃ fs, Imports m c ims fs) ↔ ∀ im ∈ ims, Importable m im := by
  induction ims generalizing c with
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ => ⟨[], .nil⟩⟩
  | cons im ims ih =>
    rw [List.forall_mem_cons, ← import_ok m c im]
    constructor
    · rintro ⟨_, h⟩
      cases h with
      | cons hf hs => exact ⟨⟨_, hf⟩, (ih _).mp ⟨_, hs⟩⟩
    · rintro ⟨⟨⟨f, c'⟩, hf⟩, hs⟩
      obtain ⟨fs, hfs⟩ := (ih c').mpr hs
      exact ⟨_, .cons hf hfs⟩

private theorem init_ok (e : Wasm.Expr) : Succeeds (Convert.constExpr e) ↔ Initializer e := by
  unfold Convert.constExpr
  split <;> simp only [succeeds_pure, fails, Initializer]

private theorem global_ok (m : Wasm.Module) (i : Nat) (g : Wasm.Global) :
    Succeeds (Convert.globalField m i g) ↔ Numeric g.type.value ∧ Initializer g.init := by
  simp only [Convert.globalField, succeeds_bind, succeeds_pure, and_true, exists_and_right]
  exact and_congr (val_ok _) (init_ok _)

private theorem terms_ok (tys : List Wasm.SubType) (ts : List Fold.Term) :
    Succeeds (Convert.terms tys 1 ts) ↔ ∀ t ∈ ts, Succeeds (Convert.term tys 1 t) := by
  induction ts with
  | nil => simp [Convert.terms, succeeds_pure]
  | cons t ts ih =>
    rw [Convert.terms]
    simp only [succeeds_bind, succeeds_pure, and_true, exists_and_right, List.forall_mem_cons]
    exact and_congr Iff.rfl ih

private theorem indexed (xs : List α) (P : α → Prop) :
    (∀ x ∈ xs.zipIdx, P x.1) ↔ ∀ x ∈ xs, P x := by
  simpa only [List.zipIdx_map_fst] using
    (List.forall_mem_map (l := xs.zipIdx) (f := Prod.fst) (P := P)).symm

private theorem func_ok (m : Wasm.Module) (i : Nat) (f : Wasm.Func) (ts : List Fold.Term) :
    Succeeds (Convert.funcField m i f ts) ↔
      FunctionDecl m f ∧ Body m ts := by
  have decls (np : Nat) :
      Succeeds (f.locals.zipIdx.mapM (fun (t, j) => do
        pure (Convert.mk (.let_ [(some (Convert.ident (Convert.localName (np + j))),
          some (← Convert.valType t))] none)))) ↔ ∀ t ∈ f.locals, Numeric t := by
    rw [succeeds_map, ← indexed f.locals Numeric]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    · rcases x with ⟨t, j⟩
      simp only [succeeds_bind, succeeds_pure, and_true]
      exact val_ok _
  have forest : Succeeds (Convert.forest m.typeDefinitions 1 ts) ↔ Body m ts := by
    simp only [Convert.forest, succeeds_bind, succeeds_pure, and_true]
    exact terms_ok _ _
  simp only [Convert.funcField, succeeds_bind, lookup, succeeds_pure, and_true, exists_and_right]
  unfold FunctionDecl
  rw [and_assoc, ← exists_and_right]
  simp only [and_assoc]
  refine exists_congr fun ft => and_congr Iff.rfl ?_
  exact and_congr (sign_ok ..) (and_congr (decls ft.params.length) forest)

private theorem fields_exist (xs : List α) (f : α × Nat → Convert.M β) (P : α → Prop)
    (h : ∀ x, Succeeds (f x) ↔ P x.1) :
    (∃ ys, List.Forall₂ (fun x y => f x = .ok y) xs.zipIdx ys) ↔ ∀ x ∈ xs, P x := by
  simp only [← map_ok]
  exact (succeeds_map ..).trans (by simp only [h, indexed])

private theorem funcs_exist (m : Wasm.Module) (bs : List (List Fold.Term))
    (hl : bs.length = m.funcs.length) :
    (∃ fs, List.Forall₂ (fun x f => Convert.funcField m (nfi m + x.2) x.1.1 x.1.2 = .ok f)
      (m.funcs.zip bs).zipIdx fs) ↔
    (∀ f ∈ m.funcs, FunctionDecl m f) ∧ ∀ ts ∈ bs, Body m ts := by
  rw [fields_exist _ _ (fun x => FunctionDecl m x.1 ∧ Body m x.2)
    (fun x => func_ok m (nfi m + x.2) x.1.1 x.1.2)]
  simp only [forall_and]
  exact and_congr
    (by rw [← List.forall_mem_map (f := Prod.fst) (P := FunctionDecl m), List.map_fst_zip hl.ge])
    (by rw [← List.forall_mem_map (f := Prod.snd) (P := Body m), List.map_snd_zip hl.le])

theorem admissible_iff {m : Wasm.Module} :
    (∃ d, Convert.decompile m = .ok d) ↔ Admissible m := by
  simp only [decompile_iff, Fields, Admissible]
  by_cases h : Layout m
  · obtain ⟨bs, hb, hflat⟩ := Stack.foldModule_of_valid h.1
    have hl : bs.length = m.funcs.length := by simpa using congrArg List.length hflat
    simp only [h, hb, Option.some.injEq, exists_eq_left', hflat, true_and, forall_eq']
    rw [← fields_exist m.types (fun x => Convert.typeField x.2 x.1) TypeGroup
          (fun x => group_ok x.2 x.1),
        ← imports_ok m (0, 0),
        ← fields_exist m.globals (fun x => Convert.globalField m (ngi m + x.2) x.1)
          (fun g => Numeric g.type.value ∧ Initializer g.init) (fun x => global_ok m _ x.1),
        ← funcs_exist m bs hl]
    constructor
    · rintro ⟨_, ts, is, gs, fs, ht, hi, hg, hf, _⟩
      exact ⟨⟨ts, ht⟩, ⟨is, hi⟩, ⟨gs, hg⟩, ⟨fs, hf⟩⟩
    · rintro ⟨⟨ts, ht⟩, ⟨is, hi⟩, ⟨gs, hg⟩, ⟨fs, hf⟩⟩
      exact ⟨_, ts, is, gs, fs, ht, hi, hg, hf, rfl⟩
  · simp [h]

theorem bytes_admissible_iff {b : ByteArray} :
    (∃ d, Convert.decompileBytes b = .ok d) ↔ ∃ m, Binary.Core.Encodes b.data.toList m ∧
      Binary.Core.WithinLocalsLimit m ∧ Admissible m := by
  simp only [decompileBytes_iff, ← admissible_iff, decompile_iff]
  exact ⟨fun ⟨d, m, he, hl, hf⟩ => ⟨m, he, hl, d, hf⟩,
    fun ⟨m, he, hl, d, hf⟩ => ⟨d, m, he, hl, hf⟩⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections
