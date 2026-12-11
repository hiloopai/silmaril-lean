module

public import Silmaril.Wasm.Wax.Full.Compile.ImportOrder.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportOrder

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Compile.ImportOrder
open Silmaril.Wasm.Wax.Full.Target

variable {α β σ : Type} {M : Type → Type} [Monad M] [LawfulMonad M]

/-- Reduce the resolver loops only after proving the actual step for each input. -/
private theorem runMap {xs : List α} {a : α → β} (u : σ → α → σ) (z : σ)
    (f : β → σ → M (ForInStep σ))
    (h : ∀ x ∈ xs, ∀ s, f (a x) s = pure (.yield (u s x))) :
    forIn (xs.map a) z f = pure (xs.foldl u z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.forIn_cons, h x (by simp), pure_bind, List.foldl_cons]
    exact ih _ (fun t ht => h t (by simp [ht]))

private theorem runSingles {xs : List Row} {g : String} (u : σ → Row → σ) (z : σ)
    (f : Text.ModuleField → σ → M (ForInStep σ))
    (h : ∀ x s, f (single x) s = pure (.yield (u s x))) :
    forIn (xs.map single ++ [defined g]) z f = forIn [defined g] (xs.foldl u z) f := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, List.forIn_cons, h, pure_bind, List.foldl_cons, ih]

private theorem skipSingles {xs : List Row} {g : String} (z : σ)
    (f : Text.ModuleField → σ → M (ForInStep σ))
    (h : ∀ x s, f (single x) s = pure (.yield s))
    (hd : ∀ s, f (defined g) s = pure (.yield s)) :
    forIn (xs.map single ++ [defined g]) z f = pure z := by
  rw [runSingles (fun s _ => s) _ _ h]
  simp [hd]

private theorem skipMap {xs : List α} {a : α → β} (z : σ)
    (f : β → σ → M (ForInStep σ))
    (h : ∀ x s, f (a x) s = pure (.yield s)) :
    forIn (xs.map a) z f = pure z := by
  rw [runMap (fun s _ => s) _ _ (fun x _ => h x)]
  simp

variable (g : String) (xs : List Row)

private def env : Resolve.Env :=
  { globals := ((xs.map fun r => some r.name) ++ [some g]).toArray }

private theorem pushNames (z : Resolve.Env) :
    xs.foldl (fun s r => {s with globals := s.globals.push (some r.name)}) z =
      {z with globals := z.globals ++ (xs.map fun r => some r.name).toArray} := by
  induction xs generalizing z with
  | nil => simp
  | cons r xs ih => rw [List.foldl_cons, ih]; simp

private theorem spaces (c : Bool) : Resolve.spaces (staged c g xs).fields = .ok (env g xs) := by
  cases c
  · simp only [Resolve.spaces, staged, Bool.false_eq_true, ↓reduceIte]
    rw [runSingles (fun (s : Resolve.Env) r => {s with globals := s.globals.push (some r.name)})]
    · rw [pushNames]; simp [env, defined, Resolve.fieldImports]; rfl
    · intros; rfl
  · simp only [Resolve.spaces, staged, ↓reduceIte, List.forIn_cons, group, defined,
      Resolve.fieldImports, List.map_map, Function.comp_def, List.forIn_nil, pure_bind]
    rw [runMap (fun (s : Resolve.Env) (r : Row) => {s with globals := s.globals.push (some r.name)})]
    · simp only [pushNames, pure_bind]
      rw [skipMap] <;> try { intros; rfl }
      simp [env]; rfl
    · intros; rfl

private theorem expand (c : Bool) :
    SugarExpand.expandChecked (staged c g xs) = .ok (staged c g xs) := by
  have h : SugarExpand.check.checkFields (staged c g xs).fields = .ok () := by
    cases c
    · induction xs with
      | nil => with_unfolding_all rfl
      | cons x xs ih => exact ih
    · change SugarExpand.check.checkFields ((xs.filter Row.visible).map sibling) = .ok ()
      induction xs.filter Row.visible with
      | nil => rfl
      | cons x xs ih => exact ih
  simp only [SugarExpand.expandChecked, SugarExpand.check, h, bind, Except.bind]
  cases c <;> simp [SugarExpand.expand, staged, group, single, sibling, defined,
    Function.comp_def, SugarExpand.field] <;> rfl

private theorem prepare (c : Bool) (opts : Resolve.Options) :
    Resolve.prepared opts (staged c g xs) = staged c g xs := by
  unfold Resolve.prepared
  split
  · unfold Resolve.declareRefs
    cases c
    · simp only [staged, Bool.false_eq_true, ↓reduceIte, List.any_append, List.any_map,
        Function.comp_def]
      rw [skipSingles]
      · simp [single, defined]
      · intros; rfl
      · intro s
        change pure (ForInStep.yield (s.1, s.2.1 ++ [], s.2.2)) = _
        simp
    · simp only [staged, ↓reduceIte, List.forIn_cons, group, defined, Resolve.fieldImports,
        List.map_map, Function.comp_def, List.forIn_nil, pure_bind]
      rw [skipMap] <;> try { intros; rfl }
      simp only [pure_bind]
      rw [skipMap] <;> try { intros; rfl }
      simp [sibling]
  · rfl

private theorem explicit (c : Bool) (e : Resolve.Env) :
    Resolve.explicitTypes e (staged c g xs).fields = .ok ([], [], []) := by
  cases c
  · simp only [Resolve.explicitTypes, staged, Bool.false_eq_true, ↓reduceIte]
    rw [skipSingles] <;> intros <;> rfl
  · simp only [Resolve.explicitTypes, staged, ↓reduceIte, group, defined, List.forIn_cons, pure_bind]
    rw [skipMap] <;> intros <;> rfl

private theorem noStart (c : Bool) :
    (staged c g xs).fields.findSome? (fun | .start f => some f | _ => none) = none := by
  cases c
  · induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  · simp [staged, group, defined, sibling]
    rintro _ _ _ _ rfl; rfl

private abbrev Counts := List (ExternKind × Nat)
private abbrev Acc := List Export × Counts

/-! ## Export counter and symbolic references -/

/-- Ordinary imports emit inline, then advance the counter regardless of visibility. -/
private def step (s : Acc) (r : Row) : Acc :=
  (if r.visible then s.1 ++ [⟨r.name, .global, Resolve.count s.2 .global⟩] else s.1,
    Resolve.bump s.2 .global)

private theorem singlesCount (s : Acc) :
    (xs.foldl step s).1 = s.1 ++ reexports xs (Resolve.count s.2 .global) ∧
    Resolve.count (xs.foldl step s).2 .global = Resolve.count s.2 .global + xs.length := by
  induction xs generalizing s with
  | nil => simp [reexports]
  | cons r xs ih =>
    have bump (cs : Counts) : Resolve.count (Resolve.bump cs .global) .global =
        Resolve.count cs .global + 1 := rfl
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    cases h : r.visible <;> simp [step, h, reexports, bump, Nat.add_assoc, Nat.add_comm 1]

/-- A group advances once per item and emits nothing until its siblings. -/
private theorem groupCount (s : Acc) :
    (xs.foldl (fun t _ => (t.1, Resolve.bump t.2 .global)) s).1 = s.1 ∧
    Resolve.count (xs.foldl (fun t _ => (t.1, Resolve.bump t.2 .global)) s).2 .global =
      Resolve.count s.2 .global + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons r xs ih =>
    simp only [List.foldl_cons, (ih _).1, (ih _).2, List.length_cons]
    change _ ∧ Resolve.count s.2 .global + 1 + xs.length = _
    simp [Nat.add_assoc, Nat.add_comm 1]

private theorem lookup {ns : List (Option String)} (h : ns.Nodup)
    {n : String} {i k : Nat} (hi : (some n, i) ∈ ns.zipIdx k) :
    ((ns.zipIdx k).filter (·.1 == some n)).map Prod.snd = [i] := by
  induction ns generalizing k with
  | nil => simp at hi
  | cons m ns ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    rw [List.zipIdx_cons, List.mem_cons] at hi
    rcases hi with he | hi
    · cases he
      have hz : (ns.zipIdx (i + 1)).filter (·.1 == some n) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        have hne : p.1 ≠ some n := fun e => hn (e ▸ List.fst_mem_of_mem_zipIdx hp)
        simp [hne]
      simp [hz]
    · have hne : m ≠ some n := fun e => hn (e.symm ▸ List.fst_mem_of_mem_zipIdx hi)
      simp [hne, ih ht hi]

private theorem resolveName (h : (xs.map Row.name ++ [g]).Nodup)
    (r : Row) (i : Nat) (hi : (r, i) ∈ xs.zipIdx) :
    (env g xs).globals.resolve "export target" (.id r.name) = .ok i := by
  have hd : (env g xs).globals.toList.Nodup := by
    simpa [List.Nodup, env, Function.comp_def] using h.map (f := some) (fun _ _ ne he => ne (Option.some.inj he))
  have hm : (some r.name, i) ∈ (env g xs).globals.toList.zipIdx := by
    simp only [env, List.toList_toArray, List.zipIdx_append, List.mem_append]
    left
    rw [List.zipIdx_map]
    exact List.mem_map.mpr ⟨(r, i), hi, rfl⟩
  simp only [Resolve.Space.resolve]
  erw [lookup hd hm]
  rfl

public theorem resolveAt (compact : Bool) (before after : List Row) (r : Row)
    (h : ((before ++ r :: after).map Row.name ++ [g]).Nodup) :
    ((Resolve.spaces (staged compact g (before ++ r :: after)).fields).bind fun e =>
      e.globals.resolve "export target" (.id r.name)) = .ok before.length := by
  rw [spaces]
  exact resolveName g _ h r _ (by simp [List.zipIdx_append])

/-- Keep the complete space fixed as the suffix of imports shrinks. -/
private theorem siblings (h : (xs.map Row.name ++ [g]).Nodup) (s : Acc)
    (f : Text.ModuleField → Acc → Resolve.MM (ForInStep Acc))
    (hf : ∀ r i t, (env g xs).globals.resolve "export target" (.id r.name) = .ok i →
      f (sibling r) t = pure (.yield (t.1 ++ [⟨r.name, .global, i⟩], t.2))) :
    forIn ((xs.filter Row.visible).map sibling) s f =
      pure (s.1 ++ reexports xs, s.2) := by
  have aux (ys : List Row) (k : Nat) (t : Acc)
      (sub : ys.zipIdx k ⊆ xs.zipIdx) :
      forIn ((ys.filter Row.visible).map sibling) t f =
        pure (t.1 ++ reexports ys k, t.2) := by
    induction ys generalizing k t with
    | nil => simp [reexports]
    | cons r ys ih =>
      have hn := resolveName g xs h r k (sub (by simp))
      have ht : ys.zipIdx (k + 1) ⊆ xs.zipIdx := fun _ he => sub (by simp [he])
      cases hv : r.visible <;>
        simp [hv, List.forIn_cons, hf r k _ hn, ih _ _ ht, reexports]
  exact aux xs 0 s (by rfl)

private theorem importPass (e : Resolve.Env) :
    ((xs.map fun r => ("env", r.name, Text.ImportDesc.global ⟨false, .i32⟩)).mapM
      (m := Resolve.MM) fun (md, nm, d) => do
        pure ({ «module» := md, name := nm, desc := ← Resolve.importDesc e d } : Target.Import)) =
      pure (xs.map fun r => (⟨"env", r.name, .global ⟨false, .i32⟩⟩ : Target.Import)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hg : Resolve.importDesc e (.global ⟨false, .i32⟩) = pure (.global ⟨false, .i32⟩) := rfl
    simp only [List.map_cons, List.mapM_cons, ih, hg, pure_bind]

private theorem okBind {a b : Type} (x : a) (f : a → Except String b) :
    (Except.ok x >>= f) = f x := rfl

private theorem emptyMap (ys : List α) : ys.flatMap (fun _ => ([] : List β)) = [] := by
  induction ys <;> simp_all

public theorem resolve (c : Bool) (opts : Resolve.Options) (h : (xs.map Row.name ++ [g]).Nodup) :
    (Resolve.module_ opts (staged c g xs)).map (·.payload.exports) = .ok (expected c g xs) := by
  have hs {a b : Type} (ys : List a) (f : a → b) : ys.flatMap (fun x => [f x]) = ys.map f := by
    induction ys <;> simp_all
  have hn {a b : Type} (ys : List a) : ys.filterMap (fun _ => (none : Option b)) = [] := by simp
  unfold Resolve.module_
  simp only [expand, okBind, prepare, spaces, explicit]
  erw [noStart g xs c]
  cases c
  · simp only [staged, Bool.false_eq_true, ↓reduceIte, Resolve.funcDecls, List.flatMap_append,
      List.flatMap_map, List.filterMap_append, List.filterMap_map, Function.comp_def,
      List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, hn, single, defined, hs,
      List.nil_append, List.append_nil, List.zipIdx_nil, List.forIn_nil, List.mapM_nil, pure_bind]
    erw [importPass xs]
    -- Specialize the export loop. The element and data loops are inert.
    erw [runSingles step]
    · erw [skipSingles] <;> try { intros; rfl }
      erw [skipSingles] <;> try { intros; rfl }
      simp only [List.forIn_cons, defined, Resolve.fieldImports, List.forIn_nil, pure_bind,
        (singlesCount xs _).1, (singlesCount xs _).2, show Resolve.count [] .global = 0 from rfl, Nat.zero_add]
      with_unfolding_all rfl
    · intro r s; cases r with | mk n v => cases v <;> rfl
  · simp only [staged, ↓reduceIte, Resolve.funcDecls, List.flatMap_map, List.filterMap_map,
      Function.comp_def, List.filterMap_cons, List.flatMap_cons, hn, group, defined, sibling,
      List.map_map, emptyMap, List.nil_append, List.append_nil, List.zipIdx_nil,
      List.forIn_nil, List.mapM_nil, pure_bind, List.forIn_cons, Resolve.fieldImports]
    erw [importPass xs]
    -- The inner loop consumes every group item before the definition is visited.
    erw [runMap (fun (t : Acc) (_ : Row) => (t.1, Resolve.bump t.2 .global))]
    · simp only [pure_bind, (groupCount xs _).1, (groupCount xs _).2,
        show Resolve.count [] .global = 0 from rfl, Nat.zero_add]
      erw [siblings g xs h]
      · erw [skipMap] <;> try { intros; rfl }
        erw [skipMap] <;> intros <;> rfl
      · intro r i t hi
        simp only [sibling, List.forIn_nil, pure_bind, hi]
        rfl
    · intros; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportOrder
