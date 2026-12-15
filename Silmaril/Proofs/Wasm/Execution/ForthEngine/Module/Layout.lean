module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Types
public import Silmaril.Wasm.Execution.Core.Soundness.InstantiationAlloc

/-! Index and address spaces in Core allocation. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs

open Core Validation

theorem functions_only (as : List Nat) :
    ExternAddr.funcs (as.map .func) = as ∧ ExternAddr.mems (as.map .func) = [] ∧
    ExternAddr.tables (as.map .func) = [] := by
  induction as with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a as ih => simp [ExternAddr.funcs, ExternAddr.mems, ExternAddr.tables, ih]

theorem index_at {as : List Nat} {base count i : Nat} (hi : i < count) :
    (as ++ (List.range count).map (base + ·))[as.length + i]? = some (base + i) := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
    List.getElem?_range hi]
  rfl

theorem func_at (ws : Words.Table) (b : Bodies) (x : Extra) (e : Export) :
    (assemble ws b x).funcs[e.ordinal]? = some (e.func ws.length b) := by cases e <;> rfl

theorem count (ws : Words.Table) (b : Bodies) (x : Extra) :
    (assemble ws b x).funcs.length = 10 + x.funcs.length := by
  simp only [assemble, List.length_append, List.length_map]
  rfl

/-- Any successful type lookup sequence installs each corresponding body
at its own fresh address, regardless of definitions before or after it. -/
theorem local_at {H : Type} {ds ts : List DefType} {fs : List Func} (mi : ModuleInst)
    (hs : fs.mapM (fun fn => ds[fn.type.toNat]?) = some ts)
    {i : Nat} {fn : Func} {dt : DefType}
    (hf : fs[i]? = some fn) (ht : ds[fn.type.toNat]? = some dt) :
    ((ts.zip fs).map fun p => (⟨p.1, mi, .wasm p.2⟩ : FuncInst H))[i]? =
      some ⟨dt, mi, .wasm fn⟩ := by
  induction fs generalizing ts i with
  | nil => simp at hf
  | cons f fs ih =>
    cases hd : ds[f.type.toNat]? with
    | none => simp [List.mapM_cons, hd] at hs
    | some d =>
      cases tail : fs.mapM (fun fn => ds[fn.type.toNat]?) with
      | none => simp [List.mapM_cons, hd, tail] at hs
      | some rest =>
        simp [List.mapM_cons, hd, tail] at hs
        subst ts
        cases i with
        | zero =>
          have eq : f = fn := Option.some.inj hf
          subst f
          have deq : d = dt := Option.some.inj (hd.symm.trans ht)
          subst d
          rfl
        | succ i => exact ih tail hf

theorem mapM_total {α β : Type} (xs : List α) (f : α → Option β)
    (hf : ∀ a ∈ xs, ∃ b, f a = some b) : ∃ bs, xs.mapM f = some bs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
    obtain ⟨b, hb⟩ := hf a (by simp)
    obtain ⟨bs, hbs⟩ := ih (fun x hx => hf x (by simp [hx]))
    exact ⟨b :: bs, by simp [hb, hbs]⟩

abbrev exported (base : Nat) (e : Export) : ExportInst := ⟨e.name, .func (base + e.ordinal)⟩

theorem export_map (es : List Export) {mi : ModuleInst} {n base : Nat}
    (idx : ∀ e : Export, mi.funcs[(e.idx n).toNat]? = some (base + e.ordinal)) :
    (es.map (·.decl n)).mapM (allocExport? mi) = some (es.map (exported base)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : allocExport? mi (e.decl n) = some (exported base e) := by
      simp [allocExport?, Export.decl, exported, idx]
    simp only [List.map_cons, List.mapM_cons, h, ih]
    rfl

theorem export_prefix {mi : ModuleInst} {n base : Nat} {xs : List Wasm.Export}
    {xi : List ExportInst}
    (idx : ∀ e : Export, mi.funcs[(e.idx n).toNat]? = some (base + e.ordinal))
    (hx : (Export.all.map (·.decl n) ++ xs).mapM (allocExport? mi) = some xi) :
    ∃ rest, xs.mapM (allocExport? mi) = some rest ∧ xi = Export.all.map (exported base) ++ rest := by
  rw [List.mapM_append, export_map _ idx] at hx
  cases hr : xs.mapM (allocExport? mi) with
  | none => simp [hr] at hx
  | some ys => exact ⟨ys, rfl, by simpa [hr] using hx.symm⟩

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
