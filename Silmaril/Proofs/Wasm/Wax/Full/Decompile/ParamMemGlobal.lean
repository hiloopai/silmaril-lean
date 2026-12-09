module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobal

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal

variable (rs : List Row) (g : Option String) (b : BitVec 32) (n : String)

private theorem loop {β : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (step : β → Row → β) (tail : List Target.Text.ModuleField) (z : β)
    (f : Target.Text.ModuleField → β → M (ForInStep β))
    (h : ∀ r s, f (memory r) s = pure (.yield (step s r))) :
    forIn (rs.map memory ++ tail) z f = forIn tail (rs.foldl step z) f := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.cons_append, List.forIn_cons, h, pure_bind, ih, List.foldl_cons]

private theorem skip {β : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (tail : List Target.Text.ModuleField) (z : β) (f : Target.Text.ModuleField → β → M (ForInStep β))
    (h : ∀ r s, f (memory r) s = pure (.yield s)) :
    forIn (rs.map memory ++ tail) z f = forIn tail z f := by
  rw [loop rs (fun s _ => s) _ _ _ h]; simp

private theorem okBind {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

private theorem expand : SugarExpand.expandChecked (lowered rs g b n) = .ok (lowered rs g b n) := by
  have h : SugarExpand.check.checkFields (lowered rs g b n).fields = .ok () := by
    induction rs with
    | nil => with_unfolding_all rfl
    | cons r rs ih => exact ih
  simp only [SugarExpand.expandChecked, SugarExpand.check, h, okBind]
  simp [SugarExpand.expand, lowered, SugarExpand.field, memory, Function.comp_def]
  rfl

private theorem prepared : Resolve.prepared {} (lowered rs g b n) = lowered rs g b n := by
  unfold Resolve.prepared Resolve.declareRefs
  simp [lowered, memory, Resolve.fieldImports]
  rw [skip rs] <;> intros <;> rfl

public theorem spaces : Resolve.spaces (lowered rs g b n).fields =
    .ok { memories := (rs.map Prod.fst).toArray, globals := #[g] } := by
  let step (s : Resolve.Env) (r : Row) := {s with memories := s.memories.push r.1}
  have acc (s : Resolve.Env) : rs.foldl step s =
      {s with memories := s.memories ++ (rs.map Prod.fst).toArray} := by
    induction rs generalizing s with
    | nil => simp
    | cons r rs ih => rw [List.foldl_cons, ih]; simp [step]
  simp only [Resolve.spaces, lowered]
  rw [loop rs step]
  · rw [acc]; simp [Resolve.fieldImports]; rfl
  · intros; rfl

private theorem explicit (e : Resolve.Env) :
    Resolve.explicitTypes e (lowered rs g b n).fields = .ok ([], [], []) := by
  simp only [Resolve.explicitTypes, lowered]
  rw [skip rs] <;> intros <;> rfl

private theorem noStart :
    (lowered rs g b n).fields.findSome? (fun | .start f => some f | _ => none) = none := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact ih

private abbrev Counts := List (Target.ExternKind × Nat)

public theorem count_bump_other (cs : List (Target.ExternKind × Nat))
    {k j : Target.ExternKind} (hne : k ≠ j) :
    Resolve.count (Resolve.bump cs k) j = Resolve.count cs j := by
  have h : (cs.filter (·.1 != k)).find? (·.1 == j) = cs.find? (·.1 == j) := by
    induction cs with
    | nil => rfl
    | cons p cs ih =>
      by_cases hk : p.1 = k <;> simp [List.find?_cons, hk, hne, ih]
  simp [Resolve.count, Resolve.bump, hne, h]

private theorem foldCount (z : List Target.Export × Counts) :
    Resolve.count (rs.foldl (fun s _ => (s.1, Resolve.bump s.2 .memory)) z).2 .global =
      Resolve.count z.2 .global := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih => rw [List.foldl_cons, ih, count_bump_other _ (by decide)]

private theorem foldFirst {α β : Type} (f : β → β) (z : α × β) :
    (rs.foldl (fun s _ => (s.1, f s.2)) z).1 = z.1 := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih => exact ih (z.1, f z.2)

private theorem initializer (env : Resolve.Env) :
    Resolve.constExpr env [.const (.i32 (Literal.intSpelling b))] = pure [.const (.i32 ⟨b⟩)] := by
  have bits : b.toNat.toUInt32 = (⟨b⟩ : UInt32) := by
    apply UInt32.toNat_inj.mp
    simp [Nat.toUInt32]
  have hc : Resolve.const (.i32 (Literal.intSpelling b)) = .ok (.i32 b.toNat.toUInt32) := by
    simp [Resolve.const, Literal.intBits_intSpelling (by decide) b, bind, Except.bind, pure, Except.pure]
  simp only [Resolve.constExpr, Resolve.instrs, Resolve.instr, Resolve.plain, hc, bits]
  rfl

private theorem projection :
    Bridge.mapRes Bridge.toCoreMem (rs.map fun r => Bridge.toTargetMem r.2) = .ok (rs.map Prod.snd) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h : Bridge.toCoreMem (Bridge.toTargetMem r.2) = .ok r.2 := by
      unfold Bridge.toCoreMem Bridge.toTargetMem
      rw [Bridge.toCoreLimits_eq_ok.mpr rfl]; rfl
    rw [List.map_cons, Bridge.mapRes, h, ih]; rfl

public theorem resolve :
    (Resolve.module_ {} (lowered rs g b n)).map (·.payload) = .ok (payload rs b n) := by
  have emptyMap {α : Type} : rs.flatMap (fun _ => ([] : List α)) = [] := by
    induction rs <;> simp_all
  have hn {α : Type} : rs.filterMap (fun _ => (none : Option α)) = [] := by simp
  have hm : rs.filterMap (fun r => some (Bridge.toTargetMem r.2)) =
      rs.map (fun r => Bridge.toTargetMem r.2) := by simp
  unfold Resolve.module_
  simp only [expand, okBind, prepared, spaces, explicit]
  erw [noStart rs g b n]
  simp only [lowered, Resolve.funcDecls, List.flatMap_cons, List.flatMap_append,
    List.flatMap_map, List.flatMap_nil, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
    Function.comp_def, memory, emptyMap, List.filterMap_nil, List.nil_append, hn, hm, List.append_nil,
    List.zipIdx_nil, List.forIn_nil, List.mapM_nil, List.mapM_cons, pure_bind, initializer]
  -- Export and data passes advance their memory counters. The element pass is inert.
  conv =>
    pattern forIn (rs.map memory ++ _) _ _
    tactic =>
      rw [loop rs (fun (s : List Target.Export × Counts) _ => (s.1, Resolve.bump s.2 .memory))]
      intros; rfl
  conv =>
    pattern forIn (rs.map memory ++ _) _ _
    tactic => rw [skip rs]; intros; rfl
  conv =>
    pattern forIn (rs.map memory ++ _) _ _
    tactic =>
      rw [loop rs (fun (s : List Target.Data × Nat) _ => (s.1, s.2 + 1))]
      intros; rfl
  simp only [List.forIn_cons, List.forIn_nil, Resolve.fieldImports, pure_bind, foldCount,
    foldFirst rs (fun cs => Resolve.bump cs .memory), foldFirst rs (fun i : Nat => i + 1)]
  with_unfolding_all rfl

public theorem project : Bridge.toCoreModule (payload rs b n) =
    .ok (core rs b n, Bridge.Layout.plain (core rs b n)) := by
  simp only [Bridge.toCoreModule, payload, projection]
  with_unfolding_all rfl

public theorem readback : Decompile.Param.resolveToCore (lowered rs g b n) = .ok (core rs b n) := by
  have h := resolve rs g b n
  cases ho : Resolve.module_ {} (lowered rs g b n) with
  | error e => rw [ho] at h; contradiction
  | ok o =>
    rw [ho] at h
    have he : o.payload = payload rs b n := Except.ok.inj h
    simp only [Decompile.Param.resolveToCore, ho, okBind, he, project]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobal
