module

public import Silmaril.Wasm.Component.ForthEngine.Binary.Defs
public import Silmaril.Wasm.Component.Reference.Thms
import Silmaril.Wasm.Component.Binary.Thms

public section
namespace Silmaril.Wasm.ForthEngineComponent.Proofs

open Component Component.Conformance Execution.ForthEngine

private theorem typeIdx {i : Nat} (hi : i < 2 ^ 32) :
    ToRef.idx i = .ok (Words.typeIdx i) := by
  simp only [ToRef.idx, Idx.ofNat?, dite_eq_left hi, Words.typeIdx, Fin.ofNat, Nat.mod_eq_of_lt hi]

private theorem declarations (ds : List (Words.Descriptor × Nat))
    (hs : ∀ d ∈ ds, d.2 < 2 ^ 32) :
    (ds.flatMap fun (d, i) =>
      [Component.Binary.ModuleDecl.type ⟨List.replicate d.sig.inputs .i32, List.replicate d.sig.outputs .i32⟩,
       .export d.exportName (.func i)]).mapM ToRef.moduleDecl =
    .ok (ds.flatMap fun (d, i) =>
      [.type d.sig.recType, .export_ d.exportName (.func (Words.typeIdx i))]) := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    have hi := hs x List.mem_cons_self
    have rest := ih (fun d hd => hs d (List.mem_cons_of_mem _ hd))
    obtain ⟨d, i⟩ := x
    change i < 2 ^ 32 at hi
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mapM_cons, rest,
      ToRef.moduleDecl, ToRef.externType, typeIdx hi, ToRef.recType, List.map_replicate]
    rfl

private theorem provider (ws : Words.Table) (h : ws.length < 2 ^ 32) (name : String) :
    ToRef.coreType (providerType ws name) = .ok (.module_ (providerDecls ws name)) := by
  let ds := ws.filter (·.moduleName == name)
  have hi : ∀ x ∈ ds.zipIdx, x.2 < 2 ^ 32 := fun _ hx =>
    lt_trans (List.snd_lt_of_mem_zipIdx hx) (lt_of_le_of_lt (List.length_filter_le _ _) h)
  simp only [providerType, ToRef.coreType]
  rw [declarations ds.zipIdx hi]
  rfl

theorem toRef_ast (ws : Words.Table) (registered : Bool) (core : ByteArray)
    (h : ws.length < 2 ^ 32) :
    toRef (ast ws registered core) = component ws registered <$> ToRef.coreModule core := by
  simp only [toRef, ast, ToRef.ast, ToRef.sections, ToRef.section_,
    List.mapIdx_eq_zipIdx_map, List.map_map, List.mapM_map, Function.comp_def,
    provider ws h, ToRef.aliasDef, ToRef.defType]
  have eqPure {α : Type} (a : α) : (Except.ok a : Except String α) = pure a := rfl
  simp only [eqPure, map_pure, List.mapM_pure, pure_bind, List.append_nil]
  cases ToRef.coreModule core with
  | error _ => rfl
  | ok m =>
    simp only [eqPure, map_pure, pure_bind, component, install, dictionaries, surface, wires,
      List.mapIdx_eq_zipIdx_map, List.append_assoc]
    rfl

theorem wrap_valid {ws : Words.Table} {registered : Bool} {core bytes : ByteArray}
    (h : wrap ws registered core = .ok bytes) :
    Component.Binary.encode (ast ws registered core) = some bytes ∧
    ∃ c ct, toRef (ast ws registered core) = .ok c ∧ decodeRef bytes = .ok c ∧
      Reference.check? .p2 c = .ok ct ∧ Reference.Valid .p2 c ct := by
  unfold wrap at h
  cases hw : Words.check ws <;> rw [hw] at h
  · contradiction
  dsimp only at h
  split at h
  · contradiction
  cases hc : toRef (ast ws registered core) <;> rw [hc] at h
  · contradiction
  rename_i c
  simp only [bind, Except.bind] at h
  split at h
  next m _ =>
    cases hl : checkLayout ws registered m <;> rw [hl] at h
    · contradiction
    cases hv : Reference.check? .p2 c <;> rw [hv] at h
    · contradiction
    rename_i ct
    cases he : Component.Binary.encode (ast ws registered core) <;> rw [he] at h
    · contradiction
    cases Except.ok.inj h
    exact ⟨rfl, c, ct, rfl, by rw [decodeRef, Component.Binary.parse_encode he]; exact hc,
      hv, Reference.check?_sound hv⟩
  next => contradiction

private theorem length_lt {ws : Words.Table} {registered : Bool} {core bytes : ByteArray}
    (h : wrap ws registered core = .ok bytes) : ws.length < 2 ^ 32 := by
  by_contra bad
  have overflow : Words.check ws = .error .indexOverflow := by
    simp only [Words.check, Nat.zero_add, ite_eq_left (Nat.le_of_not_gt bad)]
  unfold wrap at h
  rw [overflow] at h
  contradiction

theorem wrap_contains {ws : Words.Table} {registered : Bool} {core bytes : ByteArray}
    (h : wrap ws registered core = .ok bytes) :
    ∃ m, Wasm.Binary.Core.decode? core = some m ∧ decodeRef bytes = .ok (component ws registered m) := by
  obtain ⟨_, c, _, hto, hd, _⟩ := wrap_valid h
  rw [toRef_ast _ _ _ (length_lt h), ToRef.coreModule] at hto
  cases hm : Wasm.Binary.Core.decode? core <;> rw [hm] at hto
  · contradiction
  cases Except.ok.inj hto
  exact ⟨_, rfl, hd⟩

end Silmaril.Wasm.ForthEngineComponent.Proofs
