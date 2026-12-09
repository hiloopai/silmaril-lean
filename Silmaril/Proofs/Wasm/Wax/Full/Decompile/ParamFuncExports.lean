module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal

@[expose] public section

/-! # Proofs: export bookkeeping for modules that export every function in order

`expOf fs` exports function `i` under `fs[i].1`, for any payload type. The facts here depend
only on that export list. They are the export-name list, the export indices, the export-order
check (`loweredExports`), the export attributes and the export check. They are stated for any
module or context with the matching export list or function count, so that a profile with any
function payload can use them. The generic list lemmas they rest on (`mapM_isSome`, `mapM_ok`,
`filter_index_singleton`, `flatMap_filter_self`) live here too, in the `Param` proof namespace,
where `ParamMany` and its users find them. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile.Param

theorem mapM_isSome {α β : Type} {f : α → Option β} : ∀ {l : List α},
    (∀ a ∈ l, (f a).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
      (mapM_isSome (f := f) fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [List.mapM_cons, hb, hbs]
    rfl

theorem filter_index_singleton : ∀ (L : List Export) (e : Export), e ∈ L →
    (L.map (·.index)).Nodup → L.filter (fun e' => e'.index == e.index) = [e]
  | [], _, h, _ => by simp at h
  | a :: L, e, h, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with rfl | h'
    · have : L.filter (fun e' => e'.index == e.index) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hxe
        exact hnd.1 (by simpa [(beq_iff_eq.mp hxe)] using List.mem_map_of_mem (f := (·.index)) hx)
      simp [this]
    · have hne : (a.index == e.index) = false := by
        rw [beq_eq_false_iff_ne]
        intro hae
        exact hnd.1 (hae ▸ List.mem_map_of_mem (f := (·.index)) h')
      simp [hne, filter_index_singleton L e h' hnd.2]

theorem flatMap_filter_self (L : List Export) (hnd : (L.map (·.index)).Nodup) :
    (L.map (·.index)).flatMap (fun x => L.filter fun e => e.index == x) = L := by
  rw [List.flatMap_map]
  conv_rhs => rw [← List.flatMap_singleton' L]
  apply List.flatMap_congr
  intro e he
  exact filter_index_singleton L e he hnd

theorem mapM_ok {α β ε : Type} {F : α → Except ε β} {G : α → β} : ∀ {L : List α},
    (∀ x ∈ L, F x = .ok (G x)) → L.mapM F = .ok (L.map G)
  | [], _ => rfl
  | a :: L, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      mapM_ok (F := F) (G := G) fun x hx => h x (List.mem_cons_of_mem a hx)]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

/-- Function `i` exported under `fs[i].1`, in function order. -/
def expOf {α : Type} (fs : List (String × α)) : List Export :=
  fs.zipIdx.map fun (p, i) => ⟨p.1, .func (fidx i)⟩

theorem names_expOf {α : Type} (fs : List (String × α)) :
    (expOf fs).map Export.name = fs.map Prod.fst := by
  simp only [expOf, List.map_map]
  rw [show (Export.name ∘ fun (x : (String × α) × Nat) => (⟨x.1.1, .func (fidx x.2)⟩ : Export)) =
    Prod.fst ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]

theorem index_expOf {α : Type} (fs : List (String × α)) :
    (expOf fs).map (·.index) =
      (List.range fs.length).map fun i =>
        ExternIdx.func ⟨Silmaril.Wasm.Wax.Full.Decompile.Convert.idx (0 + i)⟩ := by
  simp only [expOf, List.map_map, Nat.zero_add]
  rw [show ((·.index) ∘ fun (x : (String × α) × Nat) => (⟨x.1.1, .func (fidx x.2)⟩ : Export)) =
    (fun i => ExternIdx.func (fidx i)) ∘ Prod.snd from rfl, ← List.map_map, List.zipIdx_map_snd,
    List.range_eq_range']
  rfl

theorem index_nodup_expOf {α : Type} (fs : List (String × α)) (hlen : fs.length < 2 ^ 32) :
    ((expOf fs).map (·.index)).Nodup := by
  rw [index_expOf]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj hij
  simp only [List.mem_range] at hi hj
  simp only [ExternIdx.func.injEq, Silmaril.Wasm.Wax.Full.Decompile.Convert.idx, Nat.zero_add] at hij
  have := congrArg (fun x : Idx .func => x.toNat) hij
  simp only [Idx.toNat] at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem loweredExports_of {α : Type} (fs : List (String × α)) (m : Module)
    (himp : m.imports = []) (hglob : m.globals = []) (hfl : m.funcs.length = fs.length)
    (hex : m.exports = expOf fs) (hlen : fs.length < 2 ^ 32) :
    Silmaril.Wasm.Wax.Full.Decompile.Convert.loweredExports m 0 0 = m.exports := by
  unfold Silmaril.Wasm.Wax.Full.Decompile.Convert.loweredExports
  simp only [himp, hglob, List.foldl_nil, List.length_nil, List.range_zero, List.map_nil,
    List.nil_append, List.append_nil, hfl]
  rw [hex, List.flatMap_append]
  -- Every export targets a function, so the defined-memory block contributes nothing.
  have hz : ((List.range m.memories.length).map fun i =>
      ExternIdx.memory ⟨Silmaril.Wasm.Wax.Full.Decompile.Convert.idx i⟩).flatMap
        (fun x => (expOf fs).filter fun e => e.index == x) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    rw [List.filter_eq_nil_iff]
    intro e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    have hi : e.index ∈ (expOf fs).map (·.index) := List.mem_map_of_mem he
    rw [index_expOf] at hi
    obtain ⟨j, -, hj⟩ := List.mem_map.mp hi
    simp [← hj]
  rw [hz, List.nil_append, ← index_expOf]
  exact flatMap_filter_self _ (index_nodup_expOf fs hlen)

open Silmaril.Wasm.Wax.Full.Decompile in
theorem exportAttrs_of {α : Type} (fs : List (String × α)) (m : Module)
    (hex : m.exports = expOf fs) (hlen : fs.length < 2 ^ 32)
    (p : String × α) (i : Nat) (hpi : (p, i) ∈ fs.zipIdx) :
    Convert.exportAttrs m (.func ⟨Convert.idx i⟩) = [Convert.stringAttr "export" p.1] := by
  unfold Convert.exportAttrs
  have hmem : (⟨p.1, .func (fidx i)⟩ : Export) ∈ m.exports := by
    rw [hex]
    simp only [expOf, List.mem_map]
    exact ⟨(p, i), hpi, rfl⟩
  have h := filter_index_singleton _ _ hmem (hex ▸ index_nodup_expOf fs hlen)
  simp only [fidx] at h
  rw [h]
  rfl

theorem exports_isSome_of {α : Type} (fs : List (String × α)) (C : Context)
    (hf : C.funcs.length = fs.length) (hlen : fs.length < 2 ^ 32) :
    ((expOf fs).mapM (defaultCheckers.export? C)).isSome := by
  apply mapM_isSome
  intro e he
  simp only [expOf, List.mem_map] at he
  obtain ⟨⟨p, i⟩, hi, rfl⟩ := he
  have hil : i < fs.length := by
    have := List.mem_zipIdx hi
    omega
  show (externIdxCheck? C (.func (fidx i))).isSome
  simp only [externIdxCheck?, fidx, Silmaril.Wasm.Wax.Full.Decompile.Convert.idx, Idx.toNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp [hf, hil]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports
