module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTrees.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal

@[expose] public section

/-! # Proofs: generic list, index and export facts for `LCallDecompile`

These are restatements, for this topic, of small generic facts that other decompile topics prove
in their own proof modules (`ParamFuncExports`, `ParamETrees`, `ParamCTrees`). Restating them
keeps this topic independent of other topics' proofs.

* list lemmas: `mapM_isSome`, `mapM_ok`, `optMapM`, `filter_index_singleton`,
  `flatMap_filter_self`;
* indices: `idx_eq` (an index below `2 ^ 32` is exact);
* exports of every function in order (`expOf`): names, indices, `loweredExports`, export
  attributes and the export check;
* the fixed two-type section (`types2`, `dts2`, `dOf`, `types_eq`), as in `ctreesMod`;
* declared numeric locals: `localsCheck_nums`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallDecompileP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## Lists -/

theorem mapM_isSome {α β : Type} {f : α → Option β} : ∀ {l : List α},
    (∀ a ∈ l, (f a).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
      (mapM_isSome (f := f) fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [List.mapM_cons, hb, hbs]
    rfl

theorem mapM_ok {α β ε : Type} {F : α → Except ε β} {G : α → β} : ∀ {L : List α},
    (∀ x ∈ L, F x = .ok (G x)) → L.mapM F = .ok (L.map G)
  | [], _ => rfl
  | a :: L, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      mapM_ok (F := F) (G := G) fun x hx => h x (List.mem_cons_of_mem a hx)]
    rfl

theorem optMapM {α β : Type} {F : α → Option β} {G : α → β} : ∀ {L : List α},
    (∀ x ∈ L, F x = some (G x)) → L.mapM F = some (L.map G)
  | [], _ => rfl
  | a :: L, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      optMapM (F := F) (G := G) fun x hx => h x (List.mem_cons_of_mem a hx)]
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

/-! ## Indices -/

/-- An index below `2 ^ 32` is exact. -/
theorem idx_eq (k : Nat) (h : k < 2 ^ 32) : (Convert.idx k : Fin (2 ^ 32)) = ⟨k, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

theorem idx_toNat (j : Nat) (h : j < 2 ^ 32) : (⟨Convert.idx j⟩ : Idx .func).toNat = j :=
  Nat.mod_eq_of_lt h

/-! ## Exports of every function, in order -/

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
      (List.range fs.length).map fun i => ExternIdx.func ⟨Convert.idx (0 + i)⟩ := by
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
  simp only [ExternIdx.func.injEq, Convert.idx, Nat.zero_add] at hij
  have := congrArg (fun x : Idx .func => x.toNat) hij
  simp only [Idx.toNat] at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem loweredExports_of {α : Type} (fs : List (String × α)) (m : Module)
    (himp : m.imports = []) (hglob : m.globals = []) (hfl : m.funcs.length = fs.length)
    (hex : m.exports = expOf fs) (hlen : fs.length < 2 ^ 32) :
    Convert.loweredExports m 0 0 = m.exports := by
  unfold Convert.loweredExports
  simp only [himp, hglob, List.foldl_nil, List.length_nil, List.range_zero, List.map_nil,
    List.nil_append, List.append_nil, hfl]
  rw [hex, List.flatMap_append]
  have hz : ((List.range m.memories.length).map fun i =>
      ExternIdx.memory ⟨Convert.idx i⟩).flatMap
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
  simp only [externIdxCheck?, fidx, Convert.idx, Idx.toNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp [hf, hil]

/-! ## The fixed two-type section -/

/-- The two function types `(i32, i32) → i32` and `(i64, i64) → i64`. -/
def types2 : List RecType := [⟨[binSubType .i32]⟩, ⟨[binSubType .i64]⟩]

/-- Their defined types. -/
def dts2 : List DefType := (defaultCheckers.types? {} types2).getD []

/-- The defined type of a width. -/
def dOf (t : IntType) : DefType := dts2.getD (tyNum t) default

theorem types_eq : defaultCheckers.types? {} types2 = some dts2 := by with_unfolding_all rfl

/-! ## Declared numeric locals -/

theorem localsCheck_nums (C : Context) : ∀ ls : List NumType,
    localsCheck? tyOkC C (ls.map ValType.num) = some (ls.map fun nt => ⟨.set, Ty.num nt⟩)
  | [] => rfl
  | t :: ls => by
    have h1 : localCheck? tyOkC C (ValType.num t) = some ⟨.set, Ty.num t⟩ := by
      cases t with
      | int t => cases t <;> rfl
      | float t => cases t <;> rfl
    simp only [List.map_cons, localsCheck?, h1, localsCheck_nums C ls, Option.bind_eq_bind,
      Option.bind_some]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallDecompileP
