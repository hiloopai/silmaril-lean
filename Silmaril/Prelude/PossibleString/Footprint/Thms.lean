module

public import Silmaril.Prelude.PossibleString.Footprint.Defs
import Silmaril.Proofs.Prelude.PossibleString.Footprint

/-!
# Natural-address footprints: theorems

Membership is the `simp` normal form: `mem_sup`, `mem_inf`, `mem_sdiff`, `mem_compl`,
`mem_iSup` and the constructor lemmas reduce footprint goals to address goals.
`ext` proves equality from membership. The relations `Disjoint`, `Touches`,
`CoveredBy`, `Tiles`, `Finite` and `BoundedBy` are characterized by membership and
related to the lattice; `finite_iff_bounded` says that a set of naturals is finite
exactly when it is bounded. Longer proofs are in
`Silmaril.Proofs.Prelude.PossibleString.Footprint`.
-/

public section

namespace Silmaril.PossibleString.Footprint

open Silmaril.Proofs.Prelude.PossibleString.Footprint

variable {f g h f' g' : Footprint} {x n m : Nat}

/-! ## Membership and extensionality -/

theorem mem_iff_mem_cells : x ∈ f ↔ x ∈ f.cells := Iff.rfl

@[simp] theorem mem_mk {s : Set Nat} : x ∈ (⟨s⟩ : Footprint) ↔ x ∈ s := Iff.rfl

@[simp] theorem mem_ofSet {s : Set Nat} : x ∈ ofSet s ↔ x ∈ s := Iff.rfl

@[simp] theorem mem_single {y : Nat} : x ∈ single y ↔ x = y := Iff.rfl

@[simp] theorem mem_ofFinset {s : Finset Nat} : x ∈ ofFinset s ↔ x ∈ s := Finset.mem_coe

@[simp] theorem cells_ofSet (s : Set Nat) : (ofSet s).cells = s := rfl

@[simp] theorem ofSet_cells (f : Footprint) : ofSet f.cells = f := rfl

@[ext] theorem ext (h : ∀ x, x ∈ f ↔ x ∈ g) : f = g :=
  cells_injective (Set.ext h)

theorem ext_iff' : f = g ↔ ∀ x, x ∈ f ↔ x ∈ g :=
  ⟨fun h _ => h ▸ Iff.rfl, ext⟩

theorem cells_inj : f.cells = g.cells ↔ f = g := cells_injective.eq_iff

/-! ## Order and lattice -/

theorem le_iff_forall_mem : f ≤ g ↔ ∀ x ∈ f, x ∈ g := Iff.rfl

theorem le_iff_cells_subset : f ≤ g ↔ f.cells ⊆ g.cells := Iff.rfl

theorem lt_iff_cells_ssubset : f < g ↔ f.cells ⊂ g.cells := Iff.rfl

@[simp] theorem cells_sup (f g : Footprint) : (f ⊔ g).cells = f.cells ∪ g.cells := rfl
@[simp] theorem cells_inf (f g : Footprint) : (f ⊓ g).cells = f.cells ∩ g.cells := rfl
@[simp] theorem cells_sdiff (f g : Footprint) : (f \ g).cells = f.cells \ g.cells := rfl
@[simp] theorem cells_compl (f : Footprint) : fᶜ.cells = f.cellsᶜ := rfl
@[simp] theorem cells_bot : (⊥ : Footprint).cells = ∅ := rfl
@[simp] theorem cells_top : (⊤ : Footprint).cells = Set.univ := rfl

@[simp] theorem cells_sSup (S : Set Footprint) : (sSup S).cells = ⋃ f ∈ S, f.cells := rfl
@[simp] theorem cells_sInf (S : Set Footprint) : (sInf S).cells = ⋂ f ∈ S, f.cells := rfl

@[simp] theorem cells_iSup {ι : Sort*} (p : ι → Footprint) :
    (⨆ i, p i).cells = ⋃ i, (p i).cells :=
  cells_iSup' p

@[simp] theorem cells_iInf {ι : Sort*} (p : ι → Footprint) :
    (⨅ i, p i).cells = ⋂ i, (p i).cells :=
  cells_iInf' p

@[simp] theorem mem_sup : x ∈ f ⊔ g ↔ x ∈ f ∨ x ∈ g := Iff.rfl
@[simp] theorem mem_inf : x ∈ f ⊓ g ↔ x ∈ f ∧ x ∈ g := Iff.rfl
@[simp] theorem mem_sdiff : x ∈ f \ g ↔ x ∈ f ∧ x ∉ g := Iff.rfl
@[simp] theorem mem_compl : x ∈ fᶜ ↔ x ∉ f := Iff.rfl
@[simp] theorem mem_himp : x ∈ f ⇨ g ↔ (x ∈ f → x ∈ g) := by
  rw [mem_iff_mem_cells, show (f ⇨ g).cells = f.cells ⇨ g.cells from rfl, himp_eq]
  simp [imp_iff_not_or, or_comm, ← mem_iff_mem_cells]
@[simp] theorem not_mem_bot : x ∉ (⊥ : Footprint) := id
@[simp] theorem mem_top : x ∈ (⊤ : Footprint) := trivial

@[simp] theorem mem_sSup {S : Set Footprint} : x ∈ sSup S ↔ ∃ f ∈ S, x ∈ f := by
  simp [mem_iff_mem_cells]

@[simp] theorem mem_sInf {S : Set Footprint} : x ∈ sInf S ↔ ∀ f ∈ S, x ∈ f := by
  simp [mem_iff_mem_cells]

@[simp] theorem mem_iSup {ι : Sort*} {p : ι → Footprint} : x ∈ ⨆ i, p i ↔ ∃ i, x ∈ p i := by
  simp [mem_iff_mem_cells]

@[simp] theorem mem_iInf {ι : Sort*} {p : ι → Footprint} : x ∈ ⨅ i, p i ↔ ∀ i, x ∈ p i := by
  simp [mem_iff_mem_cells]

theorem eq_bot_iff_forall_not_mem : f = ⊥ ↔ ∀ x, x ∉ f := by
  simp [ext_iff']

theorem ne_bot_iff_exists_mem : f ≠ ⊥ ↔ ∃ x, x ∈ f := by
  simp [eq_bot_iff_forall_not_mem]

@[simp] theorem single_le_iff : single x ≤ f ↔ x ∈ f := by
  simp [le_iff_forall_mem]

@[simp] theorem single_ne_bot (x : Nat) : single x ≠ ⊥ :=
  ne_bot_iff_exists_mem.2 ⟨x, rfl⟩

@[simp] theorem orderIsoSet_apply (f : Footprint) : orderIsoSet f = f.cells := rfl

@[simp] theorem orderIsoSet_symm_apply (s : Set Nat) : orderIsoSet.symm s = ofSet s := rfl

/-! ## Disjointness -/

theorem disjoint_iff_cells : Disjoint f g ↔ Disjoint f.cells g.cells :=
  (disjoint_map_orderIso_iff orderIsoSet).symm

theorem disjoint_iff_forall_mem : Disjoint f g ↔ ∀ x ∈ f, x ∉ g :=
  disjoint_iff_cells.trans Set.disjoint_left

@[simp] theorem disjoint_single_left : Disjoint (single x) f ↔ x ∉ f := by
  simp [disjoint_iff_forall_mem]

@[simp] theorem disjoint_single_right : Disjoint f (single x) ↔ x ∉ f := by
  rw [disjoint_comm, disjoint_single_left]

/-! ## Touching -/

theorem touches_iff_not_disjoint : Touches f g ↔ ¬ Disjoint f g := by
  simp [Touches, disjoint_iff_forall_mem]

theorem not_touches_iff_disjoint : ¬ Touches f g ↔ Disjoint f g := by
  rw [touches_iff_not_disjoint, not_not]

theorem touches_iff_inf_ne_bot : Touches f g ↔ f ⊓ g ≠ ⊥ := by
  rw [touches_iff_not_disjoint, disjoint_iff]

theorem Touches.symm (hfg : Touches f g) : Touches g f :=
  let ⟨x, hf, hg⟩ := hfg; ⟨x, hg, hf⟩

theorem touches_comm : Touches f g ↔ Touches g f := ⟨Touches.symm, Touches.symm⟩

theorem Touches.mono (hf : f ≤ f') (hg : g ≤ g') (hfg : Touches f g) : Touches f' g' :=
  let ⟨x, hxf, hxg⟩ := hfg; ⟨x, hf hxf, hg hxg⟩

@[simp] theorem not_touches_bot_left : ¬ Touches ⊥ f := fun ⟨_, h, _⟩ => h
@[simp] theorem not_touches_bot_right : ¬ Touches f ⊥ := fun ⟨_, _, h⟩ => h

@[simp] theorem touches_sup_left : Touches (f ⊔ g) h ↔ Touches f h ∨ Touches g h := by
  simp only [Touches, mem_sup, or_and_right, exists_or]

@[simp] theorem touches_sup_right : Touches f (g ⊔ h) ↔ Touches f g ∨ Touches f h := by
  rw [touches_comm, touches_sup_left, touches_comm, @touches_comm h]

@[simp] theorem touches_single_left : Touches (single x) f ↔ x ∈ f := by
  simp [Touches]

@[simp] theorem touches_single_right : Touches f (single x) ↔ x ∈ f := by
  rw [touches_comm, touches_single_left]

theorem touches_self_iff : Touches f f ↔ f ≠ ⊥ := by
  rw [touches_iff_inf_ne_bot, inf_idem]

/-! ## Coverage and tilings -/

theorem coveredBy_iff_le_iSup {ι : Sort*} {parts : ι → Footprint} :
    f.CoveredBy parts ↔ f ≤ ⨆ i, parts i := by
  simp [CoveredBy, le_iff_forall_mem]

theorem CoveredBy.mono {ι : Sort*} {parts : ι → Footprint} (hle : g ≤ f)
    (hf : f.CoveredBy parts) : g.CoveredBy parts := fun x hx => hf x (hle hx)

theorem coveredBy_of_le {ι : Sort*} {parts : ι → Footprint} (i : ι) (hle : f ≤ parts i) :
    f.CoveredBy parts := fun _ hx => ⟨i, hle hx⟩

@[simp] theorem bot_coveredBy {ι : Sort*} (parts : ι → Footprint) : (⊥ : Footprint).CoveredBy parts :=
  fun _ hx => absurd hx not_mem_bot

theorem Tiles.iSup_eq {ι : Type*} {parts : ι → Footprint} (ht : Tiles parts f) :
    iSup parts = f := ht.2

theorem Tiles.disjoint {ι : Type*} {parts : ι → Footprint} (ht : Tiles parts f) {i j : ι}
    (hij : i ≠ j) : Disjoint (parts i) (parts j) := ht.1 hij

theorem Tiles.le {ι : Type*} {parts : ι → Footprint} (ht : Tiles parts f) (i : ι) :
    parts i ≤ f := ht.2 ▸ le_iSup parts i

theorem Tiles.mem_iff {ι : Type*} {parts : ι → Footprint} (ht : Tiles parts f) :
    x ∈ f ↔ ∃ i, x ∈ parts i := by
  rw [← ht.2, mem_iSup]

theorem Tiles.coveredBy {ι : Type*} {parts : ι → Footprint} (ht : Tiles parts f) :
    f.CoveredBy parts := fun _ hx => ht.mem_iff.1 hx

/-- Each address of a tiled footprint lies in exactly one part. -/
theorem Tiles.eq_of_mem {ι : Type*} {parts : ι → Footprint} (ht : Tiles parts f) {i j : ι}
    (hi : x ∈ parts i) (hj : x ∈ parts j) : i = j :=
  Tiles.eq_of_mem' ht hi hj

/-- Two footprints tile their union exactly when they are disjoint. -/
theorem tiles_cond_iff : Tiles (fun b : Bool => bif b then f else g) (f ⊔ g) ↔ Disjoint f g :=
  tiles_cond_iff'

/-- Any scope splits a footprint into its part inside the scope and its part outside. -/
theorem tiles_inf_sdiff (f s : Footprint) : Tiles (fun b : Bool => bif b then f ⊓ s else f \ s) f :=
  tiles_inf_sdiff' f s

/-! ## Finiteness -/

theorem finite_iff : f.Finite ↔ f.cells.Finite := Iff.rfl

@[simp] theorem finite_bot : (⊥ : Footprint).Finite := Set.finite_empty

@[simp] theorem finite_single (x : Nat) : (single x).Finite := Set.finite_singleton x

@[simp] theorem finite_ofFinset (s : Finset Nat) : (ofFinset s).Finite := s.finite_toSet

theorem not_finite_top : ¬ (⊤ : Footprint).Finite := Set.infinite_univ

theorem Finite.anti (hg : g.Finite) (hle : f ≤ g) : f.Finite := Set.Finite.subset hg hle

theorem Finite.sup (hf : f.Finite) (hg : g.Finite) : (f ⊔ g).Finite := Set.Finite.union hf hg

@[simp] theorem finite_sup_iff : (f ⊔ g).Finite ↔ f.Finite ∧ g.Finite := Set.finite_union

theorem Finite.inf_left (hf : f.Finite) (g : Footprint) : (f ⊓ g).Finite := hf.anti inf_le_left

theorem Finite.inf_right (f : Footprint) (hg : g.Finite) : (f ⊓ g).Finite := hg.anti inf_le_right

theorem Finite.sdiff (hf : f.Finite) (g : Footprint) : (f \ g).Finite := hf.anti sdiff_le

/-! ## Bounds -/

theorem BoundedBy.lt (hb : f.BoundedBy n) (hx : x ∈ f) : x < n := hb x hx

theorem BoundedBy.mono_bound (hb : f.BoundedBy n) (hnm : n ≤ m) : f.BoundedBy m :=
  fun x hx => lt_of_lt_of_le (hb x hx) hnm

theorem BoundedBy.anti (hb : g.BoundedBy n) (hle : f ≤ g) : f.BoundedBy n :=
  fun x hx => hb x (hle hx)

@[simp] theorem boundedBy_bot (n : Nat) : (⊥ : Footprint).BoundedBy n := fun _ hx => absurd hx id

@[simp] theorem boundedBy_single_iff : (single x).BoundedBy n ↔ x < n := by
  simp [BoundedBy]

@[simp] theorem boundedBy_sup_iff : (f ⊔ g).BoundedBy n ↔ f.BoundedBy n ∧ g.BoundedBy n := by
  simp only [BoundedBy, mem_sup, or_imp, forall_and]

/-- No address is below zero, so only the empty footprint is bounded by `0`. -/
@[simp] theorem boundedBy_zero_iff : f.BoundedBy 0 ↔ f = ⊥ := by
  simp [BoundedBy, eq_bot_iff_forall_not_mem]

theorem Bounded.anti (hb : g.Bounded) (hle : f ≤ g) : f.Bounded :=
  let ⟨n, hn⟩ := hb; ⟨n, hn.anti hle⟩

theorem Bounded.sup (hf : f.Bounded) (hg : g.Bounded) : (f ⊔ g).Bounded :=
  bounded_sup' hf hg

/-- A footprint of naturals is finite exactly when some natural bounds it. -/
theorem finite_iff_bounded : f.Finite ↔ f.Bounded := finite_iff_bounded'

/-! ## Finite sets -/

@[simp] theorem cells_ofFinset (s : Finset Nat) : (ofFinset s).cells = ↑s := rfl

theorem ofFinset_injective : Function.Injective ofFinset := fun _ _ h =>
  Finset.coe_injective (congrArg cells h)

@[simp] theorem ofFinset_inj {s t : Finset Nat} : ofFinset s = ofFinset t ↔ s = t :=
  ofFinset_injective.eq_iff

@[simp] theorem ofFinset_le_ofFinset {s t : Finset Nat} : ofFinset s ≤ ofFinset t ↔ s ⊆ t :=
  Finset.coe_subset

@[simp] theorem ofFinset_empty : ofFinset ∅ = ⊥ := cells_injective Finset.coe_empty

@[simp] theorem ofFinset_singleton (x : Nat) : ofFinset {x} = single x :=
  cells_injective (Finset.coe_singleton x)

theorem ofFinset_union (s t : Finset Nat) : ofFinset (s ∪ t) = ofFinset s ⊔ ofFinset t :=
  cells_injective (Finset.coe_union s t)

theorem ofFinset_inter (s t : Finset Nat) : ofFinset (s ∩ t) = ofFinset s ⊓ ofFinset t :=
  cells_injective (Finset.coe_inter s t)

theorem ofFinset_sdiff (s t : Finset Nat) : ofFinset (s \ t) = ofFinset s \ ofFinset t :=
  cells_injective (Finset.coe_sdiff s t)

@[simp] theorem disjoint_ofFinset {s t : Finset Nat} :
    Disjoint (ofFinset s) (ofFinset t) ↔ Disjoint s t :=
  disjoint_iff_cells.trans Finset.disjoint_coe

@[simp] theorem mem_toFinset (hf : f.Finite) : x ∈ f.toFinset hf ↔ x ∈ f :=
  Set.Finite.mem_toFinset hf

@[simp] theorem ofFinset_toFinset (hf : f.Finite) : ofFinset (f.toFinset hf) = f :=
  cells_injective (Set.Finite.coe_toFinset hf)

@[simp] theorem toFinset_ofFinset (s : Finset Nat) :
    (ofFinset s).toFinset (finite_ofFinset s) = s :=
  s.finite_toSet_toFinset

theorem finite_iff_exists_finset : f.Finite ↔ ∃ s : Finset Nat, ofFinset s = f :=
  ⟨fun hf => ⟨f.toFinset hf, ofFinset_toFinset hf⟩, fun ⟨s, hs⟩ => hs ▸ finite_ofFinset s⟩

end Silmaril.PossibleString.Footprint
