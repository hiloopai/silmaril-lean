module

public import Silmaril.SSA.RoundDisclosure.Gate.Defs
import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
import Silmaril.SSA.RoundNames.Receipt.Thms

namespace SSA.Pool.RoundDisclosure.Gate.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt
open scoped Pointwise ProdAlg

local instance : SepAlg (Resource Nat) := NomSepAlg.toSepAlg Nat

local instance : SepAlg (Tok Nat (Std.Fml Nat)) := NomSepAlg.toSepAlg Nat
local instance : SepAlg (FMap Nat (LCell (Std.Fml Nat)) × FMap Nat (Excl (Std.Fml Nat))) :=
  NomSepAlg.toSepAlg Nat

public theorem combine : @Join (Resource Nat) (NomSepAlg.toSepAlg Nat) handle (share true) holder :=
  ⟨join_emp _, join_emp _, join_comm (join_emp _)⟩

public theorem collect (v : Val Nat) : @Join (Resource Nat) (NomSepAlg.toSepAlg Nat) (share true) (payload v) (collected v) :=
  ⟨join_comm (join_emp _), join_emp _⟩

private def total : Resource Nat :=
  (handle.1, handle.2.1, (cell (Heap Nat) 3 (LCell.full true guard)).2.2)

private def whole (v : Val Nat) : Resource Nat := ((payload v).1, total.2)

private theorem owners : Join holder (share false) total :=
  ⟨join_emp _, join_emp _, (join_cell (W := Heap Nat) (ℓ := 3) (cjoin_half guard)).2.2⟩

private theorem product (v : Val Nat) :
    BigJoin ((initial v).part (share false)) (initial v).slots (whole v) := by
  have slots : (initial v).slots = {.rest, .lock 3, .ent 1, .thr 0, .env} := by
    simp [initial, table, Cfg.slots, Cfg.one, tokOne, Tbl.nil, Tbl.lkIns, Tbl.thIns]
    decide
  have j : Join (payload v) total (whole v) := ⟨join_emp _, join_comm (join_emp _)⟩
  rw [slots]
  refine .insert (by decide) ?_ (join_comm (join_emp _))
  refine .insert (by decide) ?_ (join_comm (join_emp _))
  refine .insert (by decide) ?_ j
  refine .insert (by decide) ?_ owners
  exact .insert (by decide) .empty (join_emp _)

private theorem agree (v : Val Nat) : (table v).Agree (whole v) := by
  constructor
  · intro a
    by_cases e : a = 1 <;> simp [whole, total, handle, hdl, table, Tbl.nil, Tbl.thIns, Tbl.lkIns, e]
  · intro a
    by_cases e : a = 3 <;> simp [whole, total, cell, table, Tbl.nil, Tbl.thIns, Tbl.lkIns, e, LockE.isHeld]
  · intro a Q h
    by_cases e : a = 1 <;> simp [table, Tbl.nil, Tbl.thIns, Tbl.lkIns, e] at h
  · exact fun _ _ _ _ => rfl

private theorem good (v : Val Nat) : (table v).Good Std.Fml.sem := by
  constructor
  · intro a R r h
    by_cases e : a = 3 <;> simp [table, Tbl.nil, Tbl.thIns, Tbl.lkIns, e] at h
  · intro a Q p h
    by_cases e : a = 1 <;> simp [table, Tbl.nil, Tbl.thIns, Tbl.lkIns, e] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v, rfl⟩
  · exact fun _ e _ => Std.precise e.1

public theorem fits (v : Val Nat) : Fits Std.Fml.sem (initial v) (share false) :=
  ⟨whole v, product v, agree v, good v, Finset.disjoint_empty_right _⟩

-- No first take is possible. The lock is held and the outside lacks a handle.
private theorem blocked (v : Val Nat) (k : Port) {a r U g}
    (h : TAct Std.Fml.sem (table v) (share false) (k.take a r) U g) : False := by
  cases k with
  | thread =>
    obtain ⟨_, _, j, _⟩ := h.join_inv
    have := hdl_sub (Sub.of_join_right j)
    simp [share, cell] at this
  | lock =>
    obtain ⟨_, _, _, _, _, free, _⟩ := h.acquire_inv
    by_cases e : a = 3 <;> simp [table, Tbl.nil, Tbl.thIns, Tbl.lkIns, e] at free

public theorem hidden (v : Val Nat) (w : Nat) : ¬ Access Std.Fml.sem w (table v) (share false) := by
  intro h
  cases h with
  | hit k act _ | more k act _ => exact blocked v k act

end SSA.Pool.RoundDisclosure.Gate.Proofs
