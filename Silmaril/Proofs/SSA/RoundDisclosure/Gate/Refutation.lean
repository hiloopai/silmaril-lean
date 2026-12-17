module

public import Silmaril.SSA.RoundDisclosure.Gate.Defs
import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundDisclosure.Square
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Parts
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Names
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Round
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Run

namespace SSA.Pool.RoundDisclosure.Gate.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt
open scoped Pointwise ProdAlg

local instance : SepAlg (Resource Nat) := NomSepAlg.toSepAlg Nat

private abbrev x : Val Nat := .name 4

public theorem entry :
    Supports (↑reserve : Set Nat) (Tree.ret (.name 4) : Code Nat (Val Nat)) ∧
      ((.name 4 : Val Nat), holder) ∈ Machine.namesPost (inv _) reserve := by
  refine ⟨Tree.supports_ret_iff.mpr (supports_iff_supp.mpr ?_), rfl, holder_names.trans (by decide)⟩
  rw [Val.supp_eq]
  decide

public theorem lost : 4 ∈ supp (Val.name 4 : Val Nat) ∧ 4 ∉ insert 0 (parameters ∪ supp (erase (.name 4)) ∪ supp holder) := by
  have off : 4 ∉ supp holder := fun h => (show 4 ∉ parameters by decide) (holder_names h)
  simp [Val.supp_eq, parameters, Std.supp_punit, off]

public theorem table_edit :
    Patch Std.Fml.sem 4 {.ent 1} (table (.name 4)) (table (.name 5)) := by
  refine ⟨fun _ => .inl rfl, fun i => ?_⟩
  by_cases e : i = 1
  · subst i
    right
    exact ⟨result, _, _, FMap.val_insert_self _ _ _, FMap.val_insert_self _ _ _, rfl,
      by simp [payload_names], ⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
  · left; simp [table, Tbl.thIns, Tbl.lkIns, e]

public theorem stored_iff (v : Val Nat) : Stored 4 (table v) ↔ 4 ∈ v.names := by
  constructor
  · rintro (⟨a, _, _, h, hw⟩ | ⟨a, _, _, h, _⟩)
    · by_cases e : a = 1 <;> simp [table, Tbl.nil, Tbl.thIns, Tbl.lkIns, e] at h
      obtain ⟨_, rfl⟩ := h
      simpa [payload_names] using hw
    · by_cases e : a = 3 <;> simp [table, Tbl.nil, Tbl.thIns, Tbl.lkIns, e] at h
  · exact fun h => .inl ⟨1, result, payload v, FMap.val_insert_self _ _ _, by simp [payload_names, h]⟩

public theorem covers_iff {v : Val Nat} (hv : v.names ⊆ reserve) :
    Covers (machine Nat) Std.Fml.sem (observer (.name 4)) reserve (initial v)
      (cursor (.name 4) 0) (cursor (.name 4) 2) ↔ v = .name 4 := by
  constructor
  · rintro ⟨D, σ, run⟩
    have literal := (PoolScripts.reach_literal_iff (s := (reserve, initial v)) (t := (D, σ))
      (visible x)).mp run
    have begin : Start (observer x) reserve (table v) 0 holder none (cursor x 0) :=
      { start (v := x) (by decide) with tbl := (start hv).tbl }
    have test := RoundDisclosure.Proofs.observations (es := [letter x 0, letter x 1])
      (cut := (D, σ, cursor x 2)) square (show parameters ⊆ reserve by decide)
      entry.1 entry.2 lost.1 lost.2 (by simp) begin
    rw [projected] at test
    have has : 4 ∈ (letter x 1).label.given := by
      change 4 ∈ supp (payload x)
      simp [payload_names, x]
    rcases (test (fits v) literal).1 [letter x 0] (letter x 1) [] rfl has with old | ⟨e, eq, sent⟩
    · have mem := (stored_iff v).mp old
      cases v <;> simp_all
    · rw [List.mem_singleton.mp eq] at sent
      exact (Finset.notMem_empty 4 sent).elim
  · rintro rfl
    obtain ⟨D, a⟩ := first x
    obtain ⟨D', b⟩ := two_moves x D
    exact ⟨D', _, PoolTraces.History.reach_iff.mpr ⟨_, (a.trans b).along⟩⟩

public theorem refutes : ¬ BeforeResult Nat := by
  intro claim
  have off : 4 ∉ supp (share false) := fun h => (show 4 ∉ parameters by decide) (share_names false h)
  have H := claim (x := x) (p := holder) (t := 0) (w := 4) square
    (show parameters ⊆ reserve by decide) entry.1 entry.2 lost.1 lost.2
    (observer x) (cursor x 0) (table x) (start (v := x) (by decide))
  rw [projected] at H
  obtain ⟨D, priv⟩ := first x
  obtain ⟨D', outside⟩ := two_moves x D
  have none := H (fits x) off (hidden x 4) priv
    (by rintro _ h; rw [List.mem_singleton.mp h]; exact ⟨no_receipt x 4, rfl⟩)
    outside (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact ⟨.lock, 3, handle, rfl⟩
      · exact ⟨.thread, 1, payload x, rfl⟩)
  have hit : 4 ∈ (letter x 1).label.given := by
    change 4 ∈ supp (payload x)
    simp [payload_names, x]
  exact none _ (by simp) hit

end SSA.Pool.RoundDisclosure.Gate.Proofs
