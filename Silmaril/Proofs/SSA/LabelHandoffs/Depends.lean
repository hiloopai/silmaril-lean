module

public import Silmaril.Proofs.SSA.LabelHandoffs.Example
public import Silmaril.SSA.WitnessPackets.Names.Thms

public noncomputable section
namespace SSA.LabelHandoffs.Example.Proofs
open Ref SSA.Std RecordDerivations
open RecordBasis.Example (Loc)

-- Inversion of weakening as in SSA.WitnessCuts.
private theorem lost {P : Assn I [Loc, Loc]} (h : Omits (checked P)) :
    ∃ Q : Assn I [.unit, Loc], Q.ren Ren.wk.lift.lift = P.wk := by
  obtain ⟨z, e⟩ := h
  cases z <;> simp only [RTm.wk, RTm.ren, checked] at e <;> injection e
  subst_vars
  simp only [heq_eq_eq] at *
  rename_i et es
  cases ‹RTm I [] Stop (.lab Next)› <;> simp only [RTm.ren] at et <;> injection et
  rename_i er
  cases ‹RTm I [Loc] Stop .reg› <;> simp only [RTm.ren, look] at er <;> injection er
  subst_vars
  simp only [heq_eq_eq] at *
  exact ⟨‹Assn I [.unit, Loc]›, by assumption⟩

theorem uses_witness : ¬ Omits (checked selected) := by
  intro h
  obtain ⟨Q, he⟩ := lost h
  have same (b : I.ty Loc) : selected.sat (((),b), 0) = Q.sat (((),0), ()) := by
    have eq := congrArg (fun Z : Assn I [.unit, Loc, Loc] => Z.sat ((((),b),0),())) he.symm
    change _ = Q.sat (I.renEnv Ren.wk.lift.lift ((((),b),0),())) at eq
    rwa [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk] at eq
  let w := Heap.single 3 (.num 0 : Val ℕ)
  have hw : w ∈ selected.sat (((), 3), 0) := ⟨.inl ⟨3,rfl⟩, by simp [w]⟩
  rw [same, ← same 4] at hw
  have no : 4 ∉ w.dom := by simp [w]
  exact no hw.2

open RecordSaturation RecordBasis Nom in
/-- As in EntryExchange.Example.no_packet, test a single minimal heap.
Its witness can neither expose the argument nor name a fresh key. -/
theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [] Loc Z) : ¬ q.Covers selected := by
  intro c
  let w := Heap.single 1 (.num 0 : Val ℕ)
  have a : w ∈ (basis (hidden selected)).sat ((), 0) := by
    rw [hidden_eq]
    have hw : w ∈ either.sat ((), 0) := .inl ⟨1, rfl⟩
    refine ⟨hw, ?_⟩
    rintro ⟨p, f, hp, ⟨_, ne⟩, j⟩
    exact ne ((RecordBasis.Example.cells_reduced Nat.zero_ne_one).antichain _ p f w hp hw j)
  have key (y : ℕ) (h : w ∈ selected.sat (((), y), 0)) : y = 1 := by
    simpa [w] using h.2
  rcases WitnessPackets.packet_bound c () 0 with seen | spare
  · obtain ⟨y, h, v⟩ := seen a
    change supp (𝔸 := ℕ) (0 : ℕ) ⊆ supp ((), (y : ℕ)) at v
    rw [key y h, supp_prod, supp_punit, supp_name, supp_name] at v
    simp at v
  · have fresh : 2 ∉ supp (𝔸 := ℕ) ((), (0 : ℕ)) ∪ w.dom := by
      rw [supp_prod, supp_punit, supp_name]
      simp [w]
    obtain ⟨y, g, h⟩ := spare w a 2 fresh
    change 2 ∈ supp (𝔸 := ℕ) (y : ℕ) at g
    rw [key y h, supp_name] at g
    simp at g

end SSA.LabelHandoffs.Example.Proofs
