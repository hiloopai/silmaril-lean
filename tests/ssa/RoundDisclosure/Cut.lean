module

import Silmaril.SSA.RoundDisclosure.Thms

/-! The outside can win the race before any result, even with no name 4
in its tokens. Test the very same observer at a second, fitting table. -/

open SSA SSA.Pool SSA.Nom SSA.Pool.RoundNames SSA.Pool.RoundNames.Receipt
open SSA.Pool.RoundDisclosure SSA.Pool.RoundDisclosure.Gate
open scoped Pointwise ProdAlg

private abbrev secret : Val Nat := .name 4

private theorem before_any_result :
    ∃ D, Logged (machine Nat) Std.Fml.sem (observer secret) [] [release secret]
      (reserve, initial secret, cursor secret 0) (D, cut secret, cursor secret 0) ∧
      (cut secret).pool.val 0 = some (waiting, share false) ∧ (cut secret).out.dom = ∅ ∧
      ¬ (release secret).took Std.Fml.sem 4 ∧ 4 ∉ (letter secret 0).label.given ∧
      4 ∈ (letter secret 1).label.given ∧
      ∃ D', Logged (machine Nat) Std.Fml.sem (observer secret) [letter secret 0, letter secret 1] []
        (D, cut secret, cursor secret 0) (D', (cut secret).withTbl ((table secret).thDel 1), cursor secret 2) := by
  obtain ⟨D, h⟩ := first secret
  refine ⟨D, h, FMap.val_single_self _ _, rfl, no_receipt secret 4, ?_, ?_, two_moves secret D⟩
  · exact fun hw => (show 4 ∉ parameters by decide) (handle_names hw)
  · change 4 ∈ supp (payload secret)
    simp [payload_names, secret]

private theorem exact_observer :
    Covers (machine Nat) Std.Fml.sem (observer secret) reserve (initial secret) (cursor secret 0) (cursor secret 2) ∧
      ¬ Covers (machine Nat) Std.Fml.sem (observer secret) reserve (initial (.name 5))
        (cursor secret 0) (cursor secret 2) :=
  ⟨(covers_iff (v := secret) (by decide)).mpr rfl,
    fun h => (show Val.name 5 ≠ secret by decide) ((covers_iff (v := .name 5) (by decide)).mp h)⟩

-- At this cut, no possible take chain can disclose 4 in the tokens.
private theorem token_bound {i r} (h : Takes Std.Fml.sem (opened secret) (share false) i r) :
    4 ∉ supp (𝔸 := Nat) r.2 := by
  obtain ⟨_, fit⟩ := cut_fits secret
  intro hw
  have tok := h.tokens (Std.tokNamed Nat) fit.good hw
  have mem : 4 ∈ supp (share false) := by rw [supp_prod]; exact Finset.mem_union_right _ tok
  exact (show 4 ∉ parameters by decide) (share_names false mem)

-- Every permitted second start that clears 4 must edit the endpoint
-- of the chain. Intermediate edits alone cannot force this disclosure.
private theorem unavoidable {keys U} (change : Patch Std.Fml.sem 4 keys (table secret) U)
    (bound : Supports (↑reserve : Set Nat) U) (clear : ¬ Stored 4 U) : Slot.ent 1 ∈ keys := by
  have begin := start (v := secret) (by decide)
  have second : Start (observer secret) reserve U 0 holder none (cursor secret 0) := { begin with tbl := bound }
  have ord := (square.round reserve secret holder (by decide) entry.1 entry.2).2.2.1
  rw [projected] at ord
  obtain ⟨D, path⟩ := first secret
  have off := square.apart (T := table secret) (o := none) lost.2 (by simp)
  have pers := Designated.Ref.Model.mt_persAct (I := Designated.SC.Std.model Nat) Std.localActD16 Heap.w1
  have hi := Designated.Ref.Model.mt_noInvent (I := Designated.SC.Std.model Nat) Std.noInventD16 Heap.w1
  rcases receipt_or_edit (f := id) pers hi ord (Finset.Subset.refl _) (by decide)
      begin (fits secret) (fun _ => rfl) off path change clear second ⟨rfl, rfl⟩ (by simp) with received | editable
  · obtain ⟨t, hit, took⟩ := received
    exact (no_receipt secret 4 (List.mem_singleton.mp hit ▸ took)).elim
  · exact (editable _ _ (chain secret) (by simp [payload_names, secret])).1

example : Slot.ent 1 ∈ ({.ent 1} : Set (Slot Nat)) :=
  unavoidable table_edit (start (v := .name 5) (by decide)).tbl (by simp [stored_iff])
