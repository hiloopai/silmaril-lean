module

public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Order.Defs
public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Correspondence.Thms
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Forall2

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.ClusteredSecondary.Order

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Schema Silmaril.Formats.Sqlite.Schema.ClusteredSecondary

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits}
  {s : Integrity.WholeImage.Snapshot file limits} (b : Binding s)

private theorem scalar_inj {x y : Value} {v : Integrity.Scalar}
    (h : Integrity.Value.scalar? x = some v) (k : Integrity.Value.scalar? y = some v) : x = y := by
  cases x <;> cases y <;> simp_all [Integrity.Value.scalar?]
  · exact WithBot.coe_ne_bot (k.trans h.symm)
  · exact WithBot.coe_ne_bot (h.trans k.symm)
  · exact Int64.toInt_inj.mp (WithBot.coe_inj.mp (h.trans k.symm))

theorem entry_inj {xs ys : List Value} {k : Integrity.Key}
    (hx : Integrity.entryOf xs = some k) (hy : Integrity.entryOf ys = some k) : xs = ys :=
  List.left_unique_forall₂' (R := fun x v => Integrity.Value.scalar? x = some v) (fun _ _ _ => scalar_inj)
    (List.mapM_eq_some_iff_forall₂.mp hx) (List.mapM_eq_some_iff_forall₂.mp hy)

theorem projected (r : Clustered.Row) :
    Integrity.entryOf (b.project r) = some (b.projectedKey r) := (Option.some_get _).symm

theorem ties (r t : Clustered.Row) :
    b.projectedKey r = b.projectedKey t ↔ b.project r = b.project t := by
  constructor
  · intro h; exact entry_inj (by rw [projected, h]) (projected b t)
  · intro h; exact Option.some.inj ((projected b r).symm.trans (h ▸ projected b t))

private theorem all_projected (rows : List Clustered.Row) :
    (rows.map b.project).mapM Integrity.entryOf = some (rows.map b.projectedKey) := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [projected, ih]

theorem ordered_iff :
    b.ordered? = some true ↔ ∃ keys, b.orderKeys? = some keys ∧ keys.Pairwise (· < ·) := by
  simp only [Binding.ordered?, Option.map_eq_some_iff, Integrity.adjacentOk_iff,
    decide_eq_true_eq, List.isChain_iff_pairwise]

private theorem ordered_projected (rs : List Clustered.Row) (h : b.tuples? = some (rs.map b.project)) :
    b.ordered? = some true ↔ (rs.map b.projectedKey).Pairwise (· < ·) := by
  have hk : b.orderKeys? = some (rs.map b.projectedKey) := by
    unfold Binding.orderKeys?
    rw [h]
    exact all_projected b rs
  simp [ordered_iff, hk]

private theorem nodup (rs : List Clustered.Row) :
    (rs.map b.projectedKey).Nodup ↔ (rs.map b.project).Nodup := by
  simp only [List.nodup_iff_pairwise_ne, List.pairwise_map, ne_eq, ties]

theorem sorted_iff (rows : List Clustered.Row) (owner : b.owner.rows? = some rows) :
    b.corresponds? = some true ∧ b.ordered? = some true ↔
      (rows.map b.project).Nodup ∧ b.tuples? = some (b.sortedProjection rows) := by
  let le := fun r t => decide (b.projectedKey r ≤ b.projectedKey t)
  let sorted := rows.mergeSort le
  have perm : sorted.Perm rows := List.mergeSort_perm rows le
  have weak : (sorted.map b.projectedKey).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    have trans : ∀ r t u, le r t = true → le t u = true → le r u = true := by
      simp only [le, decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have total : ∀ r t, (le r t || le t r) = true := by
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    simpa only [le, decide_eq_true_eq] using List.pairwise_mergeSort trans total rows
  change _ ↔ _ ∧ b.tuples? = some (sorted.map b.project)
  constructor
  · rintro ⟨corr, order⟩
    obtain ⟨rs, actual, hr, ha, hp⟩ := b.corresponds_iff.mp corr
    cases Option.some.inj (hr.symm.trans owner)
    obtain ⟨paired, rfl, pp⟩ := (b.pairing_iff rows actual).mp hp
    have strict := (ordered_projected b paired ha).mp order
    have eqKeys := ((pp.trans perm.symm).map b.projectedKey).eq_of_pairwise' (strict.imp le_of_lt) weak
    have eqTuples : paired.map b.project = sorted.map b.project :=
      List.left_unique_forall₂' (R := fun xs k => Integrity.entryOf xs = some k) (fun _ _ _ => entry_inj)
        (List.mapM_eq_some_iff_forall₂.mp (all_projected b paired))
        (List.mapM_eq_some_iff_forall₂.mp (eqKeys ▸ all_projected b sorted))
    exact ⟨hp.nodup_iff.mp ((nodup b paired).mp strict.nodup), eqTuples ▸ ha⟩
  · rintro ⟨distinct, ha⟩
    have hn := (nodup b sorted).mpr ((perm.map b.project).nodup_iff.mpr distinct)
    refine ⟨b.corresponds_iff.mpr ⟨rows, _, owner, ha, perm.map b.project⟩,
      (ordered_projected b sorted ha).mpr ?_⟩
    exact (weak.and hn).imp (fun h => lt_of_le_of_ne h.1 h.2)

end Silmaril.Proofs.Formats.Sqlite.Schema.ClusteredSecondary.Order
