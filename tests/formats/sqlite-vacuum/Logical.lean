module
import Silmaril.Formats.Sqlite.Vacuum.Logical.Thms

open Silmaril.Formats.Sqlite.Vacuum.Logical

private def item (id : Int) (v : Option Int64) (n : Nat := 1) : Table :=
  ⟨.implicitKey ["CREATE TABLE t(v INT) STRICT"] [⟨"v", .int, false, false⟩],
    n, fun _ _ => some v, fun _ => some id⟩

example : Preserves .dense (item 9 none) (item 1 none) := by
  refine ⟨Equiv.refl _, ⟨rfl, fun _ _ => rfl⟩, ⟨_, _, rfl⟩, ?_, ?_⟩
  · change ∀ j : Fin 1, _
    intro j
    have : j = 0 := Fin.eq_zero j
    subst j
    rfl
  · change ∀ i : Fin 1, _
    intro i
    have : i = 0 := Fin.eq_zero i
    subst i
    exact ⟨rfl, rfl⟩

example : ¬ Preserves .fixed (item 9 none) (item 1 none) := by
  rintro ⟨f, _, h⟩
  have bad := h ⟨0, by decide⟩
  simp [item] at bad

example : ¬ Equivalent (item 1 none) (item 1 (some 0)) := by
  rintro ⟨f, _, h⟩
  have bad := h ⟨0, by decide⟩ ⟨0, by decide⟩
  simp [item] at bad

example : ¬ Equivalent (item 1 none 2) (item 1 none) := by
  rintro ⟨f, _⟩
  change Fin 2 ≃ Fin 1 at f
  have bad := f.injective ((Fin.eq_zero (f 0)).trans (Fin.eq_zero (f 1)).symm)
  exact (by decide : (0 : Fin 2) ≠ 1) bad

#print axioms clusterReplay
#print axioms denseReplay
#print axioms keyInjective

open Silmaril.Formats.Sqlite.Vacuum in
example {b l out dest} {v : TwoRoot.Certificate b l .source}
    (r : TwoRoot.Replay v out dest) :
    v.binding.owner.primary.root.toInt ≠ r.after.binding.owner.primary.root.toInt ∧
    Equivalent (clustered v.rows) (clustered r.after.rows) := by
  constructor
  · rw [v.roots.1, r.after.roots.1]
    decide
  · rw [r.declared]
    exact ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩

open Silmaril.Formats.Sqlite in
example {b l side s binding}
    (hr : Integrity.WholeImage.read b l = .ok s)
    (hb : Schema.ClusteredSecondary.bind s = .ok binding)
    (bad : binding.ordered? ≠ some true ∨ binding.corresponds? ≠ some true) :
    denote (ClusterRead l) clustered (b, side) = none := by
  have no : ¬ ∃ xs, ClusterRead l (b, side) xs := by
    rintro ⟨_, v, _⟩
    have eq := Except.ok.inj (hr.symm.trans v.read)
    subst s
    have same := Except.ok.inj (hb.symm.trans v.bound)
    subst binding
    exact bad.elim (fun h => h v.ordered) (fun h => h v.corresponds)
  simp [denote, observe, no]

private def missing : Table := { item 1 none with cell := fun _ _ => none }

example : decide (Total missing) = false ∧ decide (Total (item 1 none)) = true := by decide

example : ¬ Total missing := by
  intro h
  have bad := h ⟨0, by decide⟩ ⟨0, by decide⟩
  simp [missing] at bad

example : ¬ Equivalent missing (item 1 none) := by
  rintro ⟨f, _, h⟩
  have bad := h ⟨0, by decide⟩ ⟨0, by decide⟩
  simp [missing, item] at bad

private def middle (v : Option Int64) := clustered [⟨4, v, 5⟩]

example : ¬ Equivalent (middle none) (middle (some 2)) := by
  rintro ⟨f, _, h⟩
  have bad := h ⟨0, by decide⟩ ⟨1, by decide⟩
  simp [middle, clustered] at bad

private def extra : Table :=
  { item 1 none with
    schema := .implicitKey ["CREATE TABLE t(v INT) STRICT"]
      ((item 1 none).schema.columns ++ [⟨"w", .int, false, false⟩]) }

example : ¬ Equivalent (item 1 none) extra := by
  rintro ⟨_, h, _⟩
  have bad := congrArg (fun s : Layout => s.columns.length) h
  simp [item, extra, Layout.columns] at bad

#print axioms clusteredTotal
#print axioms checkedCluster
#print axioms checkedDense?
