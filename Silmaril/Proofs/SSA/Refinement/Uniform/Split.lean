module

public import Silmaril.SSA.Refinement.Uniform.Loop.Defs
public import Silmaril.Proofs.SSA.Refinement.Uniform.Local

/-!
# Ownership of the clock and the fresh ticket

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

/-- The writer's clock, present or absent, and ledger without a reader. -/
def slot (n : ℕ) (l : Ledger := emp) : World :=
  ⟨(l, ⟨n⟩, ⟨0⟩), by dsimp; omega, fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

abbrev bundle (k : ℤ) (v : Credit) (n : ℕ) : World := slot n (FMap.single k ⟨v⟩)
abbrev issued (k : ℤ) (v : Credit) := bundle k v (v.1 + 2)
abbrev count (p : Share) := p.1.val.2.1.n
abbrev parentPart (p : Share) : Share := (slot (count p), p.2)

theorem splitBundle (k v n) : Join (ticket k v) (slot n) (bundle k v n) :=
  ⟨join_emp _, ⟨.inl rfl, Nat.zero_add n⟩, ⟨.inl rfl, rfl⟩⟩

theorem splitPart {p : Share} {k v n} (h : p.1 = bundle k v n) :
    Join (ticket k v, emp) (parentPart p) p := by
  refine ⟨?_, join_comm (join_emp _)⟩
  change Join _ (slot p.1.val.2.1.n) _
  rw [h]
  exact splitBundle _ _ _

theorem issuePart {i} {p g z : World} {k v w}
    (he : p = writer i) (hj : Join p g z) (wr : Writes z k i v w) :
    Join (issued k (i, v)) g w := by
  subst p
  obtain ⟨s, hs, fit⟩ := writes_split rfl hj wr
  have h : Join (ticket k (i, v)) (advance (writer i)) (issued k (i, v)) :=
    splitBundle _ _ _
  exact (join_func hs.2 h) ▸ fit

theorem ticketIn {k : ℤ} {v : Credit} {w z : World} (hj : Join (ticket k v) w z) :
    z.val.1.val k = some ⟨v⟩ := extendsMap hj.1 (FMap.val_single_self _ _)

theorem keepWriter {p pp : Share} {b : ℤ} (hj : Join (parentPart p) (hdl World b done) pp) :
    pp.1 = slot (count p) := join_func hj.1 (join_emp _)

end Proofs

end SSA.Refinement.Uniform
