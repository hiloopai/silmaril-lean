module

public import Silmaril.Logic.Lem.Datatype.Source.Expression.Meaning

public section
namespace Silmaril.Logic.Lem.Datatype.Source.Expression.Proofs
open Core Elaboration Adapter Reconstruction.Expression

variable {gs : List Adapter.Family} {D : TypeModel} {n : Nat} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {ns : Namespace} {fs : Fields} {qs : Fin n → Site ps}
    {r : Row gs ps.length} {base : Option (Operand qs ls Γ r.layout.self)}
    (xs : Assignments r ns fs base) (L : Carriers gs D)

theorem written (k : Fin fs.length) :
    ∃ (j : r.layout.Slot) (rhs : Operand qs ls Γ (r.layout.arg j)),
      fieldKey ns (fs.get k).1 = some (r.key j) ∧ rhs.source = (fs.get k).2 ∧
      rhs.index.val = base.toList.length + k.val ∧
      ∀ δ cs ρ, (r.layout.branch L).project δ (xs.value L δ cs ρ) j =
        rhs.read (A := Site.Value δ) cs ρ := by
  obtain ⟨j, _, pos⟩ := List.mem_filterMap.mp (xs.complete.mem_iff.mpr (List.mem_finRange k))
  cases hx : xs.slots j with
  | keep => rw [hx] at pos; cases pos
  | write i key rhs src order =>
    rw [hx] at pos
    cases Option.some.inj pos
    refine ⟨j, rhs, key, src, order, fun δ cs ρ => ?_⟩
    erw [Assignments.value, Branch.project_build, hx]
    rfl

theorem retained (j : r.layout.Slot)
    (absent : ∀ k : Fin fs.length, fieldKey ns (fs.get k).1 ≠ some (r.key j)) :
    ∃ old, base = some old ∧ old.index.val = 0 ∧
      ∀ δ cs ρ, (r.layout.branch L).project δ (xs.value L δ cs ρ) j =
        (r.layout.branch L).project δ (old.read (A := Site.Value δ) cs ρ) j := by
  cases hx : xs.slots j with
  | write k eq => exact (absent k eq).elim
  | keep old h =>
    refine ⟨old, h, xs.first old h, fun δ cs ρ => ?_⟩
    erw [Assignments.value, Branch.project_build, hx]
    rfl

theorem injection (b : Layout gs n) (δ : TyEnv n) (args : Curried.Args δ b.arg) :
    Curried.uncurry δ b.arg b.self
      (Ty.subst_arrows (b.group.args anchor b.index b.tag) (b.header.self anchor b.index) b.args ▸
        b.constructor L δ) args = (b.branch L).build δ args := by
  let B := b.branch L
  let f : Pattern.Includes B.law.model B.law.model := ⟨.id _, rfl⟩
  let ρ : Core.Env δ (Fin.elim0 : Ctx n 0) := fun i => i.elim0
  have move {a c : Ty n} (h : a = c) (u : Term B.group.fragment (Fin.elim0 : Ctx n 0) a) :
      (h ▸ u : Term _ _ c).eval B.law.model δ ρ = (h ▸ u.eval B.law.model δ ρ : Val δ c) := by cases h; rfl
  have e := B.introduction f δ ρ args
  erw [Branch.intro, move] at e
  exact e

end Silmaril.Logic.Lem.Datatype.Source.Expression.Proofs
