module

public import Silmaril.Logic.Lem.Classes.Adapter.Keys
public import Silmaril.Logic.Lem.Reconstruction.Shape.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Proofs
open Core
variable {F : Fragment} {n : Nat} {rs : List (Entry F)}

private theorem member {keys} (h : Table rs keys) {s : Entry (origins F)} (mem : s ∈ keys) :
    s.factory ∈ rs ∧ s.profile = index s.factory.profile := by
  induction h with
  | nil => contradiction
  | cons r _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact ⟨.head _, rfl⟩
    · obtain ⟨m, eq⟩ := ih inTail
      exact ⟨.tail _ m, eq⟩

private theorem root {keys} (tbl : Table rs keys) {a b : Goal n}
    {e : Evidence (origins F) a} {p : Evidence F b} (s : Selected keys e)
    (h : Restores e p) {r} (used : p.root = some r) :
    r ∈ rs ∧ ∃ σ : r.Args n, (indexHead r.profile.spec.plain.body).subst σ = a.arg := by
  cases h with
  | need => contradiction
  | use f σ ok =>
    cases Option.some.inj used
    cases s with
    | use _ _ _ _ _ atHead _ =>
      obtain ⟨l, t, eq, _⟩ := atHead
      obtain ⟨mem, same⟩ := member tbl (s := f) (by simp [eq])
      have instanceOf : ∃ τ : Fin f.profile.spec.plain.arity → Ty n,
          f.profile.spec.plain.body.subst τ = a.arg := ⟨σ, congrArg Goal.arg ok⟩
      rw [same] at instanceOf
      exact ⟨mem, instanceOf⟩

theorem root_matches {g : Goal n} {shape} {p : Evidence F g} {r}
    (h : Choice rs shape p) (used : p.root = some r) :
    r ∈ rs ∧ ∃ σ : r.Args n, (indexHead r.profile.spec.plain.body).subst σ = shape := by
  obtain ⟨_, tbl, _, s, restored⟩ := h
  exact root tbl s restored used

open Elaboration (World Namespace)
open Reconstruction.Shape (Scoped)
variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {δ : Elaboration.Shape.Locals Γ}

theorem domains {a xs ds b}
    (h : Adapter.Domains (Scoped w ns ps ls Γ) δ a xs ds b) :
    Adapter.Domains (Elaboration.Shape.Of w ns ps ls Γ) δ a xs ds b := by
  induction h with
  | nil => exact .nil _
  | cons k g _ ih => obtain ⟨_, v, t⟩ := g; exact .cons k (t.grouping v) ih

theorem application {e a} {k : TupleShape.Key a} {t cs}
    (h : Adapter.KeyedApplication w ctx ns ps ls Γ (Scoped (Link.view w (ctx.names w)) ns ps ls Γ) δ e k t cs) :
    Adapter.KeyedApplication w ctx ns ps ls Γ (Adapter.Inputs w ctx ns ps ls Γ) δ e k t cs := by
  cases h with
  | intro u σ b inst ts spine free res found decl tbl seen chosen args =>
    exact .intro u σ b inst ts spine free res found decl tbl (domains seen) chosen args

end Silmaril.Logic.Lem.Classes.Grouping.Proofs
