module

public import Silmaril.Logic.Lem.Development.Recursive.Thms

/-! # Restricting a recursive installation to the total least semantics -/

@[expose] public section
namespace Silmaril.Logic.Lem.Development
open Core Recursion

variable {n k : Nat} {F : Fragment} {S : Recursion.Signature n k} (g : Group F S)

/-- A relation for a fresh table on possibly changed carriers and primitives.
Totality concerns the old interpretation, independently of the table. -/
def totalSolutions : PrimitiveRelation F S.fragment :=
  fun M v => (∀ δ, g.Total M.terms δ) ∧ solutions g M v

theorem totalSolutions_unique (M : Interpretation F) (tot : ∀ δ, g.Total M.terms δ) :
    ∃! v, totalSolutions g M v := by
  obtain ⟨v, ok, one⟩ := solutions_unique g M tot
  exact ⟨v, ⟨tot, ok⟩, fun u hu => one u hu.2⟩

theorem totalSolutions_exist (M : Interpretation F) :
    (∃ v, totalSolutions g M v) ↔ ∀ δ, g.Total M.terms δ :=
  ⟨fun ⟨_, tot, _⟩ => tot, fun tot => (totalSolutions_unique g M tot).exists⟩

theorem totalSolutions_image (C : Contract F) :
    Interpretation.reduct Hom.left '' (C.extend Hom.left (primitives (totalSolutions g))).admitted =
      {M | M ∈ C.admitted ∧ ∀ δ, g.Total M.terms δ} := by
  rw [primitives_image]
  exact Set.ext fun M => and_congr_right fun _ => totalSolutions_exist g M

/-- The relation identifies the unique extension by the actual least
partial graph. It does not choose a default value for divergence. -/
theorem totalSolutions_iff (M : Interpretation F) (v : @Model M.types S.fragment) :
    totalSolutions g M v ↔ ∃ tot : ∀ δ, g.Total M.terms δ, (join M v).terms = g.extend M.terms tot :=
  ⟨fun h => ⟨h.1, g.extend_unique _ _ h.1 rfl h.2⟩,
    fun ⟨tot, eq⟩ => ⟨tot, show g.Valid (join M v).terms from eq.symm ▸ g.extend_valid M.terms tot⟩⟩

theorem admitted_totalSolutions (N : Interpretation (F.sum S.fragment))
    (h : N ∈ (primitives (totalSolutions g)).admitted) :
    ∃ tot : ∀ δ, g.Total (N.reduct Hom.left).terms δ, N.terms = g.extend (N.reduct Hom.left).terms tot := by
  have valid : g.Valid (join (N.reduct Hom.left) (N.reduct Hom.right).terms).terms := h.1.2
  rw [join_reduct] at valid
  exact ⟨h.1.1, g.extend_unique _ _ h.1.1 rfl valid⟩

end Silmaril.Logic.Lem.Development
