module

public import Silmaril.SSA.RootedMeet.Defs
import Silmaril.Proofs.SSA.RootedMeet.Rename
import Silmaril.Proofs.SSA.RootedMeet.Boundary
import Silmaril.SSA.RecordBasis.Thms
import Silmaril.SSA.EntryRetractions.Thms

/-! Eliminate component closure and argument ambiguity from the one-name meet test. -/

public noncomputable section
namespace SSA.RootedMeet.Proofs

open Nom Ref SepAlg SSA.Std RecordBasis RecordObstruction BasePreservation.Visibility
open Relation (ReflTransGen)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {A : sig.Ty} {l : sig.LTy} {P Q : Assn (model N) (A :: Γ)}
    {δ : (model N).env (A :: Γ)} {w : Heap N} {L : LTyR (model N) Γ l}
    {t u : RTm (model N) Γ l (.lab (.arr A))}

private theorem empty_ambient {γ : (model N).env Γ} {x : (model N).ty A}
    (small : (supp (𝔸 := N) (γ, x)).card ≤ 1) (out : ¬ supp (𝔸 := N) x ⊆ supp γ) :
    supp (𝔸 := N) γ = ∅ ∧ ∃ a, supp (𝔸 := N) (γ, x) ⊆ {a} := by
  obtain ⟨a, hx, hγ⟩ := Finset.not_subset.mp out
  rw [supp_prod] at small ⊢
  have same : ∀ b ∈ supp (𝔸 := N) γ ∪ supp x, b = a :=
    fun b hb => Finset.card_le_one.mp small b hb a (Finset.mem_union_right _ hx)
  refine ⟨Finset.subset_empty.mp ?_, a, fun b hb => Finset.mem_singleton.mpr (same b hb)⟩
  intro b hb
  exact (hγ (same b (Finset.mem_union_left _ hb) ▸ hb)).elim

theorem location_support (δ : (model N).env [.base .loc]) : supp (𝔸 := N) δ = {δ.2} := by
  rcases δ with ⟨g, y⟩
  change supp (𝔸 := N) ((g : PUnit), (y : N)) = {(y : N)}
  rw [supp_prod, supp_punit, supp_name, Finset.empty_union]

theorem core_at_iff (bound : (supp (𝔸 := N) δ).card ≤ 1) :
    w ∈ (core P Q).sat δ ↔ Across ((unknown P Q).sat δ) (P.sat δ) w := by
  rcases δ with ⟨γ, y⟩
  by_cases admitted : w ∈ (unknown P Q).sat (γ, y)
  · obtain ⟨hg, a, ha⟩ := empty_ambient bound admitted.2
    have mix : Across ((unknown P Q).sat (γ, y)) (P.sat (γ, y)) w ↔
        w ∈ (mixed P Q).sat (γ, y) := across_iff (stable ha (unknown P Q))
    rw [mix]
    refine ⟨fun h => h.1, fun h => ?_⟩
    have amb := EntryRetractions.ambiguous_of_disjoint (by rw [hg]; exact Finset.disjoint_empty_right _)
      admitted.2 h
    exact ⟨h, w, amb, .refl⟩
  · constructor
    · exact fun h => (admitted h.1.1).elim
    · rintro ⟨_, _, h, _⟩
      exact (admitted h.1).elim

theorem core_eq_twoStep (small : OneName (unknown P Q)) :
    core P Q = twoStep (unknown P Q) P := by
  apply Assn.ext
  intro δ
  ext w
  by_cases ok : ((unknown P Q).sat δ).Nonempty
  · exact core_at_iff (small δ ok)
  · constructor
    · exact fun h => (ok ⟨w, h.1.1⟩).elim
    · rintro ⟨_, _, hw, _⟩
      exact (ok ⟨w, hw.1⟩).elim

theorem meet_iff (d : EqAt L t u P) (e : EqAt L t u Q) (small : OneName (unknown P Q)) :
    EqAt L t u (P.or Q) ↔ EqAt L t u (twoStep (unknown P Q) P) := by
  rw [← core_eq_twoStep small]
  exact meet_core_iff d e

section Location
variable {X Y : Assn (model N) [.base .loc]} {H : LTyR (model N) [] l}
    {f g : RTm (model N) [] l (.lab (.arr (.base .loc)))}

theorem oneName_loc (X : Assn (model N) [.base .loc]) : OneName X := by
  intro δ _
  rw [location_support]
  exact Finset.card_singleton _ |>.le

theorem unknown_loc (X Y : Assn (model N) [.base .loc]) : unknown X Y = basis (X.or Y) := by
  apply Assn.ext
  rintro ⟨γ,x⟩
  ext w
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  change ¬ supp (𝔸 := N) (x : N) ⊆ supp (γ : PUnit)
  rw [supp_name, supp_punit]
  exact fun h => Finset.notMem_empty x (h (Finset.mem_singleton_self x))

theorem meet_loc_iff (d : EqAt H f g X) (e : EqAt H f g Y) :
    EqAt H f g (X.or Y) ↔ EqAt H f g (twoStep (basis (X.or Y)) X) := by
  rw [← unknown_loc X Y]
  exact meet_iff d e (oneName_loc _)
end Location

end SSA.RootedMeet.Proofs
