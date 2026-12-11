module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick.Proofs
open Core
open scoped Shallow

variable {D : TypeModel} (isa same : Bool) (δ : TyEnv 1)

private theorem slots : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

theorem applied (M : Model (start isa).frag) :
    (origin isa same).denote ((applyDefs isa).extend M) δ =
      (group _ same).step (m := Id) ((applyDefs isa).extend M) := by
  funext f ⟨i,b⟩
  rcases slots i with rfl | rfl <;> cases isa <;> cases same <;> lem_rfl

variable {F : Fragment} (M : Model F)

theorem decreases : (group F false).Decreases M (measure (rank (δ := δ))).rel := by
  rintro ⟨i,b⟩
  rcases slots i with rfl | rfl <;> cases b
  · exact ⟨show 1 < 2 by decide, fun _ => trivial⟩
  · exact trivial
  · exact ⟨show 0 < 1 by decide, fun _ => trivial⟩
  · exact trivial

theorem solves (last : Bool) (ok : last = false ∨ same = true) :
    (group F same).Solves M (picks (δ := δ) last) := by
  funext ⟨i,b⟩
  rcases slots i with rfl | rfl <;> cases b <;> cases same <;> cases last <;>
    first | rfl | contradiction

theorem missing (depth : Nat) : ∀ i, (group F true).eval M δ depth ⟨i,false⟩ = none := by
  induction depth with
  | zero => intro i; rfl
  | succ depth ih =>
    intro i
    rcases slots i with rfl | rfl
    · change ((group F true).eval M δ depth ⟨1,false⟩ >>= some) = none
      rw [ih]; rfl
    · change ((group F true).eval M δ depth ⟨0,false⟩ >>= some) = none
      rw [ih]; rfl

theorem domain (i : Fin 2) (b : Bool) : ((group F true).denote M δ ⟨i,b⟩).Dom ↔ b = true := by
  rw [Part.dom_iff_mem]
  cases b
  · constructor
    · rintro ⟨v, hv⟩
      obtain ⟨k,h⟩ := ((group F true).mem_denote_iff M δ _ _).mp hv
      rw [missing δ M k] at h; cases h
    · intro h; cases h
  · refine ⟨fun _ => rfl, fun _ => ⟨picks false ⟨i,true⟩, ?_⟩⟩
    apply ((group F true).mem_denote_iff M δ _ _).mpr
    rcases slots i with rfl | rfl <;> exact ⟨1,rfl⟩

theorem separates (x y : (δ 0).carrier) (ne : x ≠ y) :
    let Φ := (group F true).step (δ := δ) (m := Id) M
    Φ (picks false) = picks false ∧ Φ (picks true) = picks true ∧
      @picks D δ false ≠ picks true ∧ ¬ ∃ r, WellFounded r ∧ Local Φ r := by
  have l := solves true δ M false (.inl rfl)
  have r := solves true δ M true (.inr rfl)
  have differ : @picks D δ false ≠ picks true :=
    fun h => ne (congrArg (fun f : Table sig δ Id => f ⟨0,false⟩ x y) h)
  refine ⟨l, r, differ, ?_⟩
  rintro ⟨_, wf, loc⟩
  exact differ (loc.unique wf l.symm r.symm)

theorem cyclic_iff {u : Bodies F sig} (eq : step u M δ = (group F true).step (m := Id) M) :
    Nonempty (Descent u M δ) ↔ Subsingleton (δ 0).carrier := by
  constructor
  · rintro ⟨h⟩
    constructor; intro x y
    by_contra ne
    exact (separates δ M x y ne).2.2.2 ⟨_, h.order.wf, eq ▸ h.depends⟩
  · intro one
    refine ⟨⟨measure (fun _ => 0), fun _ _ => inferInstanceAs (Decidable (0 < 0)), ?_⟩⟩
    intro i f g _
    funext x y
    exact one.elim _ _

theorem cyclic_solution_iff {u : Bodies F sig} (eq : step u M δ = (group F true).step (m := Id) M) :
    Nonempty (Solution u M δ) ↔ Subsingleton (δ 0).carrier := by
  refine ⟨fun ⟨v⟩ => ⟨fun x y => Classical.byContradiction fun ne => ?_⟩,
    fun h => ((cyclic_iff δ M eq).mpr h).map Descent.solution⟩
  obtain ⟨a, b, diff, _⟩ := separates δ M x y ne
  have law := v.solves_iff
  rw [eq] at law
  exact diff (((law _).mp a).trans ((law _).mp b).symm)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick.Proofs
