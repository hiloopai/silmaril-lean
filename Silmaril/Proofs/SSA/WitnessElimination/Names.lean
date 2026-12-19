module

public import Silmaril.SSA.WitnessElimination.Reduction.Defs
import Silmaril.Proofs.SSA.WitnessElimination.Fibers
import Silmaril.SSA.BasePreservation.AddressTest.Thms

/-! Reindex unrestricted equations of Neel Krishnaswami's base calculus on
the diagonal only. See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessElimination.Proofs
open Ref Nom SSA.Std RecordBasis RecordSaturation BaseStructure
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
  {b : SBase} {P : Assn (model N) (A :: .base b :: Γ)}

theorem project_triple (b : SBase) (γ : (model N).env Γ) (a : N) :
    (model N).val (project Γ b) (γ, triple a) = named b a := by
  cases b <;> dsimp only [project, named, triple] <;> simp only [Model.val] <;> rfl

theorem supports (b : SBase) (a : N) :
    supp (𝔸 := N) (triple a) = supp (𝔸 := N) (named b a) := by
  change supp (𝔸 := N) (a, a, a) = _
  rw [supp_prod, supp_prod, Finset.union_self, Finset.union_self]
  cases b <;> first | rfl | exact (supp_name a).trans (Val.supp_name a).symm

theorem diagonal_premise (d : EqAt L.wk t.wk u.wk P) :
    EqAt L.wk t.wk u.wk (diagonal P) := by
  let σ := (Subst.ofRen (Ren.wk (Γ := Γ) (A := Aliases))).cons (project Γ b)
  have env (γ : (model N).env Γ) (a : N) :
      (model N).substEnv σ (γ, triple a) = (γ, named b a) := by
    dsimp only [σ]
    rw [Model.substEnv_cons, Model.substEnv_ofRen, Model.renEnv_wk, project_triple]
  have sub : SubD ((LTyR.arr A P .none).substS σ) (.arr A (diagonal P) .none) := by
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨⟨γ, y⟩, x⟩ w ⟨a, eq, h⟩
    change y = triple a at eq
    subst y
    change w ∈ P.sat ((model N).substEnv σ (γ, triple a), x)
    rwa [env]
  have q := BasePreservation.AddressTest.point_eqLab d sub (by
    rintro ⟨γ, y⟩ x ⟨w, a, eq, _⟩
    change y = triple a at eq
    subst y
    rw [env, supp_prod, supports b, supp_prod])
  simpa only [σ, LTyR.substS_wk_cons, LTyR.substS_ofRen, ← LTyR.wk_eq_ren,
    drop, ← wk_eq_subst] using q

theorem diagonal_invisible (hi : (visible P).Entails .bot) :
    (visible (diagonal P)).Entails .bot := by
  rintro ⟨⟨γ, y⟩, x⟩ w ⟨⟨a, eq, h⟩, hx⟩
  change y = triple a at eq
  subst y
  apply hi ((γ, named b a), x)
  refine ⟨h, ?_⟩
  change supp (𝔸 := N) x ⊆ supp (γ, named b a)
  change supp (𝔸 := N) x ⊆ supp (γ, triple a) at hx
  rw [supp_prod, supports b] at hx
  rwa [supp_prod]

theorem diagonal_covers (h : ∀ γ x w y, w ∈ P.sat ((γ, y), x) → ∃ a, y = named b a) :
    hidden (diagonal P) = hidden P := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext w
  constructor
  · rintro ⟨_, a, _, hp⟩
    exact ⟨named b a, hp⟩
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := h γ x w y hy
    exact ⟨triple a, a, rfl, hy⟩

end SSA.WitnessElimination.Proofs
