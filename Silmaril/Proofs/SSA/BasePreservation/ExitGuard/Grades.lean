module

public import Silmaril.Proofs.SSA.BasePreservation.ExitGuard.Adapter

/-! Recover the effect from a broader typing without retyping the other
side of any equation occurring inside that typing. -/

public section

namespace SSA.BasePreservation.ExitGuard.Proofs
open Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {K L : LTyR (model N) Γ l} {X Y : LTyR (model N) Γ k}
  {m n : Mode} {P : Assn (model N) Γ} {ε δ : Fx}
  {r : RTm (model N) Γ l .reg} {t : RTm (model N) Γ l (.lab k)}

private theorem identity {i : sig.CTy} (u : RTm (model N) Γ l i) : u.ssubst .stoup = u := by
  induction u <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

theorem region {S : Specs (model N)} (h : Restricts K L) (d : Der S (HeapTypicality.effects N) (.reg m K r P δ))
    (e : Der S (HeapTypicality.effects N) (.reg n L r P ε)) :
    Der S (HeapTypicality.effects N) (.reg m K r P ε) := by
  obtain ⟨u, du, eu⟩ := adapter (S := S) h
  have p := toMode_reg d (Mode.Below.part _)
  have eq := Der.stoupBetaReg (Der.sletReg .stoup p) ((identity r).symm ▸ p)
  rw [identity] at eq
  exact .eqEffectReg d (.symmReg (.transReg (.congSletReg eu p.reflReg) eq))
    (.sletReg du (toMode_reg e (Mode.Below.part _)))

theorem label (h : Restricts K L) (d : Proven (.lab m K t X)) (e : Proven (.lab n L t Y))
    (same : X.set .none = Y.set .none) : Proven (.lab m K t Y) := by
  obtain ⟨u, du, eu⟩ := adapter (S := specs N) h
  have p := toMode_lab d (Mode.Below.part _)
  have eq := Der.stoupBetaLab (Der.sletLab .stoup p) ((identity t).symm ▸ p)
  rw [identity] at eq
  exact .eqEffectLab d same (.effEqLab (.symmLab (.transLab (.congSletLab eu p.reflLab) eq)) rfl same)
    (.sletLab du (toMode_lab e (Mode.Below.part _)))

open Nom Standard Parameters
variable {Δ : Ctx sig} {A : sig.Ty} {Q : Assn (model N) (A :: Addr :: Γ)} {p : Code N Γ}
  (σ : Subst Γ Δ)

open scoped ProdAlg

theorem returned (hq : NoChoice Q)
    (hv : ∀ (γ : (model N).env Γ) (y : N) (a : (model N).ty A) w, y ∉ supp γ →
      w ∈ Q.sat ((γ, y), a) → y ∈ supp (𝔸 := N) a) :
    Separates (freshExit (Q.substS σ.lift.lift)) ((freshExit Q).substS σ.lift) := by
  rintro ⟨δ, a⟩ x w _ _ _ hx hw _ _
  obtain ⟨y, hy, h⟩ := (freshExit_iff δ a x).mp hx
  change x ∈ Q.sat ((model N).substEnv σ.lift.lift ((δ, y), a)) at h
  rw [Model.substEnv_lift, Model.substEnv_lift] at h
  change w ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, a)) at hw
  rw [Model.substEnv_lift] at hw
  obtain ⟨z, hz, j⟩ := (freshExit_iff _ a w).mp hw
  have ha : z ∈ supp (𝔸 := N) (a, x) := by
    rw [supp_prod]
    exact Finset.mem_union_left _ (hv _ _ _ _ hz j)
  have same := Finset.mem_singleton.mp ((Finset.mem_union.mp (hq.supp_le h ha)).resolve_left hz)
  exact (freshExit_iff δ a w).mpr ⟨z, same ▸ hy, by
    change w ∈ Q.sat ((model N).substEnv σ.lift.lift ((δ, z), a))
    rw [Model.substEnv_lift, Model.substEnv_lift]
    exact j⟩

theorem alternative {v : RTm (model N) Δ (.arr p.A) .reg} {J : LTyR (model N) Δ (.arr p.A)}
    (h : Separates (freshExit (p.Q.substS σ.lift.lift)) ((freshExit p.Q).substS σ.lift))
    (c : Proven (subst (heapSubst N) p.typing σ))
    (d : Proven (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) v (p.P.substS σ) δ))
    (e : Proven (.eqReg J (p.c.subst σ) v (p.P.substS σ))) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  let L := LTyR.arr p.A ((freshExit p.Q).substS σ.lift) .one
  have a : Proven (.reg .tot L (p.c.subst σ) (p.P.substS σ) p.ε) := by
    simp only [Code.typing, subst, ctx, csubst] at c
    exact c
  have b : Proven (.reg .tot L v (p.P.substS σ) δ) := .narrowReg d (.arr (target_subset σ) (Fx.le_refl _))
  have g := Der.eqEffectReg b (ChangeExits.region a b e).symmReg (.forgetReg a)
  exact ProducerTest.alternative σ p.nb (region (L := L) ⟨rfl, target_subset σ, h⟩ d g) e

theorem last_iff (s : Site N) (τ : Subst s.Γ Δ)
    (h : Separates (freshExit (s.Q.substS τ.lift.lift)) ((freshExit s.Q).substS τ.lift))
    (c : Proven (subst (heapSubst N) s.produce τ))
    (a : Proven (subst (heapSubst N) s.left τ)) (b : Proven (subst (heapSubst N) s.right τ)) :
    Step (specs N) (HeapTypicality.effects N) Proven .replace (subst (heapSubst N) s.equation τ) ↔
      Proven (s.target τ .none) := by
  rw [Generation.last_subst_iff s τ a b]
  refine ⟨fun ⟨_, _, d⟩ => .subEffectReg d (Fx.le_none _), fun d => ⟨s.ε₀, s.nb, ?_⟩⟩
  simp only [Site.produce, subst, ctx, csubst] at c
  exact region (L := .arr s.A ((freshExit s.Q).substS τ.lift) .one) ⟨rfl, target_subset τ, h⟩ d c

end SSA.BasePreservation.ExitGuard.Proofs
