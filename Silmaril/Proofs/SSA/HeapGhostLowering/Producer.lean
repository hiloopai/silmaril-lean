module

public import Silmaril.Proofs.SSA.HeapGhostLowering.Replay

/-! Lower the producer twice, once alone and once inside the caller.
The equations live at different exits and preconditions. Only the
second equation is used to recover the unchanged caller. -/

public section
namespace SSA.HeapGhostLowering.Proofs
open Ref SSA.Std BaseStructure Standard BasePreservation Escape AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {l k : sig.LTy}
  {p : Parameters.Code N Γ} {R : Assn (model N) Δ} {ε : Fx}

theorem bind (x : RTm (model N) Γ l (.lab k)) {a b : RTm (model N) Γ k .reg} (z : Lowers a b) :
    Lowers (.slet x a) (.slet x b) := by
  induction z with
  | refl => exact .refl
  | tail _ e a => exact a.tail (.slet (reflexive x) e)

theorem compare (σ : Subst Γ Δ) (sub : R.Entails (p.P.substS σ)) {v : RTm (model N) Γ (.arr p.A) .reg}
    (z : Lowers p.c v) (h : Silmaril.SSA.SpawnLaws.NoInhale v)
    (d : WithHeap (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) R ε)) :
    WithHeap (.eqReg (.arr p.A .top .one) (p.c.subst σ)
      (RTm.specTm (p.P.substS σ) (p.Q.substS σ.lift.lift)) R) := by
  obtain ⟨t, e⟩ := region (lowersSubst z σ) d
  exact .transReg (.narrowEq e (.arr (fun _ _ _ => trivial) (Fx.le_refl _)))
    (HeapWeakening.compare_noInhale (p := { p with c := v }) σ sub h t)

theorem equation (σ : Subst Γ Δ) (ok : Eligible p)
    (d : WithHeap (subst (heapSubst N) p.typing σ)) :
    WithHeap (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  obtain ⟨v, z, ready⟩ := ok
  obtain ⟨t, e⟩ := region (lowersSubst z σ) d
  have a := HeapWeakening.equation (p := { p with c := v }) σ ready t
  rw [ProducerTest.specialized] at a ⊢
  exact .transReg (.narrowEq e (.arr (fun _ _ _ => trivial) (Fx.le_refl _))) a

theorem fresh (ok : Eligible p) (d : WithHeap (ProtectedNames.trial p)) :
    WithHeap (ProducerTest.fresh p) := by
  obtain ⟨v, z, ready⟩ := ok
  have u : Lowers (p.c.wk (A := Addr)) v.wk := by
    rw [wk_eq_subst, wk_eq_subst]
    exact lowersSubst z _
  obtain ⟨t, e⟩ := region u d
  exact .transReg (.narrowEq e (.arr (fun _ _ _ => trivial) (Fx.le_refl _)))
    (HeapWeakening.fresh (p := { p with c := v }) ready t)

theorem site (s : Site N) (σ : Subst s.Γ Δ)
    (ok : Eligible (ProducerTest.code s) ∨ ¬ Collision s.Q σ)
    (c : WithHeap (subst (heapSubst N) s.produce σ))
    (a : WithHeap (subst (heapSubst N) s.left σ))
    (b : WithHeap (subst (heapSubst N) s.right σ)) : WithHeap (subst (heapSubst N) s.equation σ) := by
  rcases ok with ⟨v, z, ready⟩ | no
  · have h := (region (lowersSubst z σ) c).1
    obtain ⟨t, e⟩ := region (lowersSubst (bind (.lam s.r) z) σ) a
    exact .transReg e (HeapWeakening.site { s with c := v } σ (.inl ready) h t b)
  · exact HeapWeakening.site s σ (.inr no) c a b

theorem failure {j : Site.J N} (d : WithHeap j) (A : sig.Ty) (bad : ¬ WithHeap (wk A j)) :
    ∃ (s : Site N) (Θ : Ctx sig) (σ : Subst s.Γ Θ),
      (∀ {Ξ} (τ : Subst s.Γ Ξ), WithHeap (subst (heapSubst N) s.produce τ) ∧
        WithHeap (subst (heapSubst N) s.left τ) ∧ WithHeap (subst (heapSubst N) s.right τ)) ∧
      WithHeap s.equation ∧ ¬ WithHeap (subst (heapSubst N) s.equation σ) ∧ Collision s.Q σ ∧
      ¬ Eligible (ProducerTest.code s) := by
  obtain ⟨s, Θ, σ, all, before, after, clash, _⟩ := HeapWeakening.failure d A bad
  refine ⟨s, Θ, σ, @all, before, after, clash, ?_⟩
  obtain ⟨c, a, b⟩ := all σ
  exact fun z => after (site s σ (.inl z) c a b)

end SSA.HeapGhostLowering.Proofs
