module

public import Silmaril.SSA.ContextsComparison.Opaque.Defs

/-! # Checking the model hypotheses for the pinned scheduler and calculus -/

public section

noncomputable section

namespace SSA.ContextsComparison.Opaque.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

theorem joined : Join red blue both :=
  ⟨Obs.join_none_right _, Obs.join_none_left _⟩

theorem names (w : World) : supp (𝔸 := ℤ) w = ∅ :=
  Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

theorem w1 : NomSepAlg.W1 ℤ World := prodAlg_W1 Obs.w1 Obs.w1

theorem w2 : NomSepAlg.W2 ℤ World := fun _ _ _ _ _ h _ _ _ _ => h

theorem precise (φ : threads.Fml) : Precise threads.sem φ :=
  fun _ _ _ h h' _ _ => h.trans h'.symm

private theorem unused {a : (actSigOf Std.sig I.base).Act} (ha : a ≠ I.sched.ch) (w : World) :
    I.mach.step a w = none := by
  classical
  exact dite_eq_right ha

theorem local_actions (a : (actSigOf Std.sig I.base).Act) : I.mach.LocalAct a := by
  by_cases e : a = I.sched.ch
  · exact e.symm ▸ I.sched.localAct
  · constructor
    · intro h g w hs
      exact (hs (unused e h)).elim
    · intro h g w O B b w₁ hs
      exact (hs (unused e h)).elim
    · intro h g w O B b w₁ h₁ g₂ w₂ hs
      exact (hs (unused e h)).elim

private theorem fixed (π : FinPerm ℤ) (w : World) (b : (actSigOf Std.sig I.base).R I.sched.ch) :
    π • Res.mk (∅ : Finset ℤ) (b, w) = Res.mk (∅ : Finset ℤ) (b, w) := by
  rw [Res.smul_mk, Finset.map_empty]
  change Res.mk (∅ : Finset ℤ) (π • b, w) = _
  rw [I.sched.fix_res]

theorem equivariant : I.mach.Equivariant := by
  intro π a w
  by_cases e : a = I.sched.ch
  · subst a
    change I.mach.step I.sched.ch w = _
    rw [I.sched.step_eq, Option.map_some]
    congr 1
    ext o
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, .inl rfl, fixed _ _ _⟩
      · exact ⟨_, .inr rfl, fixed _ _ _⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact .inl (fixed _ _ _)
      · exact .inr (fixed _ _ _)
  · have ne : π • a ≠ I.sched.ch := fun h =>
      e (smul_left_cancel π (h.trans (I.sched.fix_ch π).symm))
    rw [unused ne, unused e]
    rfl

theorem noInvent : I.mach.NoInvent := by
  intro a w O e o m
  by_cases h : a = I.sched.ch
  · subst a
    rw [I.sched.step_eq] at e
    cases Option.some.inj e
    rcases m with rfl | rfl <;> exact supp_subset (fun π _ => fixed π _ _)
  · rw [unused h] at e
    cases e

end SSA.ContextsComparison.Opaque.Proofs
