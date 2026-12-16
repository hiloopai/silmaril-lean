module

public import Silmaril.SSA.ImplementationMaps.Observation.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Observation.Strict
import Silmaril.Proofs.SSA.ImplementationMaps.Observation.Expansion

/-! Sharp tests for equality of outcomes and absence of hidden blocking. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type}
  [NomSepAlg 𝔸 W] {I : Model 𝔸 S W} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)

include he hi hw

theorem progress_iff : Progress F ↔
    ∀ {X : Type} [Nominal 𝔸 X] {s : Finset 𝔸} (e : I.T X), Supports (↑s : Set 𝔸) e →
      ∀ w, (reduct F keep).M.out e w = I.M.out (expand F.fullCode e) w := by
  constructor
  · intro hp X _ s e hs w
    by_cases h : (reduct F keep).M.Faults e w
    · by_cases k : I.M.Faults (expand F.fullCode e) w
      · simp only [out, h, k, ↓reduceIte]
      · exact (reverse_out keep he hi hw hp hs w k).symm
    · exact reduct_out keep he hi hw hs h
  · rintro all ⟨f, x⟩ w nf
    let a : I.sig.Act := ⟨.inl f, x⟩
    have k := all (Tree.op a) (natural_support natural_op a) w
    rw [expand_op] at k
    have safe := ((out_iff nf).mp k.symm).1
    obtain ⟨O, h⟩ := Option.ne_none_iff_exists'.mp (mt faults_op_iff.mpr safe)
    exact (collapse_some.mp h).1

theorem unblocked_iff : Unblocked F ↔
    ∀ {X : Type} [Nominal 𝔸 X] {s : Finset 𝔸} (e : I.T X), Supports (↑s : Set 𝔸) e →
      ∀ w, ¬ (reduct F keep).M.Faults e w → ¬ (reduct F keep).M.Blocked e w →
        ¬ I.M.Blocked (expand F.fullCode e) w := by
  constructor
  · intro hu X _ s e hs w nf nb
    have safe := mt strict_faults.mp (not_or.mpr ⟨nf, nb⟩)
    have ok := ((out_iff safe).mp (strict_forward keep he hi hw hu hs w safe)).1
    exact (not_or.mp (mt strict_faults.mpr ok)).2
  · rintro all ⟨f, x⟩ w accept
    let a : I.sig.Act := ⟨.inl f, x⟩
    have step : (reduct F keep).M.step a w = some {o | I.M.ExitsTo (F.code ⟨f, x⟩) w o} :=
      collapse_some.mpr ⟨accept, rfl⟩
    have nf : ¬ (reduct F keep).M.Faults (Tree.op a) w := by simp [faults_op_iff, step]
    have hne : {o | I.M.ExitsTo (F.code ⟨f, x⟩) w o}.Nonempty := accept.2.2
    have nb : ¬ (reduct F keep).M.Blocked (Tree.op a) w :=
      fun h => hne.ne_empty (Option.some.inj (step.symm.trans (blocked_op_iff.mp h)))
    have k := all (Tree.op a) (natural_support natural_op a) w nf nb
    rwa [expand_op] at k

theorem blocked_iff (hp : Progress F) (hu : Unblocked F) {X : Type} [Nominal 𝔸 X]
    {e : I.T X} {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) e) {w : W}
    (nf : ¬ (reduct F keep).M.Faults e w) :
    (reduct F keep).M.Blocked e w ↔ I.M.Blocked (expand F.fullCode e) w := by
  apply not_iff_not.mp
  refine ⟨(unblocked_iff keep he hi hw).mp hu e hs w nf, fun nb => ?_⟩
  have ok := ((out_iff nf).mp (reduct_out keep he hi hw hs nf)).1
  have safe := mt strict_faults.mp (not_or.mpr ⟨ok, nb⟩)
  have h := ((out_iff safe).mp (strict_reverse keep he hi hw hp hs w safe)).1
  exact (not_or.mp (mt strict_faults.mpr h)).2

end SSA.Ref.ImplementationMaps.Proofs
