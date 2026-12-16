module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Simulation

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

open PureLoop.Proofs (chain rev)

variable {t : RTm I Γ (.prod k j) (.lab j)} {z : RTm I Γ l .reg} {M : LTyR I Γ j}
    (E : PureEffects e)
include E

/-- Disjunction is a rule on regions. Bind each leaf's argument
before splitting it into accessible and inaccessible inputs. -/
private theorem spin_fix (ht : Pure t) (ha : ∀ A, Absorb sg e (t.wk (A := A))) (hm : One M) :
    LabEq sg e (.fix (const (spin (l := l)) k) t) (const spin j) M := by
  have hz : Pure (spin (I := I) (Γ := Γ) (l := l)) := ⟨trivial, trivial⟩
  have hs : Pure (RTm.fix (const (spin (l := l)) k) t) := ⟨pure_const hz _, ht⟩
  apply ext_const E hs hm
  intro A f
  rw [Route.wk]
  change RegEq sg e (.app (f.proj (.fix (const spin k).wk t.wk)) (.var .z)) spin (f.pre M)
  rw [const_wk hz]
  let u := t.wk (A := A)
  let r := spin (I := I) (Γ := A :: Γ) (l := l)
  have hr : Pure r := pure_wk (A := A) hz
  obtain ⟨B, hb, b⟩ := record (I := I) (k := j) (fun γ x _ => FiniteAt u γ x)
    (fun π _ _ _ => move_finite π)
  obtain ⟨D, hd, d⟩ := record (I := I) (k := j) (fun γ x _ => ¬ FiniteAt u γ x)
    (fun π _ _ _ => move_infinite π)
  have q := finite_fix E (pure_wk ht) (ha A) hr (J := B)
    (fun γ x w h => ⟨(b γ x w).mp h, .inl rfl⟩)
  have p := infinite_fix E (pure_const hr k) (pure_wk ht) (ha A) (J := D)
    (fun γ x w h => (d γ x w).mp h)
  let v : Tm S .pure (A :: Γ) A := .var .z
  have arg (J : LTyR I (A :: Γ) j) γ w :
      w ∈ ((f.pre J).subst v).sat γ ↔ w ∈ J.at γ (f.inj I (I.val v γ)) := by
    change w ∈ (f.pre J).sat (γ, I.val v γ) ↔ _
    rw [Route.pre_sat]
  have a := project_const E hr hb q f v (fun γ w => (arg B γ w).mp)
  have c := project_const E hr hd p f v (fun γ w => (arg D γ w).mp)
  have cover : (f.pre M).Entails (((f.pre B).subst v).or ((f.pre D).subst v)) := by
    intro γ w _
    by_cases h : FiniteAt u γ (f.inj I (I.val v γ))
    · exact .inl ((arg B γ w).mpr ((b ..).mpr h))
    · exact .inr ((arg D γ w).mpr ((d ..).mpr h))
  exact ⟨_, (a.choose_spec.orEq c.choose_spec).conseqEq (h2 := cover)⟩

/-- The actual external continuation only needs to absorb exits
that the fix can reach. -/
theorem absorb_fix {s : RTm I Γ l (.lab k)} (ht : Pure t) (a : Absorb sg e s)
    (b : Absorb sg e t) (bw : ∀ A, Absorb sg e (t.wk (A := A))) : Absorb sg e (.fix s t) := by
  intro o z M hz hm h
  obtain ⟨K, hk, ck⟩ := can_record z s
  obtain ⟨J, hj, cj⟩ := can_record z (.fix s t)
  have dt : Der sg e (.lab .part (.prod K J) t J) := by
    apply typed_lab (L := .prod K J) E ht ⟨hk, hj⟩ hj
    intro γ x w hw y hy
    have hc := (cj γ x w).mp hw
    rw [RTm.den_fix_beta, RTm.den_ssubst] at hc
    have hu := hc.next hy
    cases y with
    | inl y => exact (ck ..).mpr hu
    | inr y => exact (cj ..).mpr hu
  have hs := a z K hz hk (fun γ x w hw => (ck γ x w).mp hw)
  have eq : LabEq sg e (.fix (s.ssubst (const z l)) t) (.fix (const z k) t) J :=
    ⟨_, hs.choose_spec.congFix (.reflLab (d1 := dt))⟩
  refine lab_chain (eq.sub (fun γ x w hw => (cj ..).mpr (h γ x w hw))) ?_
  by_cases he : z = spin
  · subst z; exact spin_fix E ht bw hm
  · refine finite_fix E ht b hz ?_
    intro γ x w hw
    have hc := (h γ x w hw).first
    obtain ⟨y, hy⟩ := hc.resolve_left he
    exact ⟨finite_of_return (fun hn => Tree.bot_ne_ret y (hn.symm.trans hy)), hc⟩

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
