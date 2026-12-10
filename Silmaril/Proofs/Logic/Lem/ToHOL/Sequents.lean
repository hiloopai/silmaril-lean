module

public import Silmaril.Logic.Lem.ToHOL.Sequents.Defs

public section

namespace Silmaril.Logic.Lem.ToHOL.Proofs

open Core
open Institution.Metatheory.HOL (room Seq sat_iff_shallow)
open CategoryTheory (Discrete)

variable {F : Fragment} {n d : Nat} {l : Layout n} {Γ : Ctx n d}
  {b : Binding F l} {t : Term F Γ .bool} {u : HOLLight.Tm}
  (e : Represents b 0 t u) (h : Fits l.types Γ [])

universe w

variable {tm : TypeModel} {M : Model F} {δ : TyEnv n}
  {N : HOLLight.Model.{w} l.sig} (R : Representation b M δ N)

include R in
theorem sat_iff :
    (room l.sign).Sat (Discrete.mk N) (e.sequent h) ↔
    ∀ ξ, t.eval M δ ξ = true := by
  let E := Σ ρ, HOLLight.FreeEnv N ρ
  let read (x : E) : HOLLight.Carrier.bool.{w} := (Represents.checked (Δ := []) e h).denote N x.1 x.2 .empty
  refine Targets.validateAt M δ t _ _ read HOLLight.Carrier.Truth ?_
    (fun x => R.pull x.1 h x.2 .empty) ?_ ULift.up (fun _ => Iff.rfl) ?_
  · refine (sat_iff_shallow N _).trans ⟨?_, ?_⟩
    · rintro hs ⟨ρ, ν⟩
      exact hs ρ ν (by simp [Represents.sequent, Seq.closed])
    · exact fun hs ρ ν _ => hs ⟨ρ, ν⟩
  · intro ξ
    let ρ : HOLLight.TypeValuation.{w} := fun _ => .unit
    obtain ⟨ν, hν⟩ := R.pull_onto ρ h ξ
    exact ⟨⟨ρ, ν⟩, hν⟩
  · exact fun x => (R.denote (Δ := []) x.1 e h x.2 .empty).trans (R.bool x.1 _)

include R in
theorem equation_iff {a : Ty n} {p q : Term F Γ a} {x y : HOLLight.Tm}
    (left : Represents b 0 p x) (right : Represents b 0 q y) :
    (room l.sign).Sat (Discrete.mk N) (left.equation right h) ↔
      ∀ ξ, p.eval M δ ξ = q.eval M δ ξ := by
  have atEnv (ρ : HOLLight.TypeValuation.{w}) (ν : HOLLight.FreeEnv N ρ) :
      HOLLight.Holds N ρ ν (HOLLight.Tm.equal (ty l.types a) x y) ↔
        p.eval M δ (R.pull ρ h ν .empty) = q.eval M δ (R.pull ρ h ν .empty) := by
    rw [HOLLight.Holds.equal_iff]
    simp only [R.eval_iff (Δ := []) ρ left h ν .empty, R.eval_iff (Δ := []) ρ right h ν .empty,
      exists_eq_left, Equiv.apply_eq_iff_eq]
  constructor
  · intro hs ξ
    let ρ : HOLLight.TypeValuation.{w} := fun _ => .unit
    obtain ⟨ν, rfl⟩ := R.pull_onto ρ h ξ
    exact (atEnv ρ ν).mp (hs ρ ν (by simp [HOLLight.HypsTrue, Represents.equation, Seq.closed]))
  · exact fun hs ρ ν _ => (atEnv ρ ν).mpr (hs _)

variable {ps : Set (Sentence F)} {Δ A : Set (Seq l.sign)}

theorem realizable_union (ha : b.Realizable.{w} ps A) (linked : ∀ s ∈ Δ, LinkedPremise b ps s) :
    b.Realizable.{w} ps (A ∪ Δ) := by
  intro M hp δ
  obtain ⟨N, ⟨R⟩, hN⟩ := ha M hp δ
  refine ⟨N, ⟨R⟩, ?_⟩
  rintro s (hs | hs)
  · exact hN s hs
  · obtain ⟨_, _, p, _, ep, hc, hm, rfl⟩ := linked s hs
    exact (sat_iff ep hc R).mpr (hp p.close hm δ)

end Silmaril.Logic.Lem.ToHOL.Proofs
