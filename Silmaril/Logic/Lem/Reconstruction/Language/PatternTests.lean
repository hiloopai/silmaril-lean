module

import Silmaril.Logic.Lem.Reconstruction.Language.PatternThms

/-! # Discrimination before interpretation and preservation on partial patterns -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Tests
open Core

private def key := ["Demo", "X"]
private def ns : Elaboration.Namespace := .table ["Demo"] [("X", key)] [] {constructors := [key]}
private def x : Surface.Name := ⟨default, "X"⟩
private def pat : Surface.Pattern := ⟨default, .app ⟨x, []⟩ []⟩
private abbrev token : Ty 0 := Library.Scalar.atom ["Demo"] "token"
private def values : List (Elaboration.Key × Scheme) := [(key, ⟨0, token⟩)]

private def tag : Binds ns [] [] pat token [] [] values :=
  ⟨.via (.constant key token) .wild, .constant (by simp)
    ⟨rfl, ⟨_, _, _, rfl⟩, _, .inl rfl, Fin.elim0, by simp [token, Library.Scalar.atom, Ty.subst, mappedArgs_eq]⟩,
   fun _ => rfl, .nil⟩

private def shadow : Binds ns [] [] pat .bool [("X", .bool)] ["X"] values :=
  .name (.inl (.head _))

example : ¬ Binder ns values [] x := by
  rintro (mem | absent | ⟨k, _, _, _, found, _, sch, known, _, eq⟩)
  · exact List.not_mem_nil mem
  · change some key = none at absent; cases absent
  · change some key = some k at found
    cases Option.some.inj found
    rcases known with h | ⟨h, _⟩
    · change some ⟨0, token⟩ = some sch at h
      cases Option.some.inj h
      cases eq
    · change some (⟨0, token⟩ : Scheme) = none at h
      cases h

variable {D : TypeModel} {O : @Pattern.Observations D} {F : Fragment} {M : Model F}
    {δ : TyEnv 0} (ops : @Ops D _ δ) (l : Pattern.Locals 0) (ρ : Env δ l.ctx)

example (b : Bool) : shadow.match? ops b l ρ = some (ρ.push (a := .bool) b) := rfl

/-- No coverage assumption. Only the constructor's own value matches. -/
example (c : Pattern.Constant M token) (law : c.value.value M δ = ops.constant key token)
    (input : Val δ token) (σ : Env δ l.ctx) :
    tag.match? ops input l ρ = some σ ↔ input = ops.constant key token ∧ ρ = σ := by
  have h := Binds.match_iff (ps := []) (b := tag) (Implements.constant law) (l := l) rfl input ρ σ
  exact h.trans ((c.matches δ l ρ input σ).trans (by rw [law]))

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Tests
