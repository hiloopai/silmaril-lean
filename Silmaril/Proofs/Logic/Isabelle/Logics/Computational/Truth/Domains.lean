module

public import Silmaril.Logic.Isabelle.Logics.Computational.Truth.Defs

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.Computational.Truth

open Silmaril.Logic.Isabelle.Logics Computational Computational.Truth
open OmegaCompletePartialOrder Silmaril.Semantics.Domain

private theorem fix_truth (f : Part Bool →𝒄 Part Bool) : fix f = f ⊥ := by
  have h : f ⊥ ≤ fix f := (f.monotone bot_le).trans (fix_eq f).le
  rcases Flat.le_iff_eq_none_or_eq.mp h with e | e
  · exact (le_antisymm (fix_le e.le) bot_le).trans e.symm
  · exact e.symm

theorem flat_inj : Function.Injective flat := by
  intro v w h
  cases v <;> cases w
  · rfl
  · exact (Part.some_ne_none _ h.symm).elim
  · exact (Part.some_ne_none _ h).elim
  · exact congrArg some (Part.some_injective h)

theorem denotational {k} (M : LCF.Model) (e : Truth k) (ρ : Env k) :
    LCF.denote M e.term (environment M ρ) = flat (e.value ρ) := by
  induction e with
  | bottom | bit | here => rfl
  | up e ih => exact ih ρ.1
  | cond b x y ib ix iy =>
    change condFun (LCF.denote M b.term (environment M ρ)) (LCF.denote M x.term (environment M ρ))
      (LCF.denote M y.term (environment M ρ)) = flat ((b.value ρ).bind fun t => if t then x.value ρ else y.value ρ)
    erw [ib, ix, iy]
    cases b.value ρ with
    | none => exact condFun_none _ _
    | some v => cases v with
      | true => exact condFun_true _ _
      | false => exact condFun_false _ _
  | fix e ih =>
    let f : Part Bool →𝒄 Part Bool := LCF.denote M (.lam e.term) (environment M ρ)
    exact (fix_truth f).trans (ih (ρ, none))

theorem env_surj {k} (M : LCF.Model) : Function.Surjective (environment M (k := k)) := by
  induction k with
  | zero => exact fun y => ⟨(), (Part.eq_none_iff.mpr fun x => Empty.elim x).symm⟩
  | succ k ih =>
    rintro ⟨x, y⟩
    obtain ⟨ρ, rfl⟩ := ih x
    rcases Flat.bool_cases y with rfl | rfl | rfl
    · exact ⟨(ρ, none), rfl⟩
    · exact ⟨(ρ, some true), rfl⟩
    · exact ⟨(ρ, some false), rfl⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.Computational.Truth
