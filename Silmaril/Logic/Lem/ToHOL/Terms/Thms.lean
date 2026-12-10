module

public import Silmaril.Logic.Lem.ToHOL.Terms.Defs
public import Silmaril.Logic.Lem.Core.ToHOL.Thms
import Silmaril.Proofs.Logic.Lem.ToHOL.Terms

/-! # Open terms in the two HOL interpretations -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core

variable {F : Fragment} {n d : Nat} {l : Layout n} {Γ : Ctx n d}
  {Δ : List HOLLight.Ty} {a : Ty n} {b : Binding F l} {t : Term F Γ a} {u : HOLLight.Tm}

theorem Represents.covers {k : Nat} (e : Represents b k t u) (hc : ∀ i, Covers l.types (Γ i)) :
    Covers l.types a :=
  Proofs.covers e hc

theorem Represents.typed (e : Represents b Δ.length t u) (h : Fits l.types Γ Δ) :
    HOLLight.HasType l.sig Δ u (ty l.types a) :=
  Proofs.typed e h rfl

def Represents.checked (e : Represents b Δ.length t u) (h : Fits l.types Γ Δ) :
    HOLLight.Checked l.sig Δ (ty l.types a) :=
  ⟨u, e.typed h⟩

namespace Representation

universe w

variable {tm : TypeModel} {M : Model F} {δ : TyEnv n} {N : HOLLight.Model.{w} l.sig}
  (R : Representation b M δ N) (ρ : HOLLight.TypeValuation.{w})

theorem pull_onto (h : Fits l.types Γ []) :
    Function.Surjective (fun ν => R.pull ρ h ν .empty) :=
  Proofs.pull_onto R ρ h

variable (e : Represents b Δ.length t u) (h : Fits l.types Γ Δ)
  (ν : HOLLight.FreeEnv N ρ) (η : HOLLight.BoundEnv N ρ Δ)

/-- Constructor-level validation suffices for all related open terms. -/
theorem denote :
    (e.checked h).denote N ρ ν η =
      R.encode ρ (e.covers h.covers) (t.eval M δ (R.pull ρ h ν η)) :=
  ((e.checked h).eval_denote _ _ _ _).unique (Proofs.eval R ρ ν e h rfl η)

theorem eval_iff (v : HOLLight.Value N ρ (ty l.types a)) :
    HOLLight.Eval N ρ ν η u (ty l.types a) v ↔
      v = R.encode ρ (e.covers h.covers) (t.eval M δ (R.pull ρ h ν η)) :=
  ((e.checked h).eval_iff _ _ _ _ v).trans (by rw [R.denote])

theorem sorted_iff (free : @HOL.FreeEnv _ (Core.ToHOL.families F δ))
    (y : @HOL.DenoteTy _ (Core.ToHOL.families F δ) (Core.ToHOL.ty F a)) :
    @HOL.Eval _ _ (Core.ToHOL.families F δ) (Core.ToHOL.primitives M δ) _ (Core.ToHOL.ctx F Γ)
      free (Core.ToHOL.env F δ (R.pull ρ h ν η))
      (Core.ToHOL.term t.erase) (Core.ToHOL.ty F a) y ↔
    y = Core.ToHOL.encode F δ a
      ((R.encode ρ (e.covers h.covers)).symm ((e.checked h).denote N ρ ν η)) := by
  rw [R.denote, Equiv.symm_apply_apply]
  exact Core.ToHOL.eval_iff M δ free t _ y

end Representation

variable {tm : TypeModel} (M : Model F) (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})

theorem pull_onto (h : Fits l.types Γ []) :
    Function.Surjective (fun ν => pull b M δ ρ h ν .empty) :=
  (b.representation M δ).pull_onto ρ h

namespace Represents

variable (e : Represents b Δ.length t u) (h : Fits l.types Γ Δ)
  (ν : HOLLight.FreeEnv (b.model M δ) ρ) (η : HOLLight.BoundEnv (b.model M δ) ρ Δ)

theorem denote :
    (e.checked h).denote (b.model M δ) ρ ν η =
      encode tm δ ρ (e.covers h.covers) (t.eval M δ (pull b M δ ρ h ν η)) :=
  (b.representation M δ).denote ρ e h ν η

theorem eval_iff (v : HOLLight.Value (b.model M δ) ρ (ty l.types a)) :
    HOLLight.Eval (b.model M δ) ρ ν η u (ty l.types a) v ↔
      v = encode tm δ ρ (e.covers h.covers) (t.eval M δ (pull b M δ ρ h ν η)) :=
  (b.representation M δ).eval_iff ρ e h ν η v

/-- Via the Lem image, the sorted HOL evaluator returns exactly the decoded
HOL Light denotation transported to the sorted carrier. -/
theorem sorted_iff (free : @HOL.FreeEnv _ (Core.ToHOL.families F δ))
    (y : @HOL.DenoteTy _ (Core.ToHOL.families F δ) (Core.ToHOL.ty F a)) :
    @HOL.Eval _ _ (Core.ToHOL.families F δ) (Core.ToHOL.primitives M δ) _ (Core.ToHOL.ctx F Γ)
      free (Core.ToHOL.env F δ (pull b M δ ρ h ν η))
      (Core.ToHOL.term t.erase) (Core.ToHOL.ty F a) y ↔
    y = Core.ToHOL.encode F δ a
      ((encode tm δ ρ (e.covers h.covers)).symm ((e.checked h).denote (b.model M δ) ρ ν η)) :=
  (b.representation M δ).sorted_iff ρ e h ν η free y

end Represents
end Silmaril.Logic.Lem.ToHOL
