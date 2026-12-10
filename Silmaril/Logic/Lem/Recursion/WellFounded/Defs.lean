module

public import Silmaril.Logic.Lem.Recursion.Defs

/-! # Executable well-founded recursion on typed calls -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion

open Core

variable {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k} {δ : TyEnv n}

/-- Evaluate with a table defined only at keys satisfying the call predicate. -/
def Body.runOn (M : Model F) {P : Key S δ → Prop} (f : ∀ x, P x → Result x)
    {d : Nat} {Γ : Ctx n d} {b : Ty n} (t : Body F S Γ b) (ρ : Env δ Γ) :
    t.calls M P ρ → Val δ b :=
  match t with
  | .ret u => fun _ => u.eval M δ ρ
  | .branch p yes no => fun h =>
      if e : (show Bool from p.eval M δ ρ) then
        yes.runOn M f ρ (by simpa only [calls, ite_eq_left e] using h)
      else
        no.runOn M f ρ (by simpa only [calls, ite_eq_right e] using h)
  | .call i arg next => fun h =>
      let v := f ⟨i, arg.eval M δ ρ⟩ h.1
      next.runOn M f (ρ.push v) (h.2 v)

/-- Recur only on certified predecessors. The relation may be undecidable. -/
def Group.evalWF (g : Group F S) (M : Model F) (δ : TyEnv n)
    {r : Key S δ → Key S δ → Prop} (wf : WellFounded r) (h : g.Decreases M r) : Table S δ Id :=
  wf.fix fun x rec => (g.frame x).body.runOn M rec (g.frame x).env (h x)

end Silmaril.Logic.Lem.Recursion
