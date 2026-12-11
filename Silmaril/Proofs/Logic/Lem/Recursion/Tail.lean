module

public import Silmaril.Logic.Lem.Recursion.Tail.Defs
public import Silmaril.Logic.Lem.Recursion.Lowering.Thms

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core Classical

variable {I : TypeModel} {n k d : Nat} {F : Fragment} {S : Signature n k} {Γ : Ctx n d} {b : Ty n}
  (M : Model F) (δ : TyEnv n) (v : ∀ b, Val δ b)

private theorem run_tail (f : Table S δ Part) {t : Body F S Γ b} (h : t.IsTail) (ρ : Env δ Γ) :
    t.run M (m := Id) (fun x => (f x).getOrElse (v (S.cod x.1))) ρ =
      (t.run M f ρ).getOrElse (v b) := by
  induction h with
  | ret t => rw [Part.getOrElse_of_dom _ (by trivial)]; rfl
  | branch p hy hn iy ineg =>
    simp only [Body.run]
    split <;> assumption
  | tail i arg =>
    have e : (Body.tail i arg).run M f ρ = f ⟨i, arg.eval M δ ρ⟩ := bind_pure _
    rw [e]
    rfl

theorem tail_solves {g : Group F S} (h : g.IsTail) : g.Solves M (g.complete M δ (S.uniform v)) := by
  funext x
  have ht := h x.1 _ ((g.rules x.1).select_mem δ x.2)
  have e := run_tail M δ v (g.denote M δ) ht (g.frame x).env
  change _ = (g.step M (g.denote M δ) x).getOrElse _ at e
  rw [g.unfold_denote M δ] at e
  exact e

end Silmaril.Logic.Lem.Recursion.Proofs
