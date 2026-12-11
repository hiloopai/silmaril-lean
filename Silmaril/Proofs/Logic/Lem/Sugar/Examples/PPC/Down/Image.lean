module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Terms
public import Silmaril.Logic.Lem.Sugar.Operators.Thms

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
open Core Library.Collections
variable {D : TypeModel} {F : Fragment} {M : @Model D F} {n d : Nat} {Γ : Ctx n d}
  (k : Kit M) (h : Carriers D) (δ : TyEnv n) (ρ : Env δ Γ) {a b : Ty n}

theorem inst_eval {s : Scheme} {Γ : Ctx s.arity d} (c : F.Const s) (δ : TyEnv s.arity) (ρ : Env δ Γ) :
    (inst c).eval M δ ρ = M _ c δ :=
  eq_of_heq (Ref.eval_term ⟨_, c, Ty.param⟩ (Ty.subst_id _) M δ ρ)

private theorem dom (s : Term F Γ (set a)) (x : Val δ a) :
    (k.dom s).mem δ ρ x ↔ x ∈ h.elts δ a (s.eval M δ ρ) := by
  unfold Kit.dom Domain.mem
  simp only [Term.eval, Sugar.Sets.Codec.read_eq]; rfl

private theorem box (s : Term F Γ (setTy a)) (x : Val δ a) :
    x ∈ h.elts δ a ((Term.app k.codec.write s).eval M δ ρ) ↔ s.eval M δ ρ x = true := by
  change h.pred δ a (k.codec.write.eval M δ ρ (s.eval M δ ρ)) x = true ↔ _
  erw [Sugar.Sets.Codec.write_eq]
  change h.pred δ a ((h.pred δ a).symm _) x = true ↔ _
  erw [Equiv.apply_symm_apply]
  rfl

theorem singleton (t : Term F Γ a) : h.elts δ a ((k.singleton t).eval M δ ρ) = {t.eval M δ ρ} := by
  ext x
  erw [Kit.singleton, box, eval_setLiteral]
  simp [eq_comm]

theorem image (s : Term F Γ (set a)) (t : Term F (Γ.push a) b) (p : Term F (Γ.push a) .bool) (y : Val δ b) :
    y ∈ h.elts δ b ((k.image s t p).eval M δ ρ) ↔
      ∃ x ∈ h.elts δ a (s.eval M δ ρ), p.eval M δ (ρ.push x) = true ∧ t.eval M δ (ρ.push x) = y := by
  unfold Kit.image
  erw [box, eval_union]
  apply exists_congr
  intro x
  apply and_congr (dom k h δ ρ s x)
  simp only [Term.eval, eval_branch, ↓reduceIte]
  split <;> simp_all [eval_setLiteral]
  exact fun _ => rfl

theorem any (s : Term F Γ (set a)) (p : Term F (Γ.push a) .bool) :
    (k.any s p).eval M δ ρ = true ↔
      ∃ x ∈ h.elts δ a (s.eval M δ ρ), p.eval M δ (ρ.push x) = true := by
  unfold Kit.any
  simp only [Term.eval, eval_branch, ↓reduceIte]
  erw [eval_someWhere]
  simp only [dom k h]
  rfl

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
