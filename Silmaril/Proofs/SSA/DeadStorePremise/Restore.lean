module

public import Silmaril.Proofs.SSA.DeadStorePremise.Choice

/-! Read the original contents before restoring zero on every path. -/

@[expose] public section
namespace SSA.DeadStorePremise.Proofs

open Nom Ref SepAlg Machine SSA.Std
open scoped Pointwise
noncomputable section
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {γ : (model 𝔸).env Context} {v : Val 𝔸} {w : Heap 𝔸} {l : 𝔸}

private theorem read_step (h : w.val l = some v) :
    (model 𝔸).M.step (readA l) w = some {Res.mk ∅ (v, w)} := by
  change (mach 𝔸).step ⟨SEOp.read, l⟩ w = _
  rw [Std.step_read, h]
  rfl

private theorem write_step (h : l ∈ w.dom) (u : Val 𝔸) :
    (model 𝔸).M.step (writeA l u) w = some {Res.mk ∅ (PUnit.unit, w.set l u)} := by
  change (mach 𝔸).step ⟨SEOp.write, (l, u)⟩ w = _
  rw [Std.step_write, ite_eq_left h]
  rfl

private theorem write_out {Γ : Ctx sig} (δ : (model 𝔸).env Γ)
    (z : Tm sig .pure Γ (.base .loc)) (n : ℕ) (r : RTm (model 𝔸) (.unit :: Γ) Labels .reg)
    (hl : (model 𝔸).val z δ = l) (h : l ∈ w.dom) :
    (model 𝔸).M.out ((RTm.op SEOp.write (.pair z (numT n)) r).den δ) w =
      (model 𝔸).M.out (r.den (δ, PUnit.unit)) (w.set l (.num n)) := by
  simp only [RTm.den, Model.val, val_numT, hl]
  exact out_op_bind_uniq equiv invent (funSupports_cont r δ id (fun _ _ => rfl))
    (write_step h (.num n))

theorem region_out (hl : (model 𝔸).val addr γ = l) (h : w.val l = some v) :
    (model 𝔸).M.OutIs ((region 𝔸).den γ) w (results v (w.set l (.num 0))) := by
  have s := funSupports_cont (restore 𝔸) γ id (fun _ _ => rfl)
  have a : (model 𝔸).M.out ((region 𝔸).den γ) w =
      (model 𝔸).M.out ((restore 𝔸).den (γ, v)) w := by
    simp only [region, RTm.den, hl]
    exact out_op_bind_uniq equiv invent s (read_step h)
  have b : (model 𝔸).val (addr.wk (B := .base SBase.val)) (γ, v) = l := by
    simp only [Tm.wk, Model.val_ren, (model 𝔸).renEnv_wk (A := .base .val) γ v, hl]
  exact (choice_out γ v _).of_out_eq
    (a.trans (write_out (Γ := .base SBase.val :: Context) (γ, v) addr.wk 0 (choose 𝔸) b (Heap.mem_dom_of_eq_some h)))

theorem written_out (hl : (model 𝔸).val addr γ = l) (h : l ∈ w.dom) :
    (model 𝔸).M.OutIs ((written 𝔸).den γ) w (results (.num 1) (w.set l (.num 0))) := by
  have a := write_out γ addr 1 (region 𝔸).wk hl h
  rw [RTm.den_wk] at a
  have b : (w.set l (.num 1)).val l = some (.num 1) := by simp [Heap.set_val]
  have r := region_out hl b
  rw [set_set] at r
  exact r.of_out_eq a

end
end SSA.DeadStorePremise.Proofs
