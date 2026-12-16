module

public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Next

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Reserve.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R)

variable {P : Assn (model N) Γ} {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)}
  {r t : R N (sig.etrg f :: Γ) A} {d n e m : ℕ}

@[expose] def emit (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) : T Γ (sig.etrg f) :=
  .op f v (.app .stoup (.var .z))

theorem emit_den (γ : (model N).env Γ) :
    (realize (model N) (emit f v)).den γ = (model N).act f ((model N).val v γ) := by
  simp only [emit, realize, RTm.den, Model.val, Model.var, Tree.bind_ret]

theorem factor (v : Tm sig .pure Γ (sig.esrc f)) (r : T (sig.etrg f :: Γ) A) :
    LEqv (.slet (.lam r) (emit f v)) (.op f v r) := by
  refine .trans (.slet_beta _ _) (.op_congr (S := sig) f (.refl _) ?_)
  have h := LEqv.arr_beta r.wk₁ (.var .z)
  rwa [LTm.wk₁_subst₁_var] at h

theorem emit_block (hf : f ≠ .ch) : Block (sig.etrg f) 1 (cost f) (realize (model N) (emit f v)) :=
  .op f v hf (.jump (d := 0) (n := 0) _)

-- Action congruence using the exact continuation input. This
-- includes allocations, whose freshness is essential here.
theorem cong_op (hr : Block A d n r) (ht : Block A e m t) (hf : f ≠ .ch) (hp : Exact P)
    (ok : Safe P (.op f v r)) (eq : Eql (next P f v) r t) :
    Eql P (.op f v r) (.op f v t) := by
  obtain ⟨u, _, rfl⟩ := hr.real
  obtain ⟨z, _, rfl⟩ := ht.real
  let Q := next P f v
  have h : LocalPost (cost f) (realize (model N) (emit f v)) P Q := by
    intro γ w hw
    rw [emit_den]
    exact ⟨safe_head ok hw, fun B _ _ hx hd _ => ⟨w, hw, B, hd, hx⟩⟩
  have dr := (block_total (emit_block hf) hp.named h).forgetReg
  have lab : Der (specs N) (effects N) (.eqLab (.arr A .top .one)
      (.lam (realize (model N) u)) (.lam (realize (model N) z)) (.arr _ Q .one)) := .congLam eq
  have e := Der.congSletReg lab dr.reflReg
  have du := typed (.op f v hf hr) ok
  have a := (Direct.rewrite (factor v u).symm du).2
  have dk := typed ht (safe_l eq.symmReg)
  have sub : SubD (.arr _ Q .none) ((LTyR.arr _ Q Fx.one).seq Fx.none) :=
    .arr (fun _ _ h => h) (Fx.both_le_right _ _)
  have dg := dr.thenReg (𝓔 := effects N) Fx.none
  have dz : Ty P (realize (model N) (.slet (.lam z) (emit f v))) :=
    .sletReg (.lam (𝓔 := effects N) (ε := Fx.none) dk) ((dg.narrowReg sub).subEffectReg (Fx.le_none _))
  exact a.transReg (e.transReg (Direct.rewrite (factor v z) dz).2)

end SSA.TypedCompleteness.Reserve.Proofs
