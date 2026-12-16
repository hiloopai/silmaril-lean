module

import Silmaril.SSA.RefillCalculus.Thms

/-! Clients on the standard heap of Neel Krishnaswami's λ_lab.
The small signature contains no heap optimization equations. -/

namespace SSA.RefillCalculus.Client

open Ref SSA.Std BaseStructure ResetSimulation Silmaril.SSA.FixIgnores

private abbrev loc : sig.Ty := .base .loc
private abbrev val : sig.Ty := .base .val
private abbrev payload : Tm sig .pure [val] val := .var .z
private noncomputable abbrev post : Assn (model ℕ) [loc, val] := pt (.var .z) payload.wk
private noncomputable abbrev result : LTyR (model ℕ) [val] (.arr loc) := .arr _ post Fx.one
private noncomputable abbrev jump : RTm (model ℕ) [loc, val] (.arr loc) .reg := RTm.exit (.var .z)
private noncomputable abbrev slow : RTm (model ℕ) [val] (.arr loc) .reg :=
  .op SEOp.alloc (numT 0) (.op SEOp.write (.pair (.var .z) payload.wk) jump.wk)
private noncomputable abbrev fast : RTm (model ℕ) [val] (.arr loc) .reg :=
  .op SEOp.alloc payload jump

-- Return the fresh location. Its cell can hold an external pointer.
private theorem compiled : Der (heap ℕ) (HeapTypicality.effects ℕ) (.eqReg result slow fast .emp) := by
  apply alloc_write (heapSubst ℕ) (numT 0) payload
  change TypReg result.wk jump (post.star Assn.emp)
  rw [SSA.Std.star_emp]
  apply ValidReg.typ
  exact (ValidReg.app (ValidLab.stoup .part result.wk) (.var .z)).conseq (by
    rintro ⟨γ, x⟩ w hx
    change w ∈ post.sat (γ, (model ℕ).val (.var .z) (γ, x))
    rwa [SSA.Std.val_var_z])

example : EqReg result slow fast .emp := heap_sound compiled

-- The same-cell optimization at the original two nested binders.
example {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (model ℕ) Γ k}
    {r : RTm (model ℕ) Γ k .reg} {F : Assn (model ℕ) Γ}
    (a : Tm sig .pure Γ loc) (v u : Tm sig .pure Γ val) (h : TypReg L r ((pt a u).star F)) :
    Der (heap ℕ) (HeapTypicality.effects ℕ) (.eqReg L
      (.op SEOp.write (.pair a v) (.op SEOp.write (.pair a.wk u.wk) r.wk.wk))
      (.op SEOp.write (.pair a u) r.wk) ((ptAny a).star F)) := by
  have d := write_write (heapSubst ℕ) a v u h
  change Der _ _ (.eqReg L (.op SEOp.write (.pair a v) (store a u r).wk) _ _) at d
  rw [store_wk] at d
  exact d

-- No primitive equations. Derive reset absorption for an arbitrary
-- location-indexed precise part. Only the disposable-refill extension is used.
example (P Q : Assn (model ℕ) [loc]) (q : Silmaril.SSA.FixIgnores.Precise Q) :
    Der (extend (specs ℕ)) (HeapTypicality.effects ℕ)
      (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)) :=
  removal_absorbs equivariant noInvent Heap.w1 SSA.Std.w2 (heapSubst ℕ) q

end SSA.RefillCalculus.Client
