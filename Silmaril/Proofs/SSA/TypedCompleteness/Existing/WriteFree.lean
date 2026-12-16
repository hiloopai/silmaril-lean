module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Complete

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Existing.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
open SSA.TypedCompleteness.Proofs (realize_wk)

variable {r : Reg sig Γ l} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}

private theorem then_exit {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f))
    {γ : (model N).env Γ} {w q u : Heap N} {a : (model N).lab l}
    {b : (model N).ty (sig.etrg f)}
    (hx : (mach N).step ⟨f, (model N).val v γ⟩ w = some {Res.mk ∅ (b, q)})
    (hy : (model N).M.Exits ((realize (model N) r).den γ) q ∅ a u) :
    (model N).M.Exits ((realize (model N) (.op f v r.wk)).den γ) w ∅ a u := by
  let t := realize (model N) (r.wk (B := sig.etrg f))
  have ht : (model N).M.Exits (t.den (γ, b)) q ∅ a u := by
    rw [show t = (realize (model N) r).wk from (realize_wk r).symm, RTm.den_wk]
    exact hy
  have h := (act_exits hx).bind (funSupports_cont t γ id (fun _ _ => rfl))
    (Finset.disjoint_empty_left _) ht
  rwa [Finset.empty_union] at h

theorem write_free (x : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (hr : existing r)
    (ok : ∀ γ w, w ∈ P.sat γ → (model N).val x γ ∈ w.dom ∧
      Returns L γ ((realize (model N) r).den γ) (w.erase ((model N).val x γ))) :
    let s : Reg sig Γ l := .op .free x r.wk
    Der (specs N) (effects N) (.eqReg L
      (realize (model N) (.op .write (.pair x v) s.wk)) (realize (model N) s) P) := by
  let s : Reg sig Γ l := .op .free x r.wk
  have hs : existing s := ⟨⟨fun h => SEOp.noConfusion h, fun h => SEOp.noConfusion h⟩, existing_ren hr Ren.wk⟩
  refine derive ⟨⟨fun h => SEOp.noConfusion h, fun h => SEOp.noConfusion h⟩, existing_ren hs Ren.wk⟩ hs ?_
  intro γ w hw
  let a : N := (model N).val x γ
  let y : Val N := (model N).val v γ
  obtain ⟨ha, b, u, hx, hu⟩ := ok γ w hw
  have free_run (h : Heap N) (hm : a ∈ h.dom) (he : h.erase a = w.erase a) :
      (model N).M.Exits ((realize (model N) s).den γ) h ∅ b u := by
    refine then_exit (f := .free) x (b := .unit) ?_ hx
    change (mach N).step ⟨SEOp.free, a⟩ h = some {Res.mk ∅ (PUnit.unit, w.erase a)}
    rw [SSA.Std.step_free, ite_eq_left hm, he]
    rfl
  refine ⟨b, u, ?_, free_run w ha rfl, hu⟩
  refine then_exit (f := .write) (.pair x v) (b := .unit) ?_
    (free_run (w.set a y) (Finset.mem_insert_self _ _) (erase_set_eq _ _ _))
  have e : (model N).val (.pair x v) γ = (a, y) := by simp only [Model.val, a, y]
  rw [e]
  change (mach N).step ⟨SEOp.write, (a, y)⟩ w = some {Res.mk ∅ (PUnit.unit, w.set a y)}
  rw [SSA.Std.step_write, ite_eq_left ha]
  rfl

end SSA.TypedCompleteness.Existing.Proofs
