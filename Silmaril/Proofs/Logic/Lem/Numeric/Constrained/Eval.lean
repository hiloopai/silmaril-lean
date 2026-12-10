module

public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Import

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Proofs
open Core (Val TyEnv Env TypeModel)
variable {n : Nat} {T : TypeModel} {F : Core.Fragment} {s : Source.Signature}

private theorem cast_apply {D : TypeModel} (δ : TyEnv n) {a b a' b' : Core.Ty n}
    (h : a = a') (k : b = b') (f : Val δ (.arr a b)) (x : Val δ a') :
    (show Val δ (.arr a' b') from congrArg₂ Core.Ty.arr h k ▸ f) x = k ▸ f (h.symm ▸ x) := by
  cases h; cases k; rfl

theorem eval_abstract (M : @Core.Model (Vector.types T) F) (ν : Assignment s.params.sizes.length)
    (ok : Satisfies s.scheme.ranges ν) (δ : TyEnv s.params.types.length)
    (ls : Source.Locals s) (ρ : @Env _ _ (Vector.types T) δ (Source.ctx ls ν))
    (a : s.params.Ty) (ps : Needs s) (body : Expr F s.scheme.ranges (Source.ctx (locals ls ps)) a)
    (ds : @Arguments (Vector.types T) _ δ ps) :
    letI := Vector.types T
    Core.Curried.uncurry δ (fun i => (ps.get i).goal.dict) (a.erase ν)
      (erase_arrows ps a ν ▸ (abstract ls a ps body).eval M ν ok δ ρ) ds =
      body.eval M ν ok δ (supply ν δ ls ρ ps ds) := by
  let _ := Vector.types T
  induction ps generalizing ls with
  | nil => rfl
  | cons p ps ih =>
    have h := cast_apply δ (erase_rigid p.goal.dict ν) (erase_arrows ps a ν)
      ((abstract ls a (p :: ps) body).eval M ν ok δ ρ) (ds 0)
    let go := fun v => Core.Curried.uncurry δ (fun i => (ps.get i).goal.dict) (a.erase ν) v (fun i => ds i.succ)
    let x := (erase_rigid p.goal.dict ν).symm ▸ (show Val δ p.goal.dict from ds 0)
    exact (congrArg go h).trans (ih (slot p :: ls) (ρ.push x) body (fun i => ds i.succ))

private theorem cast_symbol {D : TypeModel} (M : @Core.Model D F) {a b : Core.Ty n}
    (h : a = b) (c : F.Const ⟨n, a⟩) (δ : TyEnv n) :
    M ⟨n, b⟩ (congrArg (Core.Scheme.mk n) h ▸ c) δ = (h ▸ M _ c δ : Val δ b) := by
  cases h; rfl

variable {w v : Elaboration.World} {i : Site w} {scope : Elaboration.Scope} {x : String} {rhs : Surface.Expr}

theorem eval_body {b : Body i scope x rhs} {hd : w.types = Vector.types T} {hv : v.types = Vector.types T}
    (m : Realization (w.runtimeAt hd) b.sig.lower.scheme b.term (v.runtimeAt hv))
    (ν : Assignment b.sig.plain.params.sizes.length) (ok : Satisfies b.sig.plain.scheme.ranges ν)
    (δ : TyEnv b.sig.plain.params.types.length) (ds : @Arguments (Vector.types T) _ δ b.sig.needs) :
    letI := Vector.types T
    let q := b.sig.instanceAt ν
    Core.Curried.uncurry δ (q.domains Core.Ty.param) q.plain.body
      (v.runtimeAt hv _ (symbol b.sig m.hom ν ok) δ) ds =
        b.checked.term.eval (w.runtimeAt hd) ν ok δ (supply ν δ [] (fun j => j.elim0) b.sig.needs ds) := by
  let _ := Vector.types T
  let a := b.sig.plain.scheme.body
  have eq := cast_symbol (v.runtimeAt hv) (erase_arrows b.sig.needs a ν) (m.family.symbol ν ok) δ
  let transfer : Val δ ((arrows b.sig.needs a).erase ν) →
      Val δ (Core.Ty.arrows (fun j => (b.sig.needs.get j).goal.dict) (a.erase ν)) :=
    fun x => erase_arrows b.sig.needs a ν ▸ x
  have body := eq.trans (congrArg transfer (m.eval ν ok δ))
  let go := fun f => Core.Curried.uncurry δ (fun j => (b.sig.needs.get j).goal.dict) (a.erase ν) f ds
  exact (congrArg go body).trans (eval_abstract (w.runtimeAt hd) ν ok δ [] (fun j => j.elim0) a b.sig.needs b.checked.term ds)

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Proofs
