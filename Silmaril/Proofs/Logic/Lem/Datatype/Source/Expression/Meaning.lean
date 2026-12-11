module

public import Silmaril.Logic.Lem.Datatype.Source.Expression.Lowering
import Silmaril.Proofs.Logic.Lem.Datatype.Source.Expression.Lowering
import Silmaril.Logic.Lem.Datatype.Operators.Transport

public section
namespace Silmaril.Logic.Lem.Datatype.Source.Expression.Proofs
open Core Elaboration Adapter Reconstruction.Expression

variable {P : Prepared} {w : World} (C : Runtime P w) {n : Nat} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {ns : Namespace}
    {fs : Fields} {qs : Fin n → Site ps} {r : Row P.families ps.length}
    {base : Option (Operand qs ls Γ r.layout.self)} {j : r.layout.Slot}

theorem runtime {q : Site ps} (tag : Form P.families ns ps q qs) (cs : ∀ i, (qs i).Code w.frag)
    (h : published C tag cs) : aligned C (carriers C) w.runtime tag cs := by
  let _ := w.types
  cases tag with
  | ctor b x =>
    obtain ⟨z, found, eq⟩ := h
    change w.runtime _ (b.symbol C x) = _
    rw [symbol C b x found]
    funext δ
    exact (uncurried δ _ _).injective (funext fun xs =>
      (eq δ xs).trans ((b.branch (carriers C)).law.ctor_eq anchor b.index b.tag δ xs).symm)
  | split => exact trivial
  | get r => exact (C.use (r.installed C).branch).agrees
  | record r => exact (C.use (r.installed C).branch).agrees

variable {D : TypeModel} (L : Carriers P.families D) (M : @Model D w.frag)
    (δ : TyEnv ps.length) (ρ : Core.Env δ Γ) (cs : ∀ i, (qs i).Code w.frag)

private theorem eval_read (x : Operand qs ls Γ a) :
    (x.child cs).2.eval M δ ρ = x.read (A := Site.Value δ) (fun i => (cs i).eval M δ) ρ := by
  have trans {u v : Site ps} (eq : u = v) (t : u.Code w.frag) :
      (eq ▸ t : v.Code w.frag).eval M δ = (eq ▸ t.eval M δ : v.Value δ) := by cases eq; rfl
  exact congrFun (trans x.site (cs x.index)) ρ

variable (law : M.reduct (r.layout.hom C) = (r.layout.branch L).law.model)

include law in
private theorem eval_slot (x : Slot r ns fs base j) :
    ((x.input C cs).emit (C.use _)).eval M δ ρ = x.value L δ (fun i => (cs i).eval M δ) ρ := by
  cases x with
  | write _ _ rhs => exact eval_read M δ ρ cs rhs
  | keep old =>
    exact ((r.layout.branch L).selection ⟨_, law⟩ δ ρ (old.child cs).2 j).trans
      (congrArg (fun x => (r.layout.branch L).project δ x j) (eval_read M δ ρ cs old))

theorem realizes : Realizes (X := Form P.families ns ps) M δ (code C) (aligned C L M) (meaning L δ) := by
  intro q m sites tag ts ok
  funext ρ
  cases tag with
  | ctor b x =>
    exact congrArg (fun f => cast (congrArg HOL.Pointed.carrier (b.sig.body.denote_subst b.args δ).symm)
      (f (fun i => (b.args i).denote δ))) ok
  | split => rfl
  | get r j => exact (r.layout.branch L).selection ⟨_, ok⟩ δ ρ (ts 0) j
  | record r base xs =>
    let b := r.layout.branch L
    let f : Pattern.Includes M b.law.model := ⟨_, ok⟩
    let values := fun j => ((xs.slots j).input C ts).emit (C.use _)
    change ((b.intro f).apps values).eval M δ ρ = _
    erw [Term.eval_apps, Branch.introduction]
    exact congrArg (b.build δ) (funext fun j => eval_slot C L M δ ρ ts ok (xs.slots j))

end Silmaril.Logic.Lem.Datatype.Source.Expression.Proofs
