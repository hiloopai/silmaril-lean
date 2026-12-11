module

public import Silmaril.Logic.Lem.Library.Lists.Fold.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
import Silmaril.Proofs.Logic.Lem.Library.Lists.Fold

/-! # Discharging the typed fold equations at every instantiation -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Fold.Matches
open Core Recursion.Spine
variable {F : Fragment} {I : TypeModel} {n : Nat} {d : Fold} {a b : Ty n}
    {e : Arms F a (d.ty a b)} {q : Compiled e}

theorem valid (h : d.Matches q) (M : Model F) : e.Valid (M.sum (d.model a b)) :=
  Proofs.valid h M

/-- The original compiled body computes the indicated fold. The right
fold is the existing primitive in Lem argument order. -/
theorem body (h : d.Matches q) (M : Model F) (data : Hom Data.fragment F)
    (lists : Hom Core.Lists.fragment F) (hd : M.reduct data = Data.model)
    (hl : M.reduct lists = Core.Lists.model) (δ : TyEnv n) :
    (q.body data lists).value M δ = expected a b δ d :=
  congrFun (congrFun (congrFun
    ((q.implements data lists _ M hd hl _).mp (h.valid M)).symm _) .fresh) δ

/-- The translated equations characterize the entire polymorphic family
in the existing HOL, Isabelle and HOL4 model comparison. -/
theorem targets_iff (h : d.Matches q) (M : Model F) (lists : Hom Core.Lists.fragment F)
    (hl : M.reduct lists = Core.Lists.model) (v : Model (decl (d.ty a b))) :
    e.Targets lists (M.sum v) ↔ v = d.model a b := by
  rw [e.targets_iff lists (M.sum v) hl]
  exact ⟨fun hv => (q.unique _ hv).trans (q.unique _ (h.valid M)).symm, fun eq => eq.symm ▸ h.valid M⟩

/-- Apply the certificate at a definition extension, even after further imports. -/
theorem after {w v : Elaboration.World} {k : Elaboration.Key} {arms : Arms w.frag a (d.ty a b)}
    {compiled : Compiled arms} (h : d.Matches compiled) (on : w.rules.isSome)
    (f : Elaboration.Extension
      (w.extend k ⟨n, d.ty a b⟩ (compiled.body w.data w.lists)) v) (δ : TyEnv n) :
    v.runtimeAt f.types_eq _ (f.hom _ (.inr .fresh)) δ = @expected w.types n a b δ d := by
  exact (congrFun (congrFun (congrFun f.runtime_reduct _) (.inr .fresh)) δ).trans
    (h.body w.runtime w.data w.lists (w.dataLaw on) (w.listsLaw on) δ)

end Silmaril.Logic.Lem.Library.Lists.Fold.Matches
