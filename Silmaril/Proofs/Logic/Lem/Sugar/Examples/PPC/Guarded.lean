module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Defs

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Guarded.Proofs
open Core Elaboration Pattern Pattern.Partial Pattern.Partial.Linked

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F}
  (i : Image.Inputs (O := O) M) (δ : TyEnv 2) (σ : Env δ Image.scope.ctx)

theorem projection_iff (x : Val δ Image.Opt) (y : Val δ Image.B) :
    First δ σ x [Image.projection i] 0 y ↔ x = i.just.1.value M δ y := by
  constructor
  · intro h
    obtain ⟨⟨row, τ, hr, hm, eq⟩, _⟩ := First.spec δ h
    cases Option.some.inj hr
    obtain ⟨v, hv, rfl⟩ := hm
    change v = y at eq
    exact eq ▸ hv
  · intro h
    exact .hit (c := Image.projection i) (σ := σ.push y) ⟨y, h, rfl⟩

theorem guard_iff_hit :
    (Image.keep i).eval M δ σ = true ↔
      First δ σ (Image.arg.eval M δ σ) [Image.projection i] 0 ((Image.project i).eval M δ σ) := by
  have ok := accepts i.resolver i.lists i.just Image.arg i.nothing.pat
    (by simp [Pat.Linear, Constant.pat, Pat.scope]) δ σ
  constructor
  · intro g
    obtain ⟨y, hy⟩ := ok.mp g
    have hit := (projection_iff i δ σ _ y).mpr hy
    have eq : (Image.project i).eval M δ σ = y :=
      (atInput_iff i.resolver i.lists Image.arg [Image.projection i] δ σ y).mpr (.inl ⟨0, hit⟩)
    rwa [eq]
  · intro hit
    exact ok.mpr ⟨_, (projection_iff i δ σ _ _).mp hit⟩

theorem projection_run (fallback : Term F Image.scope.ctx Image.B) :
    (Pattern.compile i.resolver.data Image.arg fallback [Image.projection i]).run M δ σ =
      if (show Bool from (Image.keep i).eval M δ σ) then some ((Image.project i).eval M δ σ) else none := by
  split
  · rename_i yes
    exact (compile_iff _ δ σ _ fallback).mpr ⟨0, (guard_iff_hit i δ σ).mp yes⟩
  · rename_i no
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro y h
    obtain ⟨j, hj⟩ := (compile_iff _ δ σ _ fallback).mp h
    have eq : (Image.project i).eval M δ σ = y :=
      (atInput_iff i.resolver i.lists Image.arg [Image.projection i] δ σ y).mpr (.inl ⟨j, hj⟩)
    cases j with
    | zero => exact no ((guard_iff_hit i δ σ).mpr (eq.symm ▸ hj))
    | succ k => obtain ⟨⟨_, _, bad, _⟩, _⟩ := First.spec δ hj; cases bad

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Guarded.Proofs
