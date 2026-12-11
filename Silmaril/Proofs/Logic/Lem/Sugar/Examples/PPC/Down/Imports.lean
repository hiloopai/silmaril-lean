module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Defs
public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Thms
public import Silmaril.Proofs.Logic.Lem.Sugar.Examples.PPC.Down.Image

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
open Core Elaboration Library.Collections
variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {fs : List Surface.File} {b : DevelopmentWith r p.types fs}
  (v : Dependencies p inc b) (lib : Client.Schemas.Imports p b)

include lib

private theorem imported {o : Op} (c : Installed p b o) (ne : o ≠ .ordered) :
    ∃ f, p.collections o = some f ∧ ∀ δ, c.ref.apply δ = @lift p.types o f δ := by
  obtain ⟨f, eq, ok⟩ := lib o ne c.job
  exact ⟨f, eq, c.meaning ok⟩

variable (δ : TyEnv 1) (d : Bool)

theorem member_eq : v.member.ref.apply δ d = (p.carriers.executable t none .member).get rfl δ := by
  obtain ⟨f, eq, ok⟩ := imported lib v.member (by decide)
  have h : (p.carriers.executable t none .member).get rfl = f := Option.some.inj eq
  erw [ok, ← h]; rfl

theorem union_eq : v.un.ref.apply δ d = (p.carriers.executable t none .union).get rfl δ := by
  obtain ⟨f, eq, ok⟩ := imported lib v.un (by decide)
  have h : (p.carriers.executable t none .union).get rfl = f := Option.some.inj eq
  erw [ok, ← h]; rfl

theorem size_eq :
    ∃ off, p.collections?.bind (fun m => m.off p.types .size) = some off ∧
      ∀ δ d, v.size.ref.apply δ d = p.carriers.size off δ := by
  obtain ⟨f, eq, ok⟩ := imported lib v.size (by decide)
  cases hm : p.collections? with
  | none => rw [p.collections_none hm] at eq; cases eq
  | some m =>
    rw [p.collections_eq hm] at eq
    change (m.off p.types .size).map p.carriers.size = some f at eq
    obtain ⟨off, hoff, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨off, hoff, fun δ d => congrFun (ok δ) d⟩

theorem subset_eq : v.subset.ref.apply δ d = p.carriers.subset δ := by
  obtain ⟨f, eq, ok⟩ := imported lib v.sub (by decide)
  cases hm : p.collections? with
  | none => rw [p.collections_none hm] at eq; cases eq
  | some m =>
    rw [p.collections_eq hm] at eq
    have h : p.carriers.subset = f := Option.some.inj eq
    let _ := p.types
    erw [v.subset.value]
    change (inst v.sub.ref.symbol).eval (model p b) δ ((Recursion.emptyEnv δ).push (a := .bool) d) d = _
    erw [inst_eval v.sub.ref.symbol δ]
    exact (congrFun (ok δ) d).trans (congrFun h.symm δ)

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
