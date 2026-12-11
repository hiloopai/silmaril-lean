module

public import Silmaril.Logic.Lem.Standard.Cmm.Adapter

/-! # A foreign printer that cannot be used at its declared type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm
open Core Elaboration

variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
    (b : Build t reg w fs)

structure OrderPrinter where
  scope : Scope
  decl : Surface.Decl
  site : Site scope decl.val
  installed : Job.install scope decl publication ∈ b.files.jobs

def orderPrinter? : Option (OrderPrinter b) :=
  b.files.jobs.attach.findSome? fun
    | ⟨.install s d pub, h⟩ => do
      guard (s.path == ["Cmm"])
      let site ← site? s d.val
      if e : pub = publication then return ⟨s, d, site.down, e ▸ h⟩ else none
    | _ => none

/-- A necessary typing obligation for using this raw backend head
at all ground instances of the explicit source arguments. -/
def OrderPrinterTypeChecks : Prop :=
  OrderPrinter b → ∀ σ : Fin 1 → Ty 0, ∃ τ : Fin 1 → Ty 0, nativeType.subst τ = sourceType.subst σ

/-- Even a fresh native type variable cannot make the set of Boolean
pairs expected by HOL4 match the caller's first argument. -/
theorem ill_typed (τ : Fin 1 → Ty 0) :
    nativeType.subst τ ≠ sourceType.subst (fun _ => .bool) := by
  intro h
  have e := (Ty.named.inj (Ty.arr.inj h).1).2.2
  cases show (τ 0).prod (τ 0) = Ty.bool from congrFun (eq_of_heq e) 0

variable {b}

theorem OrderPrinter.blocks (o : OrderPrinter b) : ¬ OrderPrinterTypeChecks b := by
  intro h
  obtain ⟨τ, eq⟩ := h o (fun _ => .bool)
  exact ill_typed τ eq

theorem Site.owner {s d} (h : Site s d) : s.path = ["Cmm"] := by cases h; assumption

theorem OrderPrinter.origin (o : OrderPrinter b) : InSources fs ["Cmm"] o.decl.val ∧ active t o.decl.val := by
  have h := b.install_origin o.installed
  exact ⟨o.site.owner ▸ h.1, h.2.1⟩

theorem Site.foreign {s d l} (h : Site s d) : foreignSite (.install s ⟨l, d⟩ publication) := by
  cases h
  rfl

theorem OrderPrinter.retained (o : OrderPrinter b) :
    Job.install o.scope o.decl publication ∈ b.files.jobs.filter foreignSite :=
  List.mem_filter.mpr ⟨o.installed, o.site.foreign⟩

end Silmaril.Logic.Lem.Standard.Cmm
