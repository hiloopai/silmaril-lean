module

public import Silmaril.Logic.Lem.Standard.Cmm.Adapter

/-! # A foreign printer that cannot be used at its declared type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm
open Core Elaboration

variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
    (b : Build t reg w fs)

structure InstalledPrinter (o : Printer) where
  scope : Scope
  decl : Surface.Decl
  site : Site scope o decl.val
  installed : Job.install scope decl o.publication ∈ b.files.jobs

def printer? (o : Printer) : Option (InstalledPrinter b o) :=
  b.files.jobs.attach.findSome? fun
    | ⟨.install s d pub, h⟩ => do
      guard (s.path == ["Cmm"])
      let site ← site? s o d.val
      if e : pub = o.publication then return ⟨s, d, site.down, e ▸ h⟩ else none
    | _ => none

abbrev OrderPrinter := InstalledPrinter b .order
abbrev orderPrinter? := printer? b .order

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

theorem Site.owner {s k d} (h : Site s k d) : s.path = ["Cmm"] := by cases h; assumption

theorem InstalledPrinter.origin {k} (o : InstalledPrinter b k) : InSources fs ["Cmm"] o.decl.val ∧ active t o.decl.val := by
  have h := b.install_origin o.installed
  exact ⟨o.site.owner ▸ h.1, h.2.1⟩

theorem Site.foreign {s k d l} (h : Site s k d) : foreignSite (.install s ⟨l, d⟩ k.publication) := by
  cases h
  rfl

theorem InstalledPrinter.retained {k} (o : InstalledPrinter b k) :
    Job.install o.scope o.decl k.publication ∈ b.files.jobs.filter foreignSite :=
  List.mem_filter.mpr ⟨o.installed, o.site.foreign⟩

end Silmaril.Logic.Lem.Standard.Cmm
