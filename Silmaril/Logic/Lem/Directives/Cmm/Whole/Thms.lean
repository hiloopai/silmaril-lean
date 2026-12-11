module

public import Silmaril.Logic.Lem.Directives.Cmm.Whole.Defs
public import Silmaril.Logic.Lem.Standard.Cmm.Thms
public import Silmaril.Logic.Lem.Standard.Denotation.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Defs
import Silmaril.Proofs.Logic.Lem.Directives.Cmm.Whole.Meaning

/-! # Interpreting the original Cmm operand at one ground use -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Cmm.Whole
open Core Elaboration Linker.Whole.Printers

/-- Cmm's HOL4 function replacements carry foreign metadata. Numeric
allocations and datatype groups still require a Standard rule. -/
theorem printerAllocations (p : Standard.Prepared .hol) :
    Reconstruction.Whole.Supplement.PreservesAllocations p.rules (Standard.Cmm.printers p) :=
  Proofs.printerAllocations p

/-- The printer extensions cannot issue the Function_extra.THE specification. -/
theorem printerDescription (p : Standard.Prepared .hol) :
    Standard.Denotation.Whole.PreservesDescription p.rules (Standard.Cmm.printers p) :=
  Proofs.printerDescription p

variable {p : Standard.Prepared .hol} {r : Rules} {inc : Component p.rules r p.types}
  {w v : World} {s : Scope} {hr : w.rules = some r} {f : Extension w v} {d : Surface.Decl} {pub : Publication}

theorem qualified_lower :
    (qualified .order).lower = Standard.Cmm.orderScheme ∧
    (qualified .prefixes).lower = ⟨1, Standard.Cmm.totalType⟩ := ⟨rfl, rfl⟩

theorem Entry.no_install (a : Entry p inc s hr f d pub) : Development.installs f = false := by
  cases a with
  | existing => rfl
  | defined _ _ _ _ _ step => cases step; rfl

/-- Both identity and definition steps preserve the entire space of
admitted primitive assignments. Neither step allocates a primitive. -/
theorem bijective {plan} (h : contract p inc f s d pub plan) (Q : Development.InstallPolicy)
    (C : Development.Contract w.frag) : Function.Bijective (Development.inclusion Q f C).reduct := by
  obtain ⟨_, _, _, _, a, _⟩ := h
  exact Development.no_install_bijective Q f C a.no_install

/-- The comparisons in Entry.defined bind the formula to the actual
symbol. Denotes.map transports this equation along the remaining link. -/
theorem defined_denotes (o : Op) (i : Inputs w.frame)
    (step : Library.Numbers.Installation.Defines o.key (i.term o) f) :
    Linker.Denotes w.frame v.frame o.key o.signature (i.term o) := by
  cases step
  exact Linker.fresh_denotes o.key o.signature (i.term o)

open Development in
/-- The Core equation survives even in other primitive interpretations.
The mathematical formula additionally needs the laws of those primitives. -/
theorem after_defined (o : Op) (i : Inputs w.frame)
    (step : Library.Numbers.Installation.Defines o.key (i.term o) f) {z} (tail : Extension v z)
    (Q : InstallPolicy) (C : Development.Contract w.frag) {N : Interpretation z.frag}
    (h : N ∈ (follow Q (f.comp tail) C).admitted) :
    letI := N.types
    ∃ c, z.lookup o.key = some ⟨o.scheme, c⟩ ∧
      N.terms _ c = (i.term o).value (N.terms.reduct (f.comp tail).hom) := by
  cases step
  exact ⟨_, Development.after_definition Q C (i.term o) tail ⟨N, h⟩⟩

open CrossTarget.Scheduled in
theorem linked {reg fs} (b : Build .hol reg w fs) {a : CrossTarget.Scheduled.Site b.world}
    (occurs : a ∈ sites b.files) (o : Op) (i : Inputs a.before.frame)
    (step : Library.Numbers.Installation.Defines o.key (i.term o) a.install.extension)
    (Q : Development.InstallPolicy) (C : Development.Contract w.frag) {N : Interpretation b.world.frag}
    (h : N ∈ (Development.follow Q b.files.extension C).admitted) :
    letI := N.types
    ∃ c, b.world.lookup o.key = some ⟨o.scheme, c⟩ ∧
      N.terms _ c = (i.term o).value (N.terms.reduct a.through.hom) := by
  obtain ⟨pre, cut⟩ := Standard.Denotation.site_cut b occurs
  rw [cut.contract] at h
  exact after_defined o i step a.suffix Q (Development.follow Q pre C) h

variable {K : Operations w.types} (σ : Fin 1 → Ty 0)

/-- A lone backend atom only has meaning if the single signature
supplies the requested operation at this instance. -/
noncomputable def printed (p : Standard.Prepared .hol) (s : Scope) (text : String) (ty : Ty 1)
    (h : Supplied K .hol σ [(text, ty)]) : @Val _ w.types (environment w.types σ) ty :=
  (request (w := w) p s text ty).value (ps := ["a"]) K σ h (fun i => i.elim0)

theorem printed_eq (text : String) (ty : Ty 1) (h : Supplied K .hol σ [(text, ty)]) :
    printed σ p s text ty h = (lookup K .hol σ text ty).get (h _ (.head _)) := rfl

/-- The defining HOL4 formulas characterize agreement, including on
infinite carriers. No comparison with Isabelle's defaults is assumed. -/
theorem set_iff (o : Op) (i : Inputs w.frame) (h : Supplied K .hol σ [(o.name, o.type)]) :
    let δ := environment w.types σ
    let native := printed σ p s o.name o.type h
    native = @Term.value _ w.types _ _ w.runtime (i.term o) δ ↔ Law i.sets.realizes δ o native := by
  have hbody := body_law i.lib i.sets i.full (environment w.types σ) o
  exact ⟨fun e => e.symm ▸ hbody, fun ok => Proofs.unique _ _ o _ _ ok hbody⟩

open Standard.Cmm in
theorem prefixes_iff (c : Prefixes w) {D : TypeModel} {lib : Library.Collections.Carriers D}
    (mem : Library.Collections.Realized .member (Library.Collections.Client.Schemas.member lib) w.frame)
    (fin : Library.Collections.Realized .finite lib.finite w.frame)
    (h : Supplied K .hol σ [(Printer.prefixes.token, plain .prefixes)])
    (b : Bool) (q : @Val _ w.types (environment w.types σ) eqDict)
    (S : Pred (environment w.types σ)) (R : Edges (environment w.types σ)) :
    let δ := environment w.types σ
    let rel := (members c.inputs.sets.realizes δ pair).symm R
    let set := (members c.inputs.sets.realizes δ elt).symm S
    let native := printed σ p s Printer.prefixes.token (plain .prefixes) h rel set
    native = c.fn.value δ b q rel set ↔ (native = true ↔ FinitePrefixes R S) :=
  Bool.eq_iff_iff.trans (iff_congr Iff.rfl (c.law _ b q S R mem fin))

open Standard.Cmm in
/-- Overloading by an invented source-typed symbol would mask the
error. A table restricted to the actual HOL4 scheme fails at bool. -/
theorem order_missing
    (typed : ∀ a, (K .hol Printer.order.token a).isSome → ∃ τ, nativeType.subst τ = a) :
    ¬ Supplied K .hol (fun _ => .bool) [(Printer.order.token, plain .order)] := by
  intro h
  obtain ⟨τ, eq⟩ := typed _ (by simpa only [lookup, Option.isSome_map] using h _ (.head _))
  exact ill_typed τ eq

end Silmaril.Logic.Lem.Directives.Cmm.Whole
