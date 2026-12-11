module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs

/-! # Exact lowering and source interpretation of a joint Standard certificate -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
open Core Elaboration Classes.Reconstruction
variable {target : Surface.Target} {ss : Sources} (d : Standard.Linked target ss)
  {ps : List String} (ns : Namespace)

theorem includesInline (p : Standard.Prepared target) : (Directives.Linker.rules target).Included p.rules := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> intros <;> right <;> right <;> right <;> left <;> right <;> assumption

theorem licensed : Licensed d.development.world ns (code d ps ns) (ready d ps ns) :=
  let hr := d.development.files.extension.rules_eq
  Licensed.sum
    (Licensed.sum
      (Licensed.sum (Classes.Reconstruction.licensed d.prepared.classes hr rfl)
        (Indexed.licensed d.prepared.classes hr rfl))
      (Literals.licensed hr (d.prepared.scalarPart d.prepared.expressionPart).rules d.prepared.classes rfl))
    (Licensed.sum
      (Licensed.sum (Inline.licensed (includesInline d.prepared) hr) (Mixed.licensed (Mixed.standard d) ns))
      (Licensed.sum (Datatype.Source.Expression.licensed (datatypes d))
        (Sugar.Source.Meaning.standard_licensed d.prepared (.refl _) d.development.world hr ns ps (kit d))))

abbrev runtime := d.development.world.runtimeAt d.development.files.extension.types_eq

noncomputable def meaning (δ : TyEnv ps.length) : Handler (forms d ps ns) (@Site.Value ps d.prepared.types δ) :=
  let hd := d.development.files.extension.types_eq
  Handler.sum
    (Handler.sum
      (Handler.sum (Classes.Reconstruction.meaning (runtime d) δ) (Indexed.meaning (runtime d) δ))
      (Mixed.onTypes d.prepared.scalars.eq_types (Literals.meaning (d.development.world.runtimeAt (scalarTypes d)) δ)))
    (Handler.sum
      (Handler.sum (Inline.meaning (runtime d) δ) (Mixed.meaning (Mixed.standard d) ns δ))
      (Handler.sum (Mixed.onTypes hd (Datatype.Source.Expression.meaning (Datatype.Source.Expression.carriers (datatypes d)) δ))
        (Sugar.Source.Meaning.valueAt (config d ps ns) hd δ)))

theorem constructors :
    letI := d.prepared.types
    (runtime d).reduct d.development.world.data = Data.model ∧
    (runtime d).reduct d.development.world.lists = Lists.model :=
  Mixed.constructorsAt _ d.development.files.extension.types_eq d.development.files.extension.rules_eq

/-- All profiles share the exact runtime. No law of a foreign
replacement and no equivalence of selected dictionaries is assumed. -/
theorem realizes (δ : TyEnv ps.length) :
    letI := d.prepared.types
    Realizes (runtime d) δ (code d ps ns) (ready d ps ns) (meaning d ns δ) :=
  letI := d.prepared.types
  let hd := d.development.files.extension.types_eq
  let data := (constructors d).1
  Realizes.sum
    (Realizes.sum
      (Realizes.sum (Classes.Reconstruction.realizes (runtime d) δ data) (Indexed.realizes (runtime d) δ data))
      (Mixed.realizes_onTypes (scalarTypes d) hd
        (Literals.realizes (by rw [d.development.files.extension.rules_eq]; rfl) δ)))
    (Realizes.sum
      (Realizes.sum (Inline.realizesAt hd δ) (Mixed.realizes (Mixed.standard d) ns δ))
      (Realizes.sum (Mixed.realizes_onTypes rfl hd (Datatype.Source.Expression.realizes_runtime (datatypes d) δ))
        (Sugar.Source.Meaning.realizesAt (config d ps ns) hd δ)))

variable {d ns} {ls : List String} {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {e : Surface.ExprNode}
  {t : Term d.development.world.frag Γ a}

theorem eval (u : Result d.development.world ns (code d ps ns) (ready d ps ns) ls Γ e t)
    (δ : TyEnv ps.length) :
    letI := d.prepared.types
    t.eval (runtime d) δ = u.tree.denote (runtime d) δ (meaning d ns δ) :=
  u.eval (constructors d).1 (constructors d).2 (realizes d ns δ)

variable {path : Key} {sig : Elaboration.Signature}

noncomputable def denote (u : Certificate d path sig) (δ : TyEnv sig.params.length) :
    @Val _ d.prepared.types δ sig.result :=
  letI := d.prepared.types
  u.result.tree.denote (runtime d) δ (meaning d u.ns δ) (fun j => j.elim0)

theorem lowers (u : Certificate d path sig) :
    Lowers d.development.world u.ns sig.params [] Fin.elim0 u.rhs.val sig.result (u.value.saved u.available).erase :=
  u.result.lowers (licensed d u.ns)

theorem denotes (u : Certificate d path sig) (δ : TyEnv sig.params.length) :
    u.value.apply δ = denote u δ :=
  u.denotes δ (meaning d u.ns δ) (constructors d).1 (constructors d).2 (realizes d u.ns δ)

theorem hol4 (u : Certificate d path sig) (V : HOL4.FromLem.Family.Vocabulary sig.params.length)
    (stem : String) (δ : TyEnv sig.params.length) :
    u.value.readHOL4 u.available V stem δ = denote u δ :=
  (u.value.readHOL4_eq u.available V stem δ).trans (denotes u δ)

theorem isabelle (u : Certificate d path sig) (δ : TyEnv sig.params.length) :
    u.value.readIsabelle u.available δ = denote u δ :=
  (u.value.readIsabelle_eq u.available δ).trans (denotes u δ)

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
