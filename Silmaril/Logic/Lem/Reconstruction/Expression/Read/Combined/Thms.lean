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

theorem includesInlineWith (p : Standard.Prepared target) {r : Rules} (inc : Component p.rules r p.types) :
    (Directives.Linker.rules target).Included r := by
  obtain ⟨a, b, c, e⟩ := includesInline p
  obtain ⟨x, y, z, w⟩ := inc.rules
  exact ⟨a.trans x, by intros; apply y; apply b; assumption,
    by intros; apply z; apply c; assumption, by intros; apply w; apply e; assumption⟩

namespace Under
variable (p : Standard.Prepared target) {r : Rules} (inc : Component p.rules r p.types)
  (site : Mixed.WorldAt r p.types) (ns : Namespace)

theorem licensed : Licensed site.world ns (code p inc site ps ns) (ready p inc site ps ns) :=
  let hr := site.rules_eq
  Licensed.sum
    (Licensed.sum
      (Licensed.sum (Classes.Reconstruction.licensed (p.classes.trans inc) hr rfl)
        (Indexed.licensed (p.classes.trans inc) hr rfl))
      (Literals.licensed hr ((p.scalarPart p.expressionPart).trans inc).rules (p.classes.trans inc) rfl))
    (Licensed.sum
      (Licensed.sum (Inline.licensed (includesInlineWith p inc) hr) (Mixed.licensed (Mixed.standardWith p inc site) ns))
      (Licensed.sum (Datatype.Source.Expression.licensed (datatypes p inc site))
        (Sugar.Source.Meaning.standard_licensed p inc site.world hr ns ps (kit p inc site))))

abbrev runtime := site.world.runtimeAt site.types_eq

noncomputable def meaning (δ : TyEnv ps.length) : Handler (forms p inc site ps ns) (@Site.Value ps p.types δ) :=
  let hd := site.types_eq
  Handler.sum
    (Handler.sum
      (Handler.sum (Classes.Reconstruction.meaning (runtime p site) δ) (Indexed.meaning (runtime p site) δ))
      (Mixed.onTypes p.scalars.eq_types (Literals.meaning (site.world.runtimeAt (scalarTypes p site)) δ)))
    (Handler.sum
      (Handler.sum (Inline.meaning (runtime p site) δ) (Mixed.meaning (Mixed.standardWith p inc site) ns δ))
      (Handler.sum (Mixed.onTypes hd (Datatype.Source.Expression.meaning (Datatype.Source.Expression.carriers (datatypes p inc site)) δ))
        (Sugar.Source.Meaning.valueAt (config p inc site ps ns) hd δ)))

theorem constructors :
    letI := p.types
    (runtime p site).reduct site.world.data = Data.model ∧
    (runtime p site).reduct site.world.lists = Lists.model :=
  Mixed.constructorsAt _ site.types_eq site.rules_eq

/-- All profiles share the exact runtime. No law of a foreign
replacement and no equivalence of selected dictionaries is assumed. -/
theorem realizes (δ : TyEnv ps.length) :
    letI := p.types
    Realizes (runtime p site) δ (code p inc site ps ns) (ready p inc site ps ns) (meaning p inc site ns δ) :=
  letI := p.types
  let hd := site.types_eq
  let data := (constructors p site).1
  Realizes.sum
    (Realizes.sum
      (Realizes.sum (Classes.Reconstruction.realizes (runtime p site) δ data) (Indexed.realizes (runtime p site) δ data))
      (Mixed.realizes_onTypes (scalarTypes p site) hd
        (Literals.realizes (by rw [site.rules_eq]; rfl) δ)))
    (Realizes.sum
      (Realizes.sum (Inline.realizesAt hd δ) (Mixed.realizes (Mixed.standardWith p inc site) ns δ))
      (Realizes.sum (Mixed.realizes_onTypes rfl hd (Datatype.Source.Expression.realizes_runtime (datatypes p inc site) δ))
        (Sugar.Source.Meaning.realizesAt (config p inc site ps ns) hd δ)))

end Under

namespace At
variable (p : Standard.Prepared target) (site : Mixed.WorldAt p.rules p.types) (ns : Namespace)
abbrev runtime := Under.runtime p site

noncomputable abbrev meaning (δ : TyEnv ps.length) : Handler (forms p site ps ns) (@Site.Value ps p.types δ) :=
  Under.meaning p (.refl _) site ns δ

theorem licensed : Licensed site.world ns (code p site ps ns) (ready p site ps ns) :=
  Under.licensed p (.refl _) site ns

theorem constructors :
    letI := p.types
    (runtime p site).reduct site.world.data = Data.model ∧
    (runtime p site).reduct site.world.lists = Lists.model :=
  Under.constructors p site

theorem realizes (δ : TyEnv ps.length) :
    letI := p.types
    Realizes (runtime p site) δ (code p site ps ns) (ready p site ps ns) (meaning p site ns δ) :=
  Under.realizes p (.refl _) site ns δ

end At

theorem licensed : Licensed d.development.world ns (code d ps ns) (ready d ps ns) :=
  At.licensed d.prepared (finalWorld d) ns

abbrev runtime := At.runtime d.prepared (finalWorld d)

noncomputable abbrev meaning (δ : TyEnv ps.length) : Handler (forms d ps ns) (@Site.Value ps d.prepared.types δ) :=
  At.meaning d.prepared (finalWorld d) ns δ

theorem constructors :
    letI := d.prepared.types
    (runtime d).reduct d.development.world.data = Data.model ∧
    (runtime d).reduct d.development.world.lists = Lists.model :=
  At.constructors d.prepared (finalWorld d)

theorem realizes (δ : TyEnv ps.length) :
    letI := d.prepared.types
    Realizes (runtime d) δ (code d ps ns) (ready d ps ns) (meaning d ns δ) :=
  At.realizes d.prepared (finalWorld d) ns δ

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
