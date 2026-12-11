module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Under
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Models
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Linked

/-! # Claims and dictionary definitions at their lexical reducts -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
open Core Elaboration
variable {t : Surface.Target} {p : Standard.Prepared t} {v : World}

namespace Guarded
variable {C : Whole.Contract} {L : Whole.Contract.Law C}
  (x : Whole.GoalTree (alignment p L) v) (N : Interpretation v.frag)

/-- Apply the independent guarded meanings to the operations used by this claim. -/
theorem locallyRealized (M : Interpretation x.claim.origin.frag) (h : x.claim.origin.types = M.types) :
    letI := M.types
    M.terms.reduct x.claim.origin.data = Data.model → M.terms.reduct x.claim.origin.lists = Lists.model →
    x.tree.Meets (code p _ _ _) (laws p _ _ _ h M.terms) →
    x.LocallyRealized M (meaningAt p _ _ _ h M.terms) :=
  fun data lists ops => ⟨data, lists, fun δ => ⟨_, ops, realizes_model p _ _ _ h M.terms data δ⟩⟩

/-- Local laws at the original claim, even when later policy notes
or replacements select different operations. -/
theorem holds_model_iff (h : x.claim.origin.types = N.types) :
    letI := N.types
    let M := N.reduct x.claim.extension.hom
    M.terms.reduct x.claim.origin.data = Data.model → M.terms.reduct x.claim.origin.lists = Lists.model →
    x.tree.Meets (code p _ _ _) (laws p _ _ _ h M.terms) →
    (x.claim.sentence.holds N ↔ x.Holds M (meaningAt p _ _ _ h M.terms)) :=
  fun data lists ops => x.holds_iff_of_local N _ (locallyRealized x _ h data lists ops)

universe U V
/-- Modelwise satisfaction at any institution reached by a Core comorphism. -/
theorem target_model_iff {B : Silmaril.Inst.Institution.{U,V,0,0,1}}
    (c : Silmaril.Inst.Comorphism Core.institution B) (T : B.Mod (c.sig v.frag))
    (h : x.claim.origin.types = (c.mod v.frag T).types) :
    let N := c.mod v.frag T
    letI := N.types
    let M := N.reduct x.claim.extension.hom
    M.terms.reduct x.claim.origin.data = Data.model → M.terms.reduct x.claim.origin.lists = Lists.model →
    x.tree.Meets (code p _ _ _) (laws p _ _ _ h M.terms) →
    ((B.I.obj _).Sat T (c.sen _ x.claim.sentence) ↔ x.Holds M (meaningAt p _ _ _ h M.terms)) :=
  fun data lists ops => ((c.ρ.app _).sat T _).trans (holds_model_iff x _ h data lists ops)

end Guarded

open Classes.Reconstruction.Whole (Header Body)
open Standard.Denotation.Whole (qualifiedEquations)
variable {w : World} {target reg fs} {b : Build target reg w fs}
    {I : Development.InstallPolicy} {K : Development.Contract w.frag}
    {r : Rules} {inc : Component p.rules r p.types}
    (j : CrossTarget.Scheduled.Site b.world) (hj : j ∈ CrossTarget.Scheduled.sites b.files)

include hj in
/-- Both equations of the qualified installation. Admission supplies
the fresh symbol's definition. Operation laws are confined to the
recovered RHS in the preceding model, including the focused operand. -/
theorem Models.qualified {x : Header (p.classes.trans inc) j.install.extension j.scope j.decl j.pub}
    (u : Body (Classes.Reconstruction.Whole.Under.profile p inc) x) (N : (Development.linked b I K).Model)
    (h : j.before.types = N.val.types) :
    letI := N.val.types
    let M := (N.val.reduct j.through.hom).terms
    let site := Mixed.WorldAt.mk j.before x.on x.types
    M.reduct j.before.data = Data.model → M.reduct j.before.lists = Lists.model →
    u.result.tree.Meets (Under.code p inc site _ _) (Models.laws p inc site _ h M) →
    ∃ c, j.after.lookup x.key = some ⟨x.q.lower, c⟩ ∧ ∀ δ, qualifiedEquations _ _ u
      (N.val.reduct j.suffix.hom) c δ (Models.meaning p inc site j.scope.visible h M δ) :=
  fun data lists ops => Models.Proofs.qualified j hj u N _ ops _ data lists
    (Models.realizes p inc ⟨_, x.on, x.types⟩ j.scope.visible h _ data)

include hj in
/-- The exact Standard class reader uses guarded forms on its operand. -/
theorem Guarded.qualified {x : Header p.classes j.install.extension j.scope j.decl j.pub}
    (u : Body (Classes.Reconstruction.Whole.Lexical.profile p) x) (N : (Development.linked b I K).Model)
    (h : j.before.types = N.val.types) :
    letI := N.val.types
    let M := (N.val.reduct j.through.hom).terms
    M.reduct j.before.data = Data.model → M.reduct j.before.lists = Lists.model →
    u.result.tree.Meets (Guarded.code p _ _ _) (Guarded.laws p _ _ _ h M) →
    ∃ c, j.after.lookup x.key = some ⟨x.q.lower, c⟩ ∧ ∀ δ, qualifiedEquations _ _ u
      (N.val.reduct j.suffix.hom) c δ (Guarded.meaningAt p _ _ _ h M δ) :=
  fun data lists ops => Models.Proofs.qualified j hj u N _ ops _ data lists
    (Guarded.realizes_model p _ _ _ h _ data)

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
