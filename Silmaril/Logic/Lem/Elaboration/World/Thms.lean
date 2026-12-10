module

public import Silmaril.Logic.Lem.Elaboration.World.Defs
import Silmaril.Proofs.Logic.Lem.Elaboration.Runtime

/-! # Preserve primitive interpretations across checked extensions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

variable {w v : World}

theorem Extension.runtimeAt_reduct {D : TypeModel} (f : Extension w v) (hd : w.types = D) :
    @Model.reduct D _ _ f.hom (v.runtimeAt (f.types_eq.trans hd)) = w.runtimeAt hd :=
  Proofs.runtimeAt f hd

/-- Prior primitives and definitions retain their designated implementation. -/
theorem Extension.runtime_reduct (f : Extension w v) :
    @Model.reduct w.types _ _ f.hom (v.runtimeAt f.types_eq) = w.runtime :=
  Proofs.runtimeAt f rfl

/-- A model change by equality also transports every saved agreement. -/
def Frame.reinterpret (f : Frame) (M : @Model f.types f.frag) (h : M = f.runtime) : Frame :=
  {f with runtime := M, bodyAt := h.symm ▸ f.bodyAt}

theorem Frame.reinterpret_eq (f : Frame) (M : @Model f.types f.frag) (h : M = f.runtime) :
    f.reinterpret M h = f := by cases h; rfl

def Extension.reductFrame (f : Extension w v) : Frame :=
  w.frame.reinterpret (@Model.reduct w.types _ _ f.hom (v.runtimeAt f.types_eq)) f.runtime_reduct

theorem Extension.reductFrame_eq (f : Extension w v) : f.reductFrame = w.frame :=
  Frame.reinterpret_eq _ _ _

theorem Primitives.agreement (p : Primitives w) (f : Extension (w.install p) v) :
    @Model.reduct w.types _ _ (Hom.right.comp f.hom) (v.runtimeAt f.types_eq) = p.reference :=
  (congrArg (@Model.reduct w.types _ _ Hom.right) f.runtime_reduct).trans p.correct

/-- Transport any known component, including an operator installed after
startup. Its reference model and designated carriers stay fixed. -/
def Extension.includes {D : TypeModel} {F : Fragment} {M : @Model D F}
    (f : Extension w v) (hd : w.types = D) (i : @Pattern.Includes D _ _ (w.runtimeAt hd) M) :
    @Pattern.Includes D _ _ (v.runtimeAt (f.types_eq.trans hd)) M :=
  includeThrough ⟨f.hom, f.runtimeAt_reduct hd⟩ i

def Primitives.includes (p : Primitives w) (f : Extension (w.install p) v) :
    @Pattern.Includes w.types _ _ (v.runtimeAt f.types_eq) p.reference :=
  letI := w.types
  ⟨Hom.right.comp f.hom, p.agreement f⟩

theorem Extension.notes_suffix {r : Rules} (f : Extension w v) (hr : w.rules = some r) :
    ∃ ns, v.notesFor (f.rules_eq.trans hr) = ns ++ w.notesFor hr :=
  Proofs.notes f hr

/-- Ordinary definitions expose their exact expansion at introduction. -/
theorem World.saves (w : World) (k : Key) (s : Scheme) (t : Body w.frag s) :
    ∃ c, (w.extend k s t).bodyAt k = some c ∧ c.expansion = ⟨s, t.map Hom.left⟩ :=
  Proofs.saves w k s t

theorem Extension.body {k : Key} (f : Extension w v) (b : SavedBody w.runtime w.lookup k)
    (h : w.bodyAt k = some b) :
    ∃ c, v.bodyAt k = some c ∧ c.expansion = b.expansion.map f.hom :=
  Proofs.body f b h

theorem World.replace_frame (w : World) (k : Key) (b : SavedBody w.runtime w.lookup k) :
    (w.replace k b).frame = w.frame := rfl

theorem World.replace_at (w : World) (k : Key) (b : SavedBody w.runtime w.lookup k) :
    (w.replace k b).inlineAt k = some b := by simp only [World.replace, dite_true]; rfl

theorem Extension.inlineAt {k : Key} (f : Extension w v) (b : SavedBody w.runtime w.lookup k)
    (h : w.inlineAt k = some b) (safe : k ∉ f.replaced) :
    ∃ c, v.inlineAt k = some c ∧ c.expansion = b.expansion.map f.hom :=
  Proofs.alternate f b h safe

theorem mapFamilies_lookup {F G} (f : Hom F G) (xs : FamilyTable F) (k : Key) :
    (mapFamilies f xs).lookup k = (xs.lookup k).map (·.map f) :=
  Proofs.family_map f xs k

theorem World.install_family (p : Primitives w) {k a} (fresh : w.familyAt k = none)
    (named : p.families.lookup k = some a) :
    (w.install p).familyAt k = some (a.map Hom.right) := by
  unfold World.familyAt at fresh
  simp [World.familyAt, World.install, World.batch, List.lookup_append, mapFamilies_lookup, fresh, named]

/-- Every previously admitted assignment remains available at its original key. -/
theorem Extension.family {k : Key} (f : Extension w v) {b : Numeric.Family w.frag}
    (h : w.familyAt k = some b) : v.familyAt k = some (b.map f.hom) :=
  Proofs.family f b h

theorem Extension.family_eval (f : Extension w v) (b : Numeric.Family w.frag)
    (ν : Numeric.Assignment b.lengths) (ok : Numeric.Satisfies b.scheme.ranges ν)
    (δ : TyEnv b.arity) :
    v.runtimeAt f.types_eq _ ((b.map f.hom).symbol ν ok) δ = w.runtime _ (b.symbol ν ok) δ :=
  @Numeric.Family.eval_map _ _ w.types b f.hom _ _ f.runtime_reduct ν ok δ

/-- A batch of ordinary names can preflight family collisions independently
of the reference and executable interpretations. -/
theorem World.batch_validFamilies {F : Fragment} (names : Key → Option (Entry F))
    (M : @Model w.types F) (generic : [TypeModel] → Model F)
    (ok : w.compatibleNames names) : (w.batch names M generic).validFamilies :=
  Proofs.batch_valid names M generic ok

theorem World.family_key (ok : w.validFamilies) {k f} (found : w.familyAt k = some f) :
    validKey k ∧ w.lookup k = none :=
  Proofs.family_key ok found

end Silmaril.Logic.Lem.Elaboration
