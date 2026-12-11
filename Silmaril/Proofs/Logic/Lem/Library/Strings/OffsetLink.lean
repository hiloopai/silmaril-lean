module

public import Silmaril.Logic.Lem.Library.Strings.Offset.Defs
import all Silmaril.Logic.Lem.Library.Strings.Offset.Defs

/-! # Standard continuation over the original List imports -/

namespace Silmaril.Logic.Lem.Library.Strings.Offset.Proofs
open Core Shallow Elaboration Recursion.Spine Lists

set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] Index.project Index.origin Index.linked checked symbol

variable (isa : Bool) (b : Index.IndexBody isa)

private theorem proceed {r : Rules} {D prev} (hooks : Hooks (some r) D)
    (p : DevelopmentWith r D prev) {w reg}
    (ext : Extension (World.start r D) w) (hw : p.world = w) (hr : p.exports = reg)
    (v : r.validTypes) (t : r.target = .hol ∨ r.target = .isabelle)
    (fs : List Surface.File) (next : Build r.target reg w fs)
    (valid : validateAgainst reg fs = .ok ())
    (built : buildWith r.target reg w (Hooks.forward (w := World.start r D) hooks ext) fs.length fs = .ok next) :
    ∃ ok : (Elaboration.linkAfter hooks p fs).toOption.isSome,
      let endState := (Shallow.success (Elaboration.linkAfter hooks p fs) ok).val
      endState.world = next.world ∧ endState.exports = next.exports := by
  subst w; subst reg
  have eq : Elaboration.linkAfter hooks p fs = .ok (p.append next) := by
    unfold Elaboration.linkAfter
    rw [v, ite_eq_right (by decide : (!true) ≠ true), ite_eq_left (by rcases t with t | t <;> rw [t]), valid]
    change (buildWith r.target p.exports p.world (Hooks.forward (w := World.start r D) hooks ext) fs.length fs).bind _ = _
    rw [built]; rfl
  have ok : (Elaboration.linkAfter hooks p fs).toOption.isSome := by rw [eq]; rfl
  refine ⟨ok, ?_⟩
  rw [Except.ok.inj ((Shallow.success _ ok).property.symm.trans eq)]
  exact ⟨rfl, rfl⟩

private abbrev plan := (Index.project isa).prepared
private def ext := (Index.project isa).development.files.extension.comp (Index.finalExtension isa b)
private theorem target : (plan isa).rules.target = Extra.Literal.target isa := by cases isa <;> lem_rfl
private theorem valid : (plan isa).rules.validTypes := by cases isa <;> lem_rfl
private theorem inputs : validateAgainst (Index.linked isa b).val.exports files.val = .ok () := by
  cases isa <;> lem_rfl
private theorem success :
    buildWith (plan isa).rules.target (Index.linked isa b).val.exports (Index.finalWorld isa b)
      (Hooks.forward (w := World.start (plan isa).rules (plan isa).types) (plan isa).hooks (ext isa b))
      files.val.length files.val = .ok (checked isa b).val := by
  exact (checked isa b).property

attribute [local irreducible] Index.body Index.files Index.arms files
private theorem step {prev} (p : DevelopmentWith (plan isa).rules (plan isa).types prev)
    (hw : p.world = Index.finalWorld isa b)
    (he : p.exports = (Index.linked isa b).val.exports) :
    ∃ ok : (Elaboration.linkAfter (plan isa).hooks p files.val).toOption.isSome,
      let endState := (Shallow.success (Elaboration.linkAfter (plan isa).hooks p files.val) ok).val
      endState.world = (checked isa b).val.world ∧ endState.exports = (checked isa b).val.exports := by
  have t : (plan isa).rules.target = .hol ∨ (plan isa).rules.target = .isabelle := by
    rw [target]; cases isa <;> simp [Extra.Literal.target]
  exact proceed (plan isa).hooks p (ext isa b) hw he (valid isa) t
    files.val (checked isa b).val (inputs isa b) (success isa b)

private theorem close {t prev src} (p : Standard.Linked t prev) (f : Parsed src) (w : World) (e : Registry)
    (h : ∃ k : (Elaboration.linkAfter p.prepared.hooks p.development f.val).toOption.isSome,
      let endState := (Shallow.success (Elaboration.linkAfter p.prepared.hooks p.development f.val) k).val
      endState.world = w ∧ endState.exports = e) :
    ∃ k : (Elaboration.linkAfter p.prepared.hooks p.development f.val).toOption.isSome,
      let q := f.resume p k
      Standard.linkAfter p src = .ok q ∧ q.development.world = w ∧ q.development.exports = e := by
  obtain ⟨k, result⟩ := h
  exact ⟨k, f.resume_ok p k, result⟩

public theorem linked_ok : ∃ (q : Compiled (Index.arms isa))
    (ok : (Elaboration.linkAfter (Index.project isa).prepared.hooks (Index.project isa).development Index.files.val).toOption.isSome),
    let d := Index.files.resume (Index.project isa) ok
    Standard.linkAfter (Index.project isa) _ = .ok d ∧
    ∃ k : (Elaboration.linkAfter d.prepared.hooks d.development files.val).toOption.isSome,
      let e := files.resume d k
      Standard.linkAfter d _ = .ok e ∧
        e.development.world = (checked isa (Index.body isa q)).val.world ∧
        e.development.exports = (checked isa (Index.body isa q)).val.exports := by
  obtain ⟨q, ok, h, hw, he⟩ := Index.linked_ok isa
  let p := Index.files.resume (Index.project isa) ok
  let u := Index.body isa q
  refine ⟨q, ok, h, ?_⟩
  exact close p files (checked isa u).val.world (checked isa u).val.exports (step isa u p.development hw he)

end
end Silmaril.Logic.Lem.Library.Strings.Offset.Proofs
