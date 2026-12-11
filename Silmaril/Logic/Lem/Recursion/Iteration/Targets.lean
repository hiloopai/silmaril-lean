module

public import Silmaril.Logic.Lem.Recursion.Iteration.Equations
public import Silmaril.Logic.Lem.Recursion.Iteration.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Iteration.Targets

/-! # Source equations, all total expansions and target satisfaction -/

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
open Core
variable {I : TypeModel} {F : Fragment} {n : Nat} {d a : Ty n} {k : Kind}

theorem Arms.targets_iff (e : Arms F d a k) (g : Hom Data.fragment F)
    (N : Model (F.sum (Spine.decl (.arr d (k.type a)))))
    (std : N.reduct (g.comp Hom.left) = Data.model) :
    ClosedTargets (e.sides g) N ↔ e.Valid N :=
  Proofs.targets_iff e g N std

theorem Kernel.bounded_iff (p : Kernel F d a) (M : Model F) (e : Arms F d a .bounded)
    (ok : e.Validates M p) (v : Model (Spine.decl (.arr d (countdown a)))) :
    e.Valid (M.sum v) ↔ v = p.table M (k := .bounded) () :=
  Proofs.bounded_iff p M e ok v

theorem Kernel.unbounded_iff (p : Kernel F d a) (M : Model F) (e : Arms F d a .unbounded)
    (ok : e.Validates M p) (v : Model (Spine.decl (.arr d (iter a)))) :
    e.Valid (M.sum v) ↔ ∀ δ dm f, (p.loop M δ dm f).Solves (v _ .fresh δ dm f) :=
  Proofs.unbounded_iff p M e ok v

theorem Declares.realizedAt {s t span ts bs pub w after}
    (h : Declares t w s ⟨span, .value (.recursive ts bs)⟩ pub after)
    (std : @Model.reduct w.types _ _ w.data w.runtime = @Data.model w.types) :
    RealizedAt w s bs after :=
  Proofs.realized h std

theorem Origin.portable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
    (o : Origin w s b) (p : Kernel w.frag o.slot.dict o.state) (q : o.kind.Supply)
    (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (w.install (o.primitives p q)) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives o.arms.solutions)))).Model)
    (data : @Model.reduct A.val.types _ _ v.data A.val.terms = @Data.model A.val.types) :
    v.lookup (s.key (Source.name b)) = some ⟨⟨o.ps.length, o.slot.type⟩, tail.hom _ (.inr .fresh)⟩ ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      o.arms.Valid N ∧ ClosedTargets (o.arms.sides w.data) N :=
  Proofs.portable o p q P C tail A data

/-- Every old model with standard data admits an expansion. Uniformity
of the tail fallback suffices even when some instances diverge. -/
theorem Arms.covered (e : Arms F d a k) (p : Kernel F d a) (g : Hom Data.fragment F)
    (ok : Certified g e p) (q : k.Supply) (C : Development.Contract F) (M : Interpretation F)
    (hm : M ∈ C.admitted) (data : @Model.reduct M.types _ _ g M.terms = @Data.model M.types) :
    M ∈ Interpretation.reduct Hom.left '' (C.extend Hom.left (Development.primitives e.solutions)).admitted := by
  let _ := M.types
  rw [Development.primitives_image]
  exact ⟨hm, p.table M.terms q, p.valid M.terms e q (ok.validates _ data)⟩

end Silmaril.Logic.Lem.Recursion.Iteration
