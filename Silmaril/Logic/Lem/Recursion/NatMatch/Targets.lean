module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Equations
import Silmaril.Proofs.Logic.Lem.Recursion.NatMatch.Targets

/-! # Source equations, target satisfaction and coverage on changed imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core

variable {F : Fragment} {k : Kind} (e : Arms F k) (g : Hom Data.fragment F)

/-- Only the numeral and successor constructors are used to reconstruct
the left sides. No arithmetic laws or termination assumption occur here. -/
theorem Arms.targets_iff {I : TypeModel} (N : Model (F.sum (Spine.decl k.type)))
    (std : N.reduct (g.comp Hom.left) = Data.model) : e.Targets g N ↔ e.Valid N :=
  Proofs.targets_iff e g N std

theorem Declares.realizedAt {s t span ts bs p w after}
    (d : Declares t w s ⟨span, .value (.recursive ts bs)⟩ p after)
    (std : @Model.reduct w.types _ _ w.data w.runtime = @Data.model w.types) :
    RealizedAt w s bs after := by
  let _ := w.types
  obtain ⟨_, b, o, eq, _, _, q, ok, out⟩ := d
  exact ⟨b, o, q, by cases eq; rfl, out, ok, q.solves ok,
    (o.arms.targets_iff w.data (w.runtime.sum (q.table w.runtime)) std).mpr (q.solves ok)⟩

variable (C : Development.Contract F) (M : Interpretation F)

theorem Arms.expansion (old : M ∈ C.admitted) (q : Program F k) (ok : q.Validates M.terms e) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives e.solutions)).admitted, N.reduct Hom.left = M :=
  Development.primitives_unique C _ M old
    ⟨q.table M.terms, ⟨⟨q, ok⟩, q.solves ok⟩, fun v hv => (q.valid_iff ok v).mp hv.2⟩

/-- Exact for this contract. Failure to validate a program does not
exclude solutions of a weaker, equations-only theory. -/
theorem Arms.image :
    Interpretation.reduct Hom.left '' (C.extend Hom.left (Development.primitives e.solutions)).admitted =
      {N | N ∈ C.admitted ∧ ∃ q : Program F k, q.Validates N.terms e} := by
  refine (Development.primitives_image C e.solutions).trans ?_
  exact Set.ext fun N => and_congr_right fun _ =>
    ⟨fun ⟨_, h, _⟩ => h, fun ⟨p, h⟩ => ⟨p.table N.terms, ⟨p, h⟩, p.solves h⟩⟩

/-- Follow the checked name through later installations. Only models
admitted by the explicit contract are covered. -/
theorem Origin.portable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
    (o : Origin w s b) (q : Program w.frag o.kind)
    (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (w.install (o.primitives q)) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives o.arms.solutions)))).Model)
    (data : @Model.reduct A.val.types _ _ v.data A.val.terms = @Data.model A.val.types) :
    v.lookup (s.key (Source.name b)) = some ⟨⟨1, o.kind.type⟩, tail.hom _ (.inr .fresh)⟩ ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      ∃ u : Program w.frag o.kind, N.reduct Hom.right = u.table (N.reduct Hom.left) ∧
        o.arms.Valid N ∧ o.arms.Targets w.data N :=
  Proofs.portable o q P C tail A data

end Silmaril.Logic.Lem.Recursion.NatMatch
