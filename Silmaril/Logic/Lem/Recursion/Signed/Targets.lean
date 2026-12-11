module

public import Silmaril.Logic.Lem.Recursion.Signed.Equations
import Silmaril.Proofs.Logic.Lem.Recursion.Signed.Targets

/-! # Target satisfaction and exact coverage on reinterpreted primitives -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Signed
open Core

variable {F : Fragment} {a i : Ty 0} (u : Body F a i)

/-- The single closed equation substitutes the named global in the entire
source body. No interpretation of its arithmetic is needed for transfer. -/
theorem targets_iff {D : TypeModel} (N : Model (F.sum (Spine.decl (type a i)))) :
    ClosedTargets (sides u) N ↔ Valid u N :=
  Proofs.targets_iff u N

theorem Declares.realizedAt {s t span ts bs p w after}
    (d : Declares t w s ⟨span, .value (.recursive ts bs)⟩ p after) : RealizedAt w s bs after := by
  obtain ⟨_, b, o, eq, _, _, h, q, ok, out⟩ := d
  have hv := (q.valid_iff ok _).mpr rfl
  exact ⟨b, o, ⟨q, h, ok⟩, by cases eq; rfl, out, hv, (targets_iff _ _).mpr hv⟩

variable (C : Development.Contract F) (M : Interpretation F)

theorem expansion (old : M ∈ C.admitted) (h : @V M.types i = Int)
    (p : Program F a) (ok : p.Validates M.terms h u) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives (solutions u))).admitted, N.reduct Hom.left = M :=
  Development.primitives_unique C _ M old
    ⟨p.table M.terms h, ⟨⟨h, p, ok⟩, (p.valid_iff ok _).mpr rfl⟩, fun v hv => (p.valid_iff ok v).mp hv.2⟩

/-- Exact for the validated contract, which can restrict old models. -/
theorem image :
    Interpretation.reduct Hom.left '' (C.extend Hom.left (Development.primitives (solutions u))).admitted =
      {N | N ∈ C.admitted ∧ ∃ (h : @V N.types i = Int) (p : Program F a), p.Validates N.terms h u} := by
  refine (Development.primitives_image C (solutions u)).trans ?_
  exact Set.ext fun N => and_congr_right fun _ =>
    ⟨fun ⟨_, h, _⟩ => h, fun ⟨h, p, ok⟩ => ⟨p.table N.terms h, ⟨h, p, ok⟩, (p.valid_iff ok _).mpr rfl⟩⟩

theorem Origin.portable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
    (o : Origin w s b) (q : Checked w o.body)
    (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (w.install (o.primitives q)) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives (solutions o.body))))).Model) :
    v.lookup (s.key (Source.name b)) = some ⟨⟨0, o.ty⟩, tail.hom _ (.inr .fresh)⟩ ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      ∃ (h : @V A.val.types o.index = Int) (p : Program w.frag o.base),
        p.Validates (N.reduct Hom.left) h o.body ∧ N.reduct Hom.right = p.table (N.reduct Hom.left) h ∧
        Valid o.body N ∧ ClosedTargets (sides o.body) N :=
  Proofs.portable o q P C tail A

end Silmaril.Logic.Lem.Recursion.Signed
