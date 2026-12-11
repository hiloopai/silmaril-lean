module

public import Silmaril.Logic.Lem.Recursion.Source.Targets.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.SourceTargets

/-! # Model construction and conservative transfer after checking source recursion -/

public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core

/-- The private simultaneous table preserves every earlier val at its
original signature, including arguments of other arities. -/
theorem Inputs.pending {w s bs env x sig ps} {h : Header w env bs ps} (ok : Inputs w s bs h)
    (found : s.pending.lookup x = some sig) : env.pending.lookup x = some sig :=
  Proofs.pending ok found

/-- Simultaneous target realization is exact on the fixed Core
interpretation, including for groups certified by hand. -/
theorem groupTargets_iff {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}
    {g : Group F S} {N : Model (F.sum S.fragment)} : GroupTargets g N ↔ g.Valid N :=
  ⟨fun h => (ToHOL.Recursive.equations_iff g _).mp h.1, Proofs.groupTargets⟩

theorem ranked_realized {s t span ts bs p w after}
    (d : Ranked.Declares t w s ⟨span, .value (.recursive ts bs)⟩ p after) :
    RankedRealizedAt w s bs after := by
  obtain ⟨_, b, o, eq, _, _, total, out⟩ := d
  have valid := @Group.extend_valid w.types _ _ _ _ o.arms.group w.runtime total
  exact ⟨b, o, total, by cases eq; rfl, out, (o.arms.valid_iff _).mp valid, groupTargets_iff.mpr valid⟩

/-- Use on the final reduct returned by `declared` or `declaredIn`.
Tail iteration has a designated completion. Its equations alone give no termination evidence. -/
theorem Declares.realizedAt {s t span ts bs p before after}
    (d : Declares t before s ⟨span, .value (.recursive ts bs)⟩ p after)
    (std : Standard before.frame) : GroupRealized s bs after ∨ Spine.RealizedAt before s bs after ∨
      Spine.Ordered.RealizedAt before s bs after ∨ RankedRealizedAt before s bs after ∨
      NatMatch.RealizedAt before s bs after ∨ Signed.RealizedAt before s bs after ∨
      Ranked.Accumulator.RealizedAt before s bs after ∨ Iteration.RealizedAt before s bs after :=
  d.imp (fun h => Proofs.groupRealized h std) fun h =>
    h.imp (fun h => Proofs.curriedRealized h std) fun h =>
      h.imp (fun h => Proofs.orderedRealized h std) fun h =>
        h.imp ranked_realized fun h => h.imp (fun x => x.realizedAt std.1) fun j =>
          j.imp Signed.Declares.realizedAt fun z => z.imp Ranked.Accumulator.Declares.realizedAt (fun x => x.realizedAt std.1)

theorem Declares.realized {s t span ts bs p before after}
    (d : Declares t before s ⟨span, .value (.recursive ts bs)⟩ p after)
    (std : Standard before.frame) : Realized s bs after :=
  (d.realizedAt std).imp_right fun h => h.imp (fun h => ⟨before, h⟩) fun k =>
    k.imp (fun h => ⟨before, h⟩) fun k =>
      k.imp (fun h => ⟨before, h⟩) fun j => j.imp (fun h => ⟨before, h⟩) fun u =>
        u.imp (fun h => ⟨before, h⟩) fun z => z.imp (fun h => ⟨before, h⟩) (fun h => ⟨before, h⟩)

/-- With the relational contract of the source group, every admitted
later model recovers the same names, bounded expansion and three
targets. `Accepted.defines` supplies the original equations for this
expansion under the stated scalar and list interpretations. -/
theorem Accepted.portable {w v : Elaboration.World} {s : Elaboration.Scope} {bs : List Binding}
    {ps} (q : Accepted w s bs ps) (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension q.world v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives (Development.solutions q.group))))).Model) :
    (∀ i, v.lookup (s.key (q.header.names.get i)) = some ((q.header.entry i).map tail.hom)) ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      N = q.expand (N.reduct Hom.left) ∧ GroupTargets q.group N :=
  Proofs.portable q P C tail A

/-- The rank certificate works in *every* old model. Adjoining
the generated equations preserves and reflects old-fragment consequence. -/
theorem Accepted.entails_iff {w s bs params} (q : Accepted w s bs params)
    (ps : Set (Sentence w.frag)) (p : Sentence w.frag) :
    (Core.plain.room w.frag).Entails ps p ↔
      (ToHOL.family.plain.room (target w.frag q.header.sig)).Entails
        (ToHOL.Recursive.equations q.group ∪ ToHOL.Recursive.old q.header.sig '' ps)
        (ToHOL.Recursive.old q.header.sig p) :=
  ToHOL.Recursive.entails_iff _ _ _ fun M _ =>
    @Accepted.total _ _ _ _ M.types q M.terms

end Silmaril.Logic.Lem.Recursion.Source
