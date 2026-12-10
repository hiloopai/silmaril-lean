module

public import Silmaril.Logic.Lem.Recursion.Source.Targets.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Source.Proofs

open Core

theorem groupTargets {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}
    {g : Group F S} {N : Model (F.sum S.fragment)} (v : g.Valid N) : GroupTargets g N :=
  ⟨(ToHOL.Recursive.equations_iff g _).mpr v, (g.isabelle_iff _).mpr v,
    fun _ _ _ _ sep inj => v.hol4_realize sep inj⟩

theorem groupRealized {s t span ts bs p before after}
    (d : GroupDeclares t before s ⟨span, .value (.recursive ts bs)⟩ p after)
    (std : Standard before) : GroupRealized s bs after := by
  obtain ⟨w, _, _, h, g, rfl, eq, _, _, _, rows, total, ha⟩ := d
  cases eq
  let _ := w.types
  have v := g.extend_valid w.runtime total
  exact ⟨w, h, g, std, rows, g.extend w.runtime total, ha, rfl, groupTargets v⟩

theorem portable {w v : Elaboration.World} {s : Elaboration.Scope} {bs : List Binding}
    (q : Accepted w s bs) (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension q.world v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives (Development.solutions q.group))))).Model) :
    (∀ i, v.lookup (s.key (q.header.names.get i)) = some ((q.header.entry i).map tail.hom)) ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      N = q.expand (N.reduct Hom.left) ∧ GroupTargets q.group N := by
  let _ := A.val.types
  let D := C.extend Hom.left (Development.primitives (Development.solutions q.group))
  have adm := ((Development.inclusion P tail D).reduct A).property
  change A.val.reduct (Development.inclusion P tail D).hom ∈ D.admitted at adm
  erw [Development.inclusion_hom P tail D] at adm
  have eq := Development.accepted_eq q C (A.val.reduct tail.hom) adm
  have same : A.val.terms.reduct tail.hom = q.expand ((A.val.terms.reduct tail.hom).reduct Hom.left) :=
    eq_of_heq (Interpretation.mk.inj eq).2
  exact ⟨fun i => tail.lookup (q.lookup i), same, same.symm ▸ groupTargets (q.expand_valid _)⟩

theorem curriedRealized {s t span ts bs p w after}
    (d : Spine.Declares t w s ⟨span, .value (.recursive ts bs)⟩ p after)
    (std : Standard w.frame) : Spine.RealizedAt w s bs after := by
  obtain ⟨_, b, o, u, eq, _, _, cert, ok, ha⟩ := d
  cases eq
  let _ := w.types
  have valid : o.arms.Valid (o.world u).runtime := (ok _ _ std.1 std.2 _).mpr rfl
  exact ⟨b, o, u, rfl, ha, o.forms u, cert, ok, (o.valid_iff _).mp valid,
    (o.arms.targets_iff w.lists (o.world u).runtime std.2).mpr valid⟩

theorem orderedRealized {s t span ts bs p w after}
    (d : Spine.Ordered.Declares t w s ⟨span, .value (.recursive ts bs)⟩ p after)
    (std : Standard w.frame) : Spine.Ordered.RealizedAt w s bs after := by
  obtain ⟨cs, ⟨_, src, o, u, eq, _, _, rfl, cert, ok, ha⟩, checked⟩ := d
  cases eq
  let _ := w.types
  let N := (w.extend (s.key (name src)) o.sig.scheme u).runtime
  have valid : o.code.arms.Valid N := (ok _ _ std.1 std.2 _).mpr rfl
  exact ⟨src, o, u, rfl, ha, checked, cert, ok, (o.code.valid_iff N std.1 std.2).mp valid,
    (o.code.arms.targets_iff w.lists N std.2).mpr valid⟩

end Silmaril.Logic.Lem.Recursion.Source.Proofs
