module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Thms
import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure

open Silmaril.Isotope.BrookesLetParIter.Divergence
open Lowered.MutuallySimulates (refl)
open Silmaril.Semantics.Brookes.Divergence

variable {A B : Type}

theorem bind_after_return {p : Lowered A} {a : A}
    (h : p.MutuallySimulates (.returning a)) (next : A → Lowered B) :
    (p.bind next).MutuallySimulates (next a) :=
  (h.bind (fun a => refl (next a))).trans
    (Machine.compare_returning_bind a (fun a => (next a).machine) (fun a => (next a).entry))

theorem pure_pair {p : Lowered A} {q : Lowered B} {a : A} {b : B}
    (hp : p.MutuallySimulates (.returning a)) (hq : q.MutuallySimulates (.returning b)) :
    (p.parallel q).MutuallySimulates
      (p.bind fun c => q.bind fun d => .returning (c, d)) := by
  have paired : ((Lowered.returning a).parallel (.returning b)).MutuallySimulates
      (.returning (a, b)) :=
    Machine.compare_return_controls
      (p := ((Lowered.returning a).parallel (.returning b)).machine)
      (q := (Lowered.returning (a, b)).machine) rfl rfl
  exact ((hp.parallel hq).trans paired).trans
    ((bind_after_return hp _).trans (bind_after_return hq _)).symm

theorem par_case_left {scrutinee : Lowered A} {selected : A} (branch : A → Lowered B)
    {C : Type} (peer : Lowered C)
    (h : scrutinee.MutuallySimulates (.returning selected)) :
    ((scrutinee.bind branch).parallel peer).MutuallySimulates
      (scrutinee.bind fun a => (branch a).parallel peer) :=
  ((bind_after_return h branch).parallel (refl peer)).trans
    (bind_after_return h (fun a => (branch a).parallel peer)).symm

theorem par_case_right {scrutinee : Lowered A} {selected : A} (branch : A → Lowered B)
    {C : Type} (peer : Lowered C)
    (h : scrutinee.MutuallySimulates (.returning selected)) :
    (peer.parallel (scrutinee.bind branch)).MutuallySimulates
      (scrutinee.bind fun a => peer.parallel (branch a)) :=
  ((refl peer).parallel (bind_after_return h branch)).trans
    (bind_after_return h (fun a => peer.parallel (branch a))).symm

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure
