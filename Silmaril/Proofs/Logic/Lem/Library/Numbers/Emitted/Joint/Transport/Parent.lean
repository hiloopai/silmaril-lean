module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Transport.Defs
import Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Thms

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol.Proofs
open Core

private theorem same {m n : Meaning} {r s} (x : Declaration r s)
    (e : Cartesian.valueOf m x.const = Cartesian.valueOf n x.const) : x.Law m ↔ x.Law n := by
  unfold Declaration.Law Declaration.term
  erw [Cartesian.closed_cast_eq (m := m) (n := n) (.const x.const x.visible) x.type e]; rfl

public theorem extend_iff (rs : List (Ref F 0)) (m : Meaning) (P : HOL4.Signature O)
    (known : ∀ r ∈ rs, (value? false (name r) r.type).isSome) :
    (∃ n, (kernel n).restrict P = (kernel m).restrict P ∧ Aligned n rs) ↔ Compatible rs P m := by
  classical
  constructor
  · rintro ⟨n,e,h⟩ r hr s a vis
    exact (a.equations_iff _).mpr ((same a (Cartesian.value_parent e vis)).mp (h r hr s a))
  · intro h
    obtain ⟨n,hn⟩ := Hol.models
    refine ⟨Cartesian.keep P m n,Cartesian.restrict_keep P m n,fun r hr s a => ?_⟩
    by_cases vis : a.const.visible P
    · exact (same a (Cartesian.value_parent (Cartesian.restrict_keep P m n) vis)).mpr
        ((a.equations_iff _).mp (h r hr s a vis))
    · exact (same a (Cartesian.value_other P m n vis)).mpr (hn r (known r hr) s a)

variable {cs : List Certified} {x : Raw .negative} {y : Raw .reduced} {m : Meaning}

public theorem known : ∀ r ∈ used cs x y, (value? false (name r) r.type).isSome := by
  intro r hr
  simp only [used,List.mem_append,List.mem_flatMap] at hr
  rcases hr with (hx | hy) | ⟨z,_,hz⟩
  · exact (Row.exact x.term.decoded).2 _ hx
  · exact (Row.exact y.term.decoded).2 _ hy
  · exact (Row.exact z.read.decoded).2 _ hz

public theorem satisfiedOn_iff : SatisfiedOn cs x y m ↔ Aligned m (used cs x y) := by
  refine ⟨And.left,fun h => ⟨h,?_,?_,?_⟩⟩
  · exact x.distinguished (fun r hr => h r (by simp only [used,List.mem_append,hr,true_or]))
  · exact y.distinguished (fun r hr => h r (by simp only [used,List.mem_append,hr,or_true,true_or]))
  · intro z hz
    exact (z.read.iff (fun r hr => h r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,hz,hr⟩)))).mpr z.observed

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol.Proofs
