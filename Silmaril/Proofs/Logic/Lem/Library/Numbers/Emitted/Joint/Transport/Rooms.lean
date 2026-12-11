module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Transport.Thms
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Reducts

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol.Proofs

public theorem common_iff (P : HOL4.Signature O) :
    (∃ T, signature ≤ T ∧ P ≤ T) ↔
      ∀ q s t, signature.lookup q = some s → P.lookup q = some t → s = t := by
  let f : Bool → HOL4.Signature O := fun b => cond b P signature
  have e := Standard.VerifiedTargets.Emitted.Joint.hol4_signature_iff (S := f)
  constructor
  · rintro ⟨T,h,k⟩
    exact e.mp ⟨T,fun b => by cases b <;> assumption⟩ false true
  · intro agree
    obtain ⟨T,h⟩ := e.mpr (by
      intro i j q s t a b
      cases i <;> cases j
      · exact Option.some.inj (a.symm.trans b)
      · exact agree q s t a b
      · exact (agree q t s b a).symm
      · exact Option.some.inj (a.symm.trans b))
    exact ⟨T,h false,h true⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol.Proofs
