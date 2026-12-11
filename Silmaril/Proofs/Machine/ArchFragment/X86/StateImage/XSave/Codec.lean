module

public import Silmaril.Machine.ArchFragment.X86.StateImage.XSave.Codec
import Silmaril.Machine.ArchFragment.X86.StateImage.Thms

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.StateImage.XSave
open Silmaril.Machine.ArchFragment.X86.StateImage
open Silmaril.Machine.ArchFragment.X86.StateImage.XSave

theorem inspect_encode {p : Profile} (s : Snapshot p) :
    inspect? p s.raw.encode = some s := by
  cases s with
  | mk l planned x valid =>
    unfold inspect?
    split
    · simp_all
    · rename_i l' h
      have : l' = l := Option.some.inj (h.symm.trans planned)
      subst l'
      simp [decode_encode, valid]

theorem encode_inspect {p : Profile} {bs : List UInt8} {s : Snapshot p}
    (h : inspect? p bs = some s) : s.raw.encode = bs := by
  unfold inspect? at h
  split at h
  · contradiction
  · rename_i l hp
    cases hx : decode? l bs with
    | none => simp [hx] at h
    | some x =>
      have e := encode_decode l bs
      rw [hx] at e
      simp only [hx, bind, Option.bind] at h
      split at h
      · cases Option.some.inj h
        split at e
        · exact Option.some.inj e
        · contradiction
      · contradiction

end Silmaril.Proofs.Machine.ArchFragment.X86.StateImage.XSave
