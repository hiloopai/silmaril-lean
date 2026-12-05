module

public import Silmaril.Process.LPS.LoaderMm.Defs
import Silmaril.Process.LPS.MonadIff

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Process.LPS.LoaderMm

open Silmaril.Process.LPS
open Sys

theorem mmap_conservative (a n p f d off : Word) (i : SyscallInput) (m : Model)
    (e : SyscallEffect) (m' : Model) (events : List Event)
    (modeled : mmapSpec a n p f d off i m (.ok e m' events)) (o : Outcome SyscallEffect) :
    mmapLoaderSpec a n p f d off i m o ↔ mmapSpec a n p f d off i m o := by
  unfold mmapLoaderSpec
  split
  · rfl
  · rename_i h
    simp only [Bool.not_eq_true, mmapReferenceRequest, Bool.or_eq_false_iff]
      at h
    obtain ⟨aligned, anon⟩ := h
    have aligned' : mmapOffAlignedB off = true := by cases ha : mmapOffAlignedB off <;> simp_all
    cases ha : mmapAnonB f
    · simp [mmapSpec, aligned', ha, Sys.unmodeled] at modeled
    · simp only [ha, Bool.true_and, Bool.or_eq_false_iff] at anon
      obtain ⟨⟨⟨⟨⟨⟨nil, rw⟩, none⟩, fixnone⟩, fixrw⟩, nrnone⟩, nrrw⟩ := anon
      simp [mmapSpec, aligned', ha, nil, rw, none, fixnone, fixrw, nrnone, nrrw, Sys.unmodeled]
        at modeled

theorem mprotect_conservative (a n p : Word) (i : SyscallInput) (m : Model)
    (e : SyscallEffect) (m' : Model) (events : List Event)
    (modeled : mprotectSpec a n p i m (.ok e m' events)) (o : Outcome SyscallEffect) :
    mprotectLoaderSpec a n p i m o ↔ mprotectSpec a n p i m o := by
  unfold mprotectLoaderSpec
  split
  · rfl
  · rename_i h
    have h' : mprotectReferenceRequest m a n p = false := by
      cases hh : mprotectReferenceRequest m a n p <;> simp_all
    unfold mprotectReferenceRequest at h'
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h'
    obtain ⟨⟨⟨⟨grow, align⟩, zero⟩, nowrap⟩, domain⟩ := h'
    have align' : (!((uns a % pageSize) == 0)) = false := align
    simp only [mprotectSpec, grow, align', zero, nowrap, ite_false, Bool.false_eq_true] at modeled
    split at modeled
    · rename_i prot
      simp only [bind_getModel_iff] at modeled
      simp only [prot, Bool.true_and] at domain
      cases maps : mapContains m.vmmaps.maps a (zw (pageRoundUp (uns n)))
      · simp [maps, Sys.unmodeled] at modeled
      · simp only [maps, Bool.true_and, Bool.or_eq_false_iff] at domain
        simp [maps, domain.1, domain.2, Sys.unmodeled] at modeled
    · cases modeled

private theorem normalized_has_slash (p : Fs.Path) (h : normalizedAbsolutePath p = true) :
    pathHasSlash p = true ∧ Fs.pathEqb p [] = false := by
  cases p with
  | nil => simp [normalizedAbsolutePath] at h
  | cons b bs =>
    simp only [normalizedAbsolutePath, Bool.and_eq_true] at h
    have head : b = Fs.slashByte := beq_iff_eq.mp h.1
    subst b
    simp [pathHasSlash, Fs.pathEqb, slashByte_eq_fs]

theorem openat_conservative (d a f : Word) (i : SyscallInput) (m : Model)
    (e : SyscallEffect) (m' : Model) (events : List Event)
    (modeled : openatSpec d a f i m (.ok e m' events)) (o : Outcome SyscallEffect) :
    openatStoreSpec d a f i m o ↔ openatSpec d a f i m o := by
  unfold openatStoreSpec
  split
  · rfl
  · rename_i p hp
    unfold openatStorePath at hp
    split at hp <;> try contradiction
    rename_i path hread
    split at hp <;> try contradiction
    rename_i h
    cases hp
    simp only [Bool.and_eq_true] at h
    have ref : referenceAbsolutePath p = false := by
      cases hr : referenceAbsolutePath p <;> simp_all
    simp only [referenceAbsolutePath, Bool.or_eq_false_iff, Option.isSome_eq_false_iff] at ref
    obtain ⟨⟨⟨localtime, devnull⟩, urandom⟩, tmp⟩ := ref
    have tmp' : tmpName p = none := by cases ht : tmpName p <;> simp_all
    have ⟨slash, nonempty⟩ := normalized_has_slash _ h.1.2
    simp only [openatSpec, bind_input_iff, recordCopyins, Sys.bind] at modeled
    obtain ⟨ef, md, prev, post, initial, rest, evs⟩ := modeled
    simp only [openatCoreSpec, bind_input_iff, bind_getModel_iff] at initial
    split at initial
    · cases initial
    · simp only [openatBodySpec, hread, nonempty, Bool.false_eq_true, ite_false] at initial
      split at initial
      · cases initial
      · simp [openatResolvedSpec, openatSepSpec, slash, localtime, devnull, urandom, tmp',
          Sys.unmodeled] at initial

end Silmaril.Proofs.Process.LPS.LoaderMm
