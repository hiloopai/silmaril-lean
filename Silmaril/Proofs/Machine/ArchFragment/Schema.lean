module

public import Silmaril.Machine.ArchFragment.Schema.Defs

/-!
# Proofs: typed schemas and the published footprint and renaming frames

Restated in `Silmaril/Machine/ArchFragment/Schema/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.ArchFragment

open Silmaril.Machine Silmaril.Machine.RegisterLayout Silmaril.Machine.ArchFragment

theorem isoFrame_symm_comp {A B : Type} (e : A ≃ B) :
    (isoFrame e.symm).comp (isoFrame e) = RegisterFrame.id B := by
  ext x y
  · show e (e.symm x) = x
    simp
  · show e (e.symm y) = y
    simp

theorem isoFrame_put {A B : Type} (e : A ≃ B) (x : A) (y : B) : (isoFrame e).put x y = e.symm y :=
  rfl

variable (S : Schema)

theorem frame_comp_localEquiv (p : S.Key → Bool) :
    (Footprint.frame S.V (S.fp p)).comp (isoFrame (S.localEquiv p)) =
      (isoFrame S.fileEquiv).comp (RegisterFrame.subset S.Val fun k => p k = true) := by
  ext x t r
  · rfl
  · show (Footprint.frame S.V (S.fp p)).put x ((S.localEquiv p).symm t) r =
      S.fileEquiv.symm ((RegisterFrame.subset S.Val fun k => p k = true).put (S.fileEquiv x) t) r
    by_cases h : p r.1 = true
    · rw [Footprint.frame_put_of_mem _ _ _ (S.mem_fp.2 h)]
      show _ = cast _ _
      rw [RegisterFrame.subset_put_of_mem (P := fun k => p k = true) (regs := S.fileEquiv x)
        (x := t) (h := h)]
      rfl
    · rw [Footprint.frame_put_of_not_mem _ _ _ (fun hm => h (S.mem_fp.1 hm))]
      show _ = cast _ _
      rw [RegisterFrame.subset_put_of_not_mem (P := fun k => p k = true) (regs := S.fileEquiv x)
        (x := t) (h := h)]
      exact ((cast_cast _ _ _).trans (cast_eq _ _)).symm

theorem frame_incl (p : S.Key → Bool) :
    (RegisterLayout.frame S.V (S.incl p)).comp (isoFrame (S.subEquiv p)) =
      (Footprint.frame S.V (S.fp p)).comp (isoFrame (S.localEquiv p)) := by
  ext x t r
  · show cast _ (cast _ _) = cast _ _
    rw [cast_cast]
    rfl
  · show (RegisterLayout.frame S.V (S.incl p)).put x ((S.subEquiv p).symm t) r =
      (Footprint.frame S.V (S.fp p)).put x ((S.localEquiv p).symm t) r
    by_cases h : p r.1 = true
    · rw [Footprint.frame_put_of_mem _ _ _ (S.mem_fp.2 h)]
      refine (RegisterLayout.frame_put_image (V := S.V) (S.incl p) x ((S.subEquiv p).symm t)
        ⟨r.1, S.mem_sub.2 h⟩).trans ?_
      show cast _ (cast _ _) = cast _ _
      rw [cast_cast]
    · rw [Footprint.frame_put_of_not_mem _ _ _ (fun hm => h (S.mem_fp.1 hm))]
      refine RegisterLayout.frame_put_of_not_image _ _ _ ?_
      rintro ⟨r₀, hr₀⟩
      have : r₀.1 = r.1 := congrArg Subtype.val hr₀
      exact h (this ▸ S.mem_sub.1 r₀.2)
