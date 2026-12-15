module

public import Silmaril.SSA.Krishnaswami.Seg.Quot.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Quot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u v w

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸]

variable (M : ElgotMonad.{a, u, v} 𝔸) (C : M.Congr) {X Y Z : Type u} [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M C}

theorem proof_qlift_spec {f : X → M.QT C Y} {g : X → M.T Y} (h : M.QLift C f g) :
    M.QLift C f (M.qlift C f) := by
  have h' : ∃ g, M.QLift C f g := ⟨g, h⟩
  have e : M.qlift C f = Classical.choose h' := by
    unfold qlift
    exact dite_eq_left_of_eq_true (eq_true h')
  rw [e]
  exact Classical.choose_spec h'

theorem proof_qbind_mk (m : M.T X) {f : X → M.QT C Y} {g : X → M.T Y} (h : M.QLift C f g) :
    M.qbind C (M.qmk C m) f = M.qmk C (M.bind m g) := by
  have hl := proof_qlift_spec h
  refine qmk_eq.2 (C.bind hl.1 h.1 (qmk_eq.1 (qmk_out _)) fun x => qmk_eq.1 ?_)
  rw [hl.2 x, h.2 x]

theorem proof_qlift_elim {f : X → M.QT C Z} {g : Y → M.QT C Z} {f' : X → M.T Z} {g' : Y → M.T Z}
    (hf : M.QLift C f f') (hg : M.QLift C g g') : M.QLift C (Sum.elim f g) (Sum.elim f' g') :=
  ⟨M.adm_elim hf.1 hg.1, fun e => by
    cases e with
    | inl x => exact hf.2 x
    | inr y => exact hg.2 y⟩

theorem proof_qlift_bind {f : X → M.QT C Y} {g : X → Y → M.QT C Z} {f' : X → M.T Y}
    {g' : X × Y → M.T Z} (hf : M.QLift C f f') (hg : M.QLift C (fun p : X × Y => g p.1 p.2) g') :
    M.QLift C (fun x => M.qbind C (f x) (g x)) fun x => M.bind (f' x) fun y => g' (x, y) := by
  refine ⟨M.adm_bind (g := fun x y => g' (x, y)) hf.1 hg.1, fun x => ?_⟩
  show M.qmk C (M.bind (f' x) fun y => g' (x, y)) = M.qbind C (f x) (g x)
  rw [← hf.2 x]
  exact (proof_qbind_mk (f' x) ⟨M.adm_comp hg.1 ((FsFun.const x).prodMk FsFun.id),
    fun y => hg.2 (x, y)⟩).symm

end ElgotMonad

end SSA
