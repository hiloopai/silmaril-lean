module

public import Silmaril.SSA.Krishnaswami.Seg.Quot.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Quot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Quot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u v w

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸]

variable (M : ElgotMonad.{a, u, v} 𝔸) (C : M.Congr) {X Y Z : Type u} [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M C}

theorem qlift_spec {f : X → M.QT C Y} {g : X → M.T Y} (h : M.QLift C f g) :
    M.QLift C f (M.qlift C f) :=
  proof_qlift_spec h

theorem qbind_mk (m : M.T X) {f : X → M.QT C Y} {g : X → M.T Y} (h : M.QLift C f g) :
    M.qbind C (M.qmk C m) f = M.qmk C (M.bind m g) :=
  proof_qbind_mk m h

theorem qdagger_mk {f : X → M.QT C (Y ⊕ X)} {g : X → M.T (Y ⊕ X)} (h : M.QLift C f g) (x : X) :
    M.qdagger C f x = M.qmk C (M.dagger g x) := by
  have hl := qlift_spec h
  refine qmk_eq.2 (C.dagger hl.1 h.1 (fun x => qmk_eq.1 ?_) x)
  rw [hl.2 x, h.2 x]

theorem qlift_ret : M.QLift C (M.qret C : X → M.QT C X) M.ret := ⟨M.adm_ret, fun _ => rfl⟩

theorem qlift_elim {f : X → M.QT C Z} {g : Y → M.QT C Z} {f' : X → M.T Z} {g' : Y → M.T Z}
    (hf : M.QLift C f f') (hg : M.QLift C g g') : M.QLift C (Sum.elim f g) (Sum.elim f' g') :=
  proof_qlift_elim hf hg

theorem qlift_comp {f : Y → M.QT C Z} {f' : Y → M.T Z} {t : X → Y} (hf : M.QLift C f f')
    (ht : FsFun 𝔸 t) : M.QLift C (fun x => f (t x)) fun x => f' (t x) :=
  ⟨M.adm_comp hf.1 ht, fun x => hf.2 (t x)⟩

theorem qlift_bind {f : X → M.QT C Y} {g : X → Y → M.QT C Z} {f' : X → M.T Y}
    {g' : X × Y → M.T Z} (hf : M.QLift C f f') (hg : M.QLift C (fun p : X × Y => g p.1 p.2) g') :
    M.QLift C (fun x => M.qbind C (f x) (g x)) fun x => M.bind (f' x) fun y => g' (x, y) :=
  proof_qlift_bind hf hg

theorem qlift_bind' {f : X → M.QT C Y} {g : Y → M.QT C Z} {f' : X → M.T Y} {g' : Y → M.T Z}
    (hf : M.QLift C f f') (hg : M.QLift C g g') :
    M.QLift C (fun x => M.qbind C (f x) g) fun x => M.bind (f' x) g' :=
  qlift_bind (g := fun _ => g) hf (qlift_comp hg FsFun.snd)

theorem qlift_dagger {f : X → M.QT C (Y ⊕ X)} {f' : X → M.T (Y ⊕ X)} (hf : M.QLift C f f') :
    M.QLift C (M.qdagger C f) (M.dagger f') :=
  ⟨M.adm_dagger hf.1, fun x => (qdagger_mk hf x).symm⟩

end ElgotMonad

end SSA
