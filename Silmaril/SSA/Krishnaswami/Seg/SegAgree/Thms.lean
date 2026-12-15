module

public import Silmaril.SSA.Krishnaswami.Seg.SegAgree.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.SegAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Seg

section

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A B₀ C₀ : Type*} [Nominal 𝔸 A]
  [Nominal 𝔸 B₀] [Nominal 𝔸 C₀]

/-- An outcome of a run, with a state that has none of the names bound, under the names
bound and the names `N`. -/
theorem mk_exit_congr {B B' N F : Finset 𝔸} {x x' : A} {h h' : B₀} {z : C₀}
    (he : Res.mk B (x, h) = Res.mk B' (x', h')) (hB : Disjoint B F) (hB' : Disjoint B' F)
    (hN : N ⊆ F) (hz : supp z ⊆ F) :
    Res.mk (B ∪ N) (x, (h, z)) = Res.mk (B' ∪ N) (x', (h', z)) :=
  proof_mk_exit_congr he hB hB' hN hz

/-- A class of a covered state is not one of a state at which a run diverges. -/
theorem mk_inl_ne_inr {N N' : Finset 𝔸} {x : A} {y : B₀} :
    Res.mk N (Sum.inl x : A ⊕ B₀) ≠ Res.mk N' (Sum.inr y) :=
  proof_mk_inl_ne_inr

end

end Seg

/-! ## From the runs to the segments -/

section Forward

universe u

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

omit [NomSepAlg 𝔸 W] in
/-- The class of a state that two runs come to, under the names that the environment made in
each. -/
theorem mk_state_congr {D N N' : Finset 𝔸} {q q' : E.FsQ} (hG : G ∪ supp q ⊆ D)
    (hN : Disjoint N D) (hN' : Disjoint N' D) (hq : supp q' ⊆ G ∪ supp q ∪ N)
    (hq' : supp q' ⊆ G ∪ supp q ∪ N') (z : E.FsQ ⊕ E.FsQ) (hz : supp (𝔸 := 𝔸) z = supp q') :
    Res.mk N z = Res.mk N' z :=
  proof_mk_state_congr hG hN hN' hq hq' z hz

/-- **Part E, from the runs to the segments.**  If `c ⊑_∥ c'` on `{h}` then, at each
environment with names and each state whose frame fits `h`, what the runs of `c` show is below
what the runs of `c'` show. -/
theorem RefNom.le (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Finset 𝔸} {c c' : FsTree 𝔸 S X} {h : W} (hr : M.RefNom s c.1 c'.1 h)
    (hN : E.Named G) (q : E.FsQ) (hfit : E.Fits h q.1) :
    Seg.Obs.Le (M.segFam E G c (h, q)) (M.segFam E G c' (h, q)) :=
  RefNom.proof_le hE hI hW hr hN q hfit

/-- **Part E, from the runs to the segments.**  If `c ≈_∥ c'` on `{h}` then, at each
environment with names and each state whose frame fits `h`, the runs of `c` and of `c'` show the
same. -/
theorem AgreeNom.segFam_eq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Finset 𝔸} {c c' : FsTree 𝔸 S X} {h : W} (ha : M.AgreeNom s c.1 c'.1 h)
    (hN : E.Named G) (q : E.FsQ) (hfit : E.Fits h q.1) :
    M.segFam E G c (h, q) = M.segFam E G c' (h, q) :=
  AgreeNom.proof_segFam_eq hE hI hW ha hN q hfit

end Machine

end Forward

section Backward

universe a v

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{max a v}} {W : Type (max a v)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Env

omit [Infinite 𝔸] in
/-- An environment with names, with the names made, is an environment with names. -/
theorem Named.names {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    E.names.Named G :=
  Named.proof_names hN

end Env

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type (max a v)} [Nominal 𝔸 X] {E : Env 𝔸 W}

/-- A run beside `E` is a run beside `E.names`; the names made are added. -/
theorem AExits.to_names {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q') :
    ∀ K : Finset 𝔸, M.AExits E.names D c h (E.withNames q K) B N x h' (E.withNames q' (K ∪ N)) :=
  AExits.proof_to_names e

/-- A run beside `E.names` is a run beside `E`; its state at the end has the names made. -/
theorem AExits.of_names {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.names.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.names D c h s B N x h' s') :
    M.AExits E D c h (s : E.Q × Finset 𝔸).1 B N x h' (s' : E.Q × Finset 𝔸).1 ∧
      (s' : E.Q × Finset 𝔸).2 = (s : E.Q × Finset 𝔸).2 ∪ N :=
  AExits.proof_of_names e

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **Part E, from the segments to the runs.**  If at each environment with names and each state
whose frame fits `h` what the runs of `c` show is below what the runs of `c'` show, then
`c ⊑_∥ c'` on `{h}`, when `s` has the names of the two trees and of `h`. -/
theorem refNom_of_le (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Finset 𝔸} {c c' : FsTree 𝔸 S X} {h : W} (hc : supp c ⊆ s) (hc' : supp c' ⊆ s)
    (hh : supp h ⊆ s)
    (H : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
      ∀ q : E.FsQ, E.Fits h q.1 →
        Seg.Obs.Le (M.segFam E G c (h, q)) (M.segFam E G c' (h, q))) :
    M.RefNom s c.1 c'.1 h :=
  proof_refNom_of_le hE hI hW hc hc' hh H

/-- **Part E.**  `c ⊑_∥ c'` on `{h}` is the order of the segments, at each environment with
names and each state whose frame fits `h`. -/
theorem refNom_iff_le (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Finset 𝔸} {c c' : FsTree 𝔸 S X} {h : W} (hc : supp c ⊆ s) (hc' : supp c' ⊆ s)
    (hh : supp h ⊆ s) :
    M.RefNom s c.1 c'.1 h ↔
      ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
        ∀ q : E.FsQ, E.Fits h q.1 →
          Seg.Obs.Le (M.segFam E G c (h, q)) (M.segFam E G c' (h, q)) :=
  ⟨fun hr _ _ _ hN q hfit => hr.le hE hI hW hN q hfit, refNom_of_le hE hI hW hc hc' hh⟩

/-- **Part E.**  `c ≈_∥ c'` on `{h}` is equality of the segments, at each environment with
names and each state whose frame fits `h`. -/
theorem agreeNom_iff_segFam (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Finset 𝔸} {c c' : FsTree 𝔸 S X} {h : W} (hc : supp c ⊆ s) (hc' : supp c' ⊆ s)
    (hh : supp h ⊆ s) :
    M.AgreeNom s c.1 c'.1 h ↔
      ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
        ∀ q : E.FsQ, E.Fits h q.1 → M.segFam E G c (h, q) = M.segFam E G c' (h, q) :=
  proof_agreeNom_iff_segFam hE hI hW hc hc' hh

/-- **Part E**, for two trees that `s` supports. -/
theorem agreeNom_iff_segFam_of_supports (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {s : Finset 𝔸} {t t' : Tree S.R X} {h : W}
    (ht : Supports (↑s : Set 𝔸) t) (ht' : Supports (↑s : Set 𝔸) t') (hh : supp h ⊆ s) :
    M.AgreeNom s t t' h ↔
      ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
        ∀ q : E.FsQ, E.Fits h q.1 →
          M.segFam E G (⟨t, s, ht⟩ : FsTree 𝔸 S X) (h, q) =
            M.segFam E G (⟨t', s, ht'⟩ : FsTree 𝔸 S X) (h, q) :=
  agreeNom_iff_segFam hE hI hW (c := ⟨t, s, ht⟩) (c' := ⟨t', s, ht'⟩)
    (supp_subset fun π hπ => Subtype.ext (ht π hπ))
    (supp_subset fun π hπ => Subtype.ext (ht' π hπ)) hh

end Machine

end Backward

end SSA
