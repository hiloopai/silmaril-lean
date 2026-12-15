module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongPeak.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.GhostAlongHavoc

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongHavoc.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `havoc`, along frames (notes/concurrent/theorems.md (A5))

`havoc 𝓠` is `exhale 𝓠` and then `inhale 𝓠`.

* `agreeNom_havoc_exhale`: `havoc 𝓠'` before `exhale 𝓠` is absorbed by it, when `𝓠'` entails `𝓠`
  and the part has something of `𝓠'`.  The `exhale 𝓠'` gives up what `exhale 𝓠` gives up; the
  `inhale 𝓠'` and the `exhale 𝓠` after it come back to the same part (`Returns`), and beside
  the frame of the first `exhale` they have a run, because what was given up is available there
  (`FrameRun`).
* `agreeNom_havoc_absorb`, `agreeNom_havoc_idem` (`equations.md` 4.8): by `AgreeNom.bind`, with
  the `inhale 𝓠` after.

The part is asked to have something of `𝓠'`.  The proof in one frame gets this from the
validity of the left side.  Along frames the law is false without it, as `exhale-exhale` is
(`Par/GhostAlongComm.lean`): if the part has something of `𝓠` and nothing of `𝓠'`, the left
side has no step, and the right side gives up a part and then runs beside frames that the left
side cannot be beside.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X : Type u} [Nominal 𝔸 X]

/-- A step of `exhale` of a determinate family: the state before it is the state after and a
member of the family. -/
theorem exhale_step_state (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) {w w' : W} {B : Finset 𝔸} {x : El s}
    (hs : (M₀.withGhostT El).Step (Tree.op (exhA S₀ s 𝓟)) w B (Tree.ret x) w') :
    ∃ p, p ∈ 𝓟.sat x ∧ Join w' p w ∧ B = ∅ :=
  proof_exhale_step_state hW1 hd hs

/-- The step of `exhale` of a determinate family, from a state that has a member of it. -/
theorem step_exhale_of (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) {w w₀ p : W} {e : El s} (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) :
    (M₀.withGhostT El).Step (Tree.op (exhA S₀ s 𝓟)) w ∅ (Tree.ret e) w₀ :=
  proof_step_exhale_of hW1 hd hj hp

theorem supports_exhaleT {t : Srt} {𝓠 : Fam 𝔸 (El t) W} {n : Finset 𝔸} (hQ : supp 𝓠 ⊆ n) :
    Supports (↑n : Set 𝔸) (exhaleT S₀ t 𝓠) :=
  proof_supports_exhaleT hQ

theorem supports_inhaleT {t : Srt} {𝓠 : Fam 𝔸 (El t) W} {n : Finset 𝔸} (hQ : supp 𝓠 ⊆ n) :
    Supports (↑n : Set 𝔸) (inhaleT S₀ t 𝓠) :=
  proof_supports_inhaleT hQ

theorem supports_exhale_ret {t : Srt} {𝓠 : Fam 𝔸 (El t) W} {n : Finset 𝔸} (hQ : supp 𝓠 ⊆ n)
    {u : X} (hu : supp u ⊆ n) :
    Supports (↑n : Set 𝔸) (Tree.bind (exhaleT S₀ t 𝓠) fun _ =>
      (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X)) :=
  proof_supports_exhale_ret hQ hu

theorem supports_inhale_exhale_ret {t' t : Srt} {𝓠' : Fam 𝔸 (El t') W} {𝓠 : Fam 𝔸 (El t) W}
    {n : Finset 𝔸} (hQ' : supp 𝓠' ⊆ n) (hQ : supp 𝓠 ⊆ n) {u : X} (hu : supp u ⊆ n) :
    Supports (↑n : Set 𝔸) (Tree.bind (inhaleT S₀ t' 𝓠') fun _ =>
      Tree.bind (exhaleT S₀ t 𝓠) fun _ => (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X)) :=
  proof_supports_inhale_exhale_ret hQ' hQ hu

theorem supports_havoc_exhale_ret {t' t : Srt} {𝓠' : Fam 𝔸 (El t') W} {𝓠 : Fam 𝔸 (El t) W}
    {n : Finset 𝔸} (hQ' : supp 𝓠' ⊆ n) (hQ : supp 𝓠 ⊆ n) {u : X} (hu : supp u ⊆ n) :
    Supports (↑n : Set 𝔸) (Tree.bind (exhaleT S₀ t' 𝓠') fun _ =>
      Tree.bind (inhaleT S₀ t' 𝓠') fun _ =>
        Tree.bind (exhaleT S₀ t 𝓠) fun _ => (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X)) :=
  proof_supports_havoc_exhale_ret hQ' hQ hu

section Laws

/-- `havoc 𝓠'` before `exhale 𝓠` is absorbed by it, when `𝓠'` entails `𝓠`, from a part that
has something of `𝓠'`. -/
theorem agreeNom_havoc_exhale (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) {t' t : Srt} {𝓠' : Fam 𝔸 (El t') W} {𝓠 : Fam 𝔸 (El t) W}
    (hent : ∀ a p, p ∈ 𝓠'.sat a → ∃ b, p ∈ 𝓠.sat b) (hd' : 𝓠'.Determinate)
    (hd : 𝓠.Determinate) {n : Finset 𝔸} {h : W} {e : El t'} (hQ' : supp 𝓠' ⊆ n)
    (hQ : supp 𝓠 ⊆ n) (hh : supp h ⊆ n) {u : X} (hu : supp u ⊆ n)
    (hpre : h ∈ star (𝓠'.sat e) Set.univ) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (exhaleT S₀ t' 𝓠') fun _ => Tree.bind (inhaleT S₀ t' 𝓠') fun _ =>
        Tree.bind (exhaleT S₀ t 𝓠) fun _ => Tree.ret u)
      (Tree.bind (exhaleT S₀ t 𝓠) fun _ => Tree.ret u) h :=
  proof_agreeNom_havoc_exhale hI hW1 hW2 hent hd' hd hQ' hQ hh hu hpre

variable (hE : M₀.Equivariant) (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W)

include hE hI hW1 hW2

/-- `havoc-absorb` (`equations.md` 4.8), along frames: a `havoc` of a stronger family before a
`havoc` is absorbed by it, from a part that has something of the stronger family. -/
theorem agreeNom_havoc_absorb {t' t : Srt} {𝓠' : Fam 𝔸 (El t') W} {𝓠 : Fam 𝔸 (El t) W}
    (hent : ∀ a p, p ∈ 𝓠'.sat a → ∃ b, p ∈ 𝓠.sat b) (hd' : 𝓠'.Determinate)
    (hd : 𝓠.Determinate) {n : Finset 𝔸} {h : W} {e : El t'} (hQ' : supp 𝓠' ⊆ n)
    (hQ : supp 𝓠 ⊆ n) (hh : supp h ⊆ n) (hpre : h ∈ star (𝓠'.sat e) Set.univ) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (exhaleT S₀ t' 𝓠') fun _ => Tree.bind (inhaleT S₀ t' 𝓠') fun _ =>
        Tree.bind (exhaleT S₀ t 𝓠) fun _ => inhaleT S₀ t 𝓠)
      (Tree.bind (exhaleT S₀ t 𝓠) fun _ => inhaleT S₀ t 𝓠) h :=
  proof_agreeNom_havoc_absorb hE hI hW1 hW2 hent hd' hd hQ' hQ hh hpre

/-- `havoc-idem` (`equations.md` 4.8), along frames. -/
theorem agreeNom_havoc_idem {t : Srt} {𝓠 : Fam 𝔸 (El t) W} (hd : 𝓠.Determinate) {n : Finset 𝔸}
    {h : W} {e : El t} (hQ : supp 𝓠 ⊆ n) (hh : supp h ⊆ n)
    (hpre : h ∈ star (𝓠.sat e) Set.univ) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (exhaleT S₀ t 𝓠) fun _ => Tree.bind (inhaleT S₀ t 𝓠) fun _ =>
        Tree.bind (exhaleT S₀ t 𝓠) fun _ => inhaleT S₀ t 𝓠)
      (Tree.bind (exhaleT S₀ t 𝓠) fun _ => inhaleT S₀ t 𝓠) h :=
  agreeNom_havoc_absorb hE hI hW1 hW2 (fun a _ hp => ⟨a, hp⟩) hd hd hQ hQ hh hpre

end Laws

end Ghost

end Machine

end SSA
