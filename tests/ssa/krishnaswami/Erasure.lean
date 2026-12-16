module

import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRTEq.Thms
import Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Thms
import Silmaril.SSA.KrishnaswamiErasure.RA.Atomic.StageRel.Thms

/-! Clients of Neel Krishnaswami's run comparisons and the atomic stage safety relation. -/

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

section Runs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- A fixed postcondition does not depend on the finite name set chosen at the exit. -/
example (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (r : Part 𝔸 W Fml), r ∈ sem φ → π • r ∈ sem (π • φ))
    (hnb : ∀ a w, M.step a w ≠ some ∅) (hQ : Monotone Q) (hSp : Monotone Sp)
    (h : M.TEqRev sem Q Sp D c c' p) (A : Set (X × Part 𝔸 W Fml)) :
    Pool.ValidRuns M sem (fun _ => A) Sp D c p ↔ Pool.ValidRuns M sem (fun _ => A) Sp D c' p :=
  (h.equivR hW hM hE hI hsem hnb hQ hSp).validRuns_iff hW (fun _ _ _ _ _ _ hx => hx)

end Runs

namespace Designated.Ref

open SSA.Ref SSA.Designated.SC

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {D : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 D W} (T : ThrModel I.toInterpretation N)

/-- Returning at the empty lockset can satisfy a post with lock 0, but cannot satisfy both. -/
example (hW : NomSepAlg.W1 𝔸 W) {l : S.LTy} (x : I.lab l) :
    let q : LPart 𝔸 W T.Fml := (emp, Obs.obs 0 ∅)
    let q' : LPart 𝔸 W T.Fml := (emp, Obs.obs 0 {0})
    ValidP (T := T) (fun _ => {q'}) (supp x) (Tree.ret x) q ∧
      ¬ ValidP (T := T) (fun _ => {q'} ∩ {q}) (supp x) (Tree.ret x) q :=
  ⟨validP_ret_lockset (Finset.Subset.refl _) 0 ∅ {0},
    not_validP_ret_lockset hW (by simp)⟩

example {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem) :
    raPart R.groupErasure.flat T.groupNames.flat =
      xPart R.toErasure R.MR T (fun _ => none) :=
  raPart_eq_xPart

end Designated.Ref

namespace Designated.RAV.Atomic

open SSA.RAV.Atomic

variable {𝔸 Fam : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]

/-- The atomic stage has an interpretation. These laws require no SC machine over its states. -/
example {N : sig.ThrDes} (T : Ref.ThrModel (interp 𝔸 Fam) N) (app : Fam → Val 𝔸 → T.Fml)
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).Seq ∧ (aPart T app).Loop ∧ (aPart T app).Observe ∧ (aPart T app).Forget :=
  ⟨aPart_seq, aPart_loop, aPart_observe, aPart_forget happ⟩

end Designated.RAV.Atomic
end SSA
