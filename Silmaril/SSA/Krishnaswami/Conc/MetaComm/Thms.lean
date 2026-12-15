module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.Krishnaswami.Ref.GhostComm.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaComm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaComm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S7) `inhale-inhale` and `new-commute` over `inhale`, from left to right
(notes/concurrent/theorems.md 6.1)

For a derivation without `ro-inv` and `eq-effect`, with a set of rules that has those of the block
of (S6).  No condition on the effect algebra.  The effect of the right side is that of the left
side after the two generators: the rules of the two formers put them before the effect of the
body.

* `CDerOn.inhale_inv'`: **(S6), `inhale`, outright**: `inhale x. Q; r` typed at `P ! ε` gives `r`
  typed at `Q ∗ P ! ε`.
* `CDerOn.inhale_inhale`: `inhale x. P; inhale y. Q; r` typed at `R ! ε` gives
  `inhale y. Q; inhale x. P; r` typed at `R ! inhale · inhale · ε`.
* `CDerOn.new_comm_inhale`: `new n. inhale x. Q; r` typed at `P ! ε` gives `inhale x. Q; new n. r`
  typed at `P ! inhale · new · ε`.  The induction is on the block of `new`, and builds the right
  side at each node: the rule `∃` above `new` can make a name of the world known that `new` then
  keeps apart, so `new` has no inversion at the precondition of the conclusion.
* `CDerOn.inhaleInhale_left`, `CDerOn.newCommInhale_left`: the laws with the typing of the left
  side only.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- Two weakenings under a binder commute. -/
theorem Ren.wk_lift_comm {A B C : S.Ty} :
    ((Ren.wk (Γ := Γ) (A := B)).lift (A := A)).comp (Ren.wk (A := C)).lift.lift
      = (Ren.wk (A := C)).lift.comp Ren.wk.lift :=
  Ren.proof_wk_lift_comm

/-- A weakening under two binders commutes with their exchange. -/
theorem Ren.swap_wk_lift_lift {A B C : S.Ty} :
    (Ren.swap (Γ := Γ) (A := A) (B := B)).comp (Ren.wk (A := C)).lift.lift
      = (Ren.wk (A := C)).lift.lift.comp Ren.swap :=
  Ren.proof_swap_wk_lift_lift

/-- The generator `inhale` is kept by weakening. -/
theorem CEffAlg.wk_seq_inhale {A : S.Ty} (ε : 𝓔.E Γ) :
    𝓔.seq 𝓔.inhale (𝓔.wk (A := A) ε) = 𝓔.wk (𝓔.seq 𝓔.inhale ε) :=
  CEffAlg.proof_wk_seq_inhale ε

/-- The generator `new` is kept by weakening. -/
theorem CEffAlg.wk_seq_new {A : S.Ty} (ε : 𝓔.E Γ) :
    𝓔.seq 𝓔.new (𝓔.wk (A := A) ε) = 𝓔.wk (𝓔.seq 𝓔.new ε) :=
  CEffAlg.proof_wk_seq_new ε

/-- An available assertion, with one more variable in the context. -/
theorem Assn.Avail.ren_wk_lift {A Y : S.Ty} {Q : Assn I (A :: Γ)} (h : Q.Avail) :
    (Q.ren (Ren.wk (A := Y)).lift).Avail :=
  Assn.Avail.proof_ren_wk_lift h

section Laws

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

/-- The rule `inhale`, in either mode. -/
theorem CDerOn.inhale_mode (hi : R .inhale) (hi' : R .inhaleTotal) {A : S.Ty}
    {Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) l .reg} (hav : μ = .tot → Q.Avail)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((liftA T Q).star P.wk) (𝓔.wk ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale A Q r) P (𝓔.seq 𝓔.inhale ε)) :=
  CDerOn.proof_inhale_mode hi hi' hav h

theorem GenReg.inhale_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg), t = .inhale A Q r →
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((liftA T Q).star P.wk) (𝓔.wk ε)) :=
  @GenReg.proof_inhale_inv_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

/-- **(S6), `inhale`, outright**: `Γ | k : L ⊢ inhale x. Q; r : P ! ε` gives
`Γ, x | k : L ⊢ r : Q ∗ P ! ε`. -/
theorem CDerOn.inhale_inv' {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale A Q r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((liftA T Q).star P.wk) (𝓔.wk ε)) :=
  CDerOn.proof_inhale_inv' hS hI hE hE' h

/-- **(S7), `inhale-inhale`, from left to right**: `inhale x. P; inhale y. Q; r` typed at `R ! ε`
gives `inhale y. Q; inhale x. P; r` typed at `R ! inhale · inhale · ε`. -/
theorem CDerOn.inhale_inhale (hi : R .inhale) (hi' : R .inhaleTotal) {A B : S.Ty}
    {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)} {r : CTm T (B :: A :: Γ) l .reg}
    (h₁ : μ = .tot → Q₁.Avail) (h₂ : μ = .tot → Q₂.Avail)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale A Q₁ (.inhale B (Q₂.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale B Q₂ (.inhale A (Q₁.ren Ren.wk.lift) (r.ren Ren.swap))) P
      (𝓔.seq 𝓔.inhale (𝓔.seq 𝓔.inhale ε))) :=
  CDerOn.proof_inhale_inhale hS hI hE hE' hi hi' h₁ h₂ h

/-- The law `inhale-inhale` with the typing of the left side only. -/
theorem CDerOn.inhaleInhale_left (hc : R .law) (hi : R .inhale) (hi' : R .inhaleTotal) {b : Bool}
    {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)} {r : CTm T (B :: A :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R
      (.reg .part L (.inhale A Q₁ (.inhale B (Q₂.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.inhale A Q₁ (.inhale B (Q₂.ren Ren.wk.lift) r))
      (.inhale B Q₂ (.inhale A (Q₁.ren Ren.wk.lift) (r.ren Ren.swap))) P) :=
  .law hc (Ty := fun _ => False) (.inhaleInhale r) (fun _ h => h.elim) h
    (h.inhale_inhale hS hI hE hE' hi hi' (fun e => nomatch e) fun e => nomatch e)

omit hS hI hE hE' in
theorem GenReg.new_comm_inhale_aux (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) (hi : R .inhale) (hi' : R .inhaleTotal)
    (hn : R .new) (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: .base I.loc :: Γ) l .reg),
      t = .new (.inhale A (Q.ren Ren.wk.lift) r) → (μ = .tot → Q.Avail) →
      CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale A Q (.new (r.ren Ren.swap))) P
        (𝓔.seq 𝓔.inhale (𝓔.seq 𝓔.new ε))) :=
  @GenReg.proof_new_comm_inhale_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hS hI hE hE' hi hi' hn h

/-- **(S7), `new-commute` over `inhale`, from left to right**: `new n. inhale x. Q; r` typed at
`P ! ε` gives `inhale x. Q; new n. r` typed at `P ! inhale · new · ε`. -/
theorem CDerOn.new_comm_inhale (hi : R .inhale) (hi' : R .inhaleTotal) (hn : R .new) {A : S.Ty}
    {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg} (hav : μ = .tot → Q.Avail)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.new (.inhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale A Q (.new (r.ren Ren.swap))) P
      (𝓔.seq 𝓔.inhale (𝓔.seq 𝓔.new ε))) :=
  GenReg.new_comm_inhale_aux hS hI hE hE' hi hi' hn (h.gen_reg hS hI hE hE') Q r rfl hav

/-- The law `new-commute` over `inhale` with the typing of the left side only. -/
theorem CDerOn.newCommInhale_left (hc : R .law) (hi : R .inhale) (hi' : R .inhaleTotal)
    (hn : R .new) {b : Bool} {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.new (.inhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.new (.inhale A (Q.ren Ren.wk.lift) r))
      (.inhale A Q (.new (r.ren Ren.swap))) P) :=
  .law hc (Ty := fun _ => False) (.newCommInhale r) (fun _ h => h.elim) h
    (h.new_comm_inhale hS hI hE hE' hi hi' hn fun e => nomatch e)

end Laws

end Ref

end SSA
