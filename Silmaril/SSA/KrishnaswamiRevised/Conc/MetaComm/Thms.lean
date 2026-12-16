module

public import Silmaril.SSA.Krishnaswami.Conc.MetaComm.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Equal.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaComm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaComm.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- The generator `inhale` is kept by weakening. -/
theorem CEffAlgRev.wk_seq_inhale {A : S.Ty} (ε : 𝓔.E Γ) :
    𝓔.seq 𝓔.inhale (𝓔.wk (A := A) ε) = 𝓔.wk (𝓔.seq 𝓔.inhale ε) :=
  CEffAlgRev.proof_wk_seq_inhale ε

/-- The generator `new` is kept by weakening. -/
theorem CEffAlgRev.wk_seq_new {A : S.Ty} (ε : 𝓔.E Γ) :
    𝓔.seq 𝓔.new (𝓔.wk (A := A) ε) = 𝓔.wk (𝓔.seq 𝓔.new ε) :=
  CEffAlgRev.proof_wk_seq_new ε

section Laws

variable {R : CRuleRev → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

/-- The rule `inhale`, in either mode. -/
theorem CDerOnRev.inhale_mode (hi : R .inhale) (hi' : R .inhaleTotal) {A : S.Ty}
    {Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) l .reg} (hav : μ = .tot → Q.Avail)
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L.wk r ((liftA T Q).star P.wk) (𝓔.wk ε))) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (.inhale A Q r) P (𝓔.seq 𝓔.inhale ε)) :=
  CDerOnRev.proof_inhale_mode hi hi' hav h

theorem GenRegRev.inhale_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg), t = .inhale A Q r →
      CDerOnRev Sg 𝓔 Ax R (.reg μ L.wk r ((liftA T Q).star P.wk) (𝓔.wk ε)) :=
  @GenRegRev.proof_inhale_inv_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

/-- **(S6), `inhale`, outright**: `Γ | k : L ⊢ inhale x. Q; r : P ! ε` gives
`Γ, x | k : L ⊢ r : Q ∗ P ! ε`. -/
theorem CDerOnRev.inhale_inv' {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.inhale A Q r) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L.wk r ((liftA T Q).star P.wk) (𝓔.wk ε)) :=
  CDerOnRev.proof_inhale_inv' hS hI hE hE' h

/-- **(S7), `inhale-inhale`, from left to right**: `inhale x. P; inhale y. Q; r` typed at `R ! ε`
gives `inhale y. Q; inhale x. P; r` typed at `R ! inhale · inhale · ε`. -/
theorem CDerOnRev.inhale_inhale (hi : R .inhale) (hi' : R .inhaleTotal) {A B : S.Ty}
    {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)} {r : CTm T (B :: A :: Γ) l .reg}
    (h₁ : μ = .tot → Q₁.Avail) (h₂ : μ = .tot → Q₂.Avail)
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.inhale A Q₁ (.inhale B (Q₂.ren Ren.wk.lift) r)) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (.inhale B Q₂ (.inhale A (Q₁.ren Ren.wk.lift) (r.ren Ren.swap))) P
      (𝓔.seq 𝓔.inhale (𝓔.seq 𝓔.inhale ε))) :=
  CDerOnRev.proof_inhale_inhale hS hI hE hE' hi hi' h₁ h₂ h

/-- The law `inhale-inhale` with the typing of the left side only. -/
theorem CDerOnRev.inhaleInhale_left (hc : R .law) (hi : R .inhale) (hi' : R .inhaleTotal) {b : Bool}
    {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)} {r : CTm T (B :: A :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R
      (.reg .part L (.inhale A Q₁ (.inhale B (Q₂.ren Ren.wk.lift) r)) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.eqReg b L (.inhale A Q₁ (.inhale B (Q₂.ren Ren.wk.lift) r))
      (.inhale B Q₂ (.inhale A (Q₁.ren Ren.wk.lift) (r.ren Ren.swap))) P) :=
  .law hc (Ty := fun _ => False) (.inhaleInhale r) (fun _ h => h.elim) h
    (h.inhale_inhale hS hI hE hE' hi hi' (fun e => nomatch e) fun e => nomatch e)

omit hS hI hE hE' in
theorem GenRegRev.new_comm_inhale_aux (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) (hi : R .inhale) (hi' : R .inhaleTotal)
    (hn : R .new) (h : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: .base I.loc :: Γ) l .reg),
      t = .new (.inhale A (Q.ren Ren.wk.lift) r) → (μ = .tot → Q.Avail) →
      CDerOnRev Sg 𝓔 Ax R (.reg μ L (.inhale A Q (.new (r.ren Ren.swap))) P
        (𝓔.seq 𝓔.inhale (𝓔.seq 𝓔.new ε))) :=
  @GenRegRev.proof_new_comm_inhale_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hS hI hE hE' hi hi' hn h

/-- **(S7), `new-commute` over `inhale`, from left to right**: `new n. inhale x. Q; r` typed at
`P ! ε` gives `inhale x. Q; new n. r` typed at `P ! inhale · new · ε`. -/
theorem CDerOnRev.new_comm_inhale (hi : R .inhale) (hi' : R .inhaleTotal) (hn : R .new) {A : S.Ty}
    {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg} (hav : μ = .tot → Q.Avail)
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.new (.inhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (.inhale A Q (.new (r.ren Ren.swap))) P
      (𝓔.seq 𝓔.inhale (𝓔.seq 𝓔.new ε))) :=
  GenRegRev.new_comm_inhale_aux hS hI hE hE' hi hi' hn (h.gen_reg hS hI hE hE') Q r rfl hav

/-- The law `new-commute` over `inhale` with the typing of the left side only. -/
theorem CDerOnRev.newCommInhale_left (hc : R .law) (hi : R .inhale) (hi' : R .inhaleTotal)
    (hn : R .new) {b : Bool} {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg .part L (.new (.inhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.eqReg b L (.new (.inhale A (Q.ren Ren.wk.lift) r))
      (.inhale A Q (.new (r.ren Ren.swap))) P) :=
  .law hc (Ty := fun _ => False) (.newCommInhale r) (fun _ h => h.elim) h
    (h.new_comm_inhale hS hI hE hE' hi hi' hn fun e => nomatch e)

end Laws

end Ref

end SSA
