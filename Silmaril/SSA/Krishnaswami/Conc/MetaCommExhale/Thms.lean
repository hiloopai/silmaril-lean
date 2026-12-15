module

public import Silmaril.SSA.Krishnaswami.Conc.MetaCommExhale.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaCommExhale

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaCommExhale.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- A part of `Q`, with one more variable in the context. -/
theorem mem_liftA_ren_wk_lift {A Y : S.Ty} {Q : Assn I (A :: Γ)} {γ : I.env Γ} {y : I.ty Y}
    {a : I.ty A} {q : LPart 𝔸 W T.Fml} :
    q ∈ (liftA T (Q.ren Ren.wk.lift)).sat ((γ, y), a) ↔ q ∈ (liftA T Q).sat (γ, a) :=
  proof_mem_liftA_ren_wk_lift

/-- The generator `exhale` is kept by weakening. -/
theorem CEffAlg.wk_seq_exhale {A : S.Ty} (ε : 𝓔.E Γ) :
    𝓔.seq 𝓔.exhale (𝓔.wk (A := A) ε) = 𝓔.wk (𝓔.seq 𝓔.exhale ε) :=
  CEffAlg.proof_wk_seq_exhale ε

section Laws

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

/-- (S2), for the exchange of the two newest variables. -/
theorem CDerOn.ren_swap_typing (hq : R .conseq) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    {A B : S.Ty} {r : CTm T (B :: A :: Γ) l .reg} {X : CAssn T (B :: A :: Γ)}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk r X (𝓔.wk (𝓔.wk ε)))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk (r.ren Ren.swap) (X.ren Ren.swap) (𝓔.wk (𝓔.wk ε))) :=
  CDerOn.proof_ren_swap_typing hq hE hE' h

theorem GenReg.exhale_inv_aux (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {B : S.Ty} (Q : Assn I (B :: Γ)) (r : CTm T (B :: Γ) l .reg), t = .exhale B Q r →
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r (Assn.exhaled Q P) (𝓔.wk ε)) :=
  @GenReg.proof_exhale_inv_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hF hS hE hE' h

theorem GenReg.exhalable_aux (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {B : S.Ty} (Q : Assn I (B :: Γ)) (r : CTm T (B :: Γ) l .reg), t = .exhale B Q r →
      Assn.Exhalable (T := T) Q P :=
  @GenReg.proof_exhalable_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε h

/-- **The rule `exhale` with no term for the value**: `r` typed at the frames of `P` beside a
part of `Q` at the variable, for a determinate `Q` of which every state of `P` has a part, gives
`exhale x. Q; r` typed at `P`. -/
theorem CDerOn.exhale_sem (hS : ∀ c, c.isGen = true → R c) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) (hx : R .exhale) {B : S.Ty} {Q : Assn I (B :: Γ)}
    {r : CTm T (B :: Γ) l .reg} (hd : ∀ γ, (Q.fam γ).Determinate)
    (hex : Assn.Exhalable (T := T) Q P)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L.wk r (Assn.exhaled Q P) (𝓔.wk ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale B Q r) P (𝓔.seq 𝓔.exhale ε)) :=
  CDerOn.proof_exhale_sem hS hE hE' hx hd hex h

variable (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
  (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hF hS hI hE hE'

/-- **(S6), `exhale`, outright**: `Γ | k : L ⊢ exhale x. Q; r : P ! ε` gives `r` typed at the
frames of `P` beside a part of `Q` at `x`, and every state of `P` has a part of `Q`. -/
theorem CDerOn.exhale_inv' {B : S.Ty} {Q : Assn I (B :: Γ)} {r : CTm T (B :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale B Q r) P ε)) :
    Assn.Exhalable (T := T) Q P ∧
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r (Assn.exhaled Q P) (𝓔.wk ε)) :=
  CDerOn.proof_exhale_inv' hF hS hI hE hE' h

/-- **(S7), `exhale-exhale`, from left to right**: `exhale x. P; exhale y. Q; r` typed at
`R ! ε` gives `exhale y. Q; exhale x. P; r` typed at `R ! exhale · exhale · ε`. -/
theorem CDerOn.exhale_exhale (hx : R .exhale) {A B : S.Ty}
    {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)} {r : CTm T (B :: A :: Γ) l .reg}
    (hd₁ : ∀ γ, (Q₁.fam γ).Determinate) (hd₂ : ∀ γ, (Q₂.fam γ).Determinate)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q₁ (.exhale B (Q₂.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale B Q₂ (.exhale A (Q₁.ren Ren.wk.lift) (r.ren Ren.swap))) P
      (𝓔.seq 𝓔.exhale (𝓔.seq 𝓔.exhale ε))) :=
  CDerOn.proof_exhale_exhale hF hS hI hE hE' hx hd₁ hd₂ h

/-- The law `exhale-exhale` with the typing of the left side only. -/
theorem CDerOn.exhaleExhale_left (hc : R .law) (hx : R .exhale) {b : Bool} {A B : S.Ty}
    {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)} {r : CTm T (B :: A :: Γ) l .reg}
    (hd₁ : ∀ γ, (Q₁.fam γ).Determinate) (hd₂ : ∀ γ, (Q₂.fam γ).Determinate)
    (h : CDerOn Sg 𝓔 Ax R
      (.reg .part L (.exhale A Q₁ (.exhale B (Q₂.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.exhale A Q₁ (.exhale B (Q₂.ren Ren.wk.lift) r))
      (.exhale B Q₂ (.exhale A (Q₁.ren Ren.wk.lift) (r.ren Ren.swap))) P) :=
  .law hc (Ty := fun _ => False) (.exhaleExhale r hd₁ hd₂) (fun _ h => h.elim) h
    (h.exhale_exhale hF hS hI hE hE' hx hd₁ hd₂)

omit hF hS hI hE hE' in
theorem GenReg.new_comm_exhale_aux (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c)
    (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) (hx : R .exhale)
    (hn : R .new) (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: .base I.loc :: Γ) l .reg),
      t = .new (.exhale A (Q.ren Ren.wk.lift) r) → (∀ γ, (Q.fam γ).Determinate) →
      CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q (.new (r.ren Ren.swap))) P
        (𝓔.seq 𝓔.exhale (𝓔.seq 𝓔.new ε))) :=
  @GenReg.proof_new_comm_exhale_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hF hS hI hE hE' hx hn h

/-- **(S7), `new-commute` over `exhale`, from left to right**: `new n. exhale x. Q; r` typed at
`P ! ε` gives `exhale x. Q; new n. r` typed at `P ! exhale · new · ε`. -/
theorem CDerOn.new_comm_exhale (hx : R .exhale) (hn : R .new) {A : S.Ty}
    {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (hd : ∀ γ, (Q.fam γ).Determinate)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.new (.exhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q (.new (r.ren Ren.swap))) P
      (𝓔.seq 𝓔.exhale (𝓔.seq 𝓔.new ε))) :=
  GenReg.new_comm_exhale_aux hF hS hI hE hE' hx hn (h.gen_reg hS hI hE hE') Q r rfl hd

/-- The law `new-commute` over `exhale` with the typing of the left side only. -/
theorem CDerOn.newCommExhale_left (hc : R .law) (hx : R .exhale) (hn : R .new) {b : Bool}
    {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (hd : ∀ γ, (Q.fam γ).Determinate)
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.new (.exhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.new (.exhale A (Q.ren Ren.wk.lift) r))
      (.exhale A Q (.new (r.ren Ren.swap))) P) :=
  .law hc (Ty := fun _ => False) (.newCommExhale r hd) (fun _ h => h.elim) h
    (h.new_comm_exhale hF hS hI hE hE' hx hn hd)

end Laws

end Ref

end SSA
