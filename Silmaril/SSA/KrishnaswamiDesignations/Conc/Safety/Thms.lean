module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Safety.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.Safety

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Safety.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩}

variable {Γ : Ctx S}

namespace SafeRel

variable (R : SafeRel T)

variable {R} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem ValidLab.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ l (.lab k')} (ht : R.ValidLab L t M₁)
    (hs : R.ValidLab L s M₂) : R.ValidLab L (.pair t s) (.prod M₁ M₂) :=
  ValidLab.proof_pair ht hs

theorem ValidLab.top : R.ValidLab (ξ := ξ) L .top .top := fun _ e => e.elim

/-- ⇒-intro -/
theorem ValidLab.lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) ξ.c l .reg} (φ : Fx)
    (h : R.ValidReg L.wk r P) : R.ValidLab L (.lam r) (.arr A P φ) := fun γ a ρ hρ D hD hK => by
  have := h (γ, a) ρ hρ D (by rw [supp_cons]; exact hD) hK
  rwa [at_wk_fun] at this

/-- sub -/
theorem ValidLab.sub {M M' : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : R.ValidLab L t M) (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : R.ValidLab L t M' :=
  fun γ e ρ hρ D hD hK => h γ e ρ (hM γ e hρ) D hD hK

/-- meet -/
theorem ValidLab.meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : R.ValidLab L t M) (h' : R.ValidLab L t M') : R.ValidLab L t (M.meet M') :=
  fun γ e ρ hρ D hD hK => by
    rw [LTyR.at_meet] at hρ
    exact hρ.elim (fun h1 => h γ e ρ h1 D hD hK) fun h1 => h' γ e ρ h1 D hD hK

/-- A weaker stoup. -/
theorem ValidLab.narrow (hc : R.Cons) {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t : CTm T Γ ξ l (.lab k)} (h : R.ValidLab L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    R.ValidLab L' t M := fun γ e ρ hρ D hD hK => hc (hL γ) (h γ e ρ hρ D hD hK)

/-- frame -/
theorem ValidLab.frame (hf : R.Frame) {M : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : R.ValidLab L t M) (F : CAssn T Γ) : R.ValidLab (L.star F) t (M.star F) :=
  ValidLab.proof_frame hf h F

/-- stoup-let, for a label term -/
theorem ValidLab.slet (hs : R.Seq) {M : LTyR T.parts Γ k} {K : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ k (.lab k')} (ht : R.ValidLab L t M)
    (hs' : R.ValidLab M s K) : R.ValidLab L (.slet t s) K :=
  ValidLab.proof_slet hs ht hs'

/-- fix: the body is checked against `M` assuming `M`. -/
theorem ValidLab.fix (hl : R.Loop) (hs : R.Seq) {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')} (hs' : R.ValidLab L s K)
    (ht : R.ValidLab (.prod K M) t M) : R.ValidLab L (.fix s t) M :=
  ValidLab.proof_fix hl hs hs' ht

/-- fix↓.  The invariant has a variant in a well-founded order, and each back edge establishes it
at a smaller one. -/
theorem ValidLab.fixT (hl : R.LoopT) (hs : R.Seq) (hm : R.KnMono) {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {s : CTm T Γ ξ l (.lab k)}
    {t : CTm T Γ ξ (.prod k k') (.lab k')} (r : T.parts.ty O → T.parts.ty O → Prop)
    (hr : ∀ (π : FinPerm 𝔸) m n, r m n → r (π • m) (π • n)) (hwf : WellFounded r)
    (hs' : R.ValidLab L s K) (ht : R.ValidLab (.prod K.wk (M.lower r hr)) t.wkG M) :
    R.ValidLab L (.fix s t) M.ex :=
  ValidLab.proof_fixT hl hs hm r hr hwf hs' ht

/-- The rule `∃` for a label term. -/
theorem ValidLab.ex (hf : R.Forget) (hm : R.KnMono) {A : S.Ty} {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts (A :: Γ) k} (h : R.ValidLab L.wk t.wkG M) : R.ValidLab L t M.ex :=
  ValidLab.proof_ex hf hm h

/-- then, for a label term: the effect of the stoup does not matter to safety. -/
theorem ValidLab.then_ (hc : R.Cons) {M : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : R.ValidLab L t M) (φ : Fx) : R.ValidLab (L.seq φ) t (M.seq φ) :=
  (h.sub fun γ e => by rw [LTyR.at_seq]).narrow hc fun γ e => by rw [LTyR.at_seq]

/-! ### Regions -/

/-- jump -/
theorem ValidReg.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ ξ l (.lab (.arr A))} (h : R.ValidLab L t (.arr A P φ))
    (v : Tm S .pure ξ.ctx A) : R.ValidReg L (.app t v) (P.subst v.lg) :=
  ValidReg.proof_app h v

theorem ValidReg.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx A}
    {r : CTm T (A :: Γ) ξ.c l .reg} (h : R.ValidReg L.wk r (P.wk.and (Assn.eqTop v.lg))) :
    R.ValidReg L (.let_ v r) P :=
  ValidReg.proof_let_ h

theorem ValidReg.letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : R.ValidReg L.wk.wk r (P.wk.wk.and (Assn.pairTop v.lg))) :
    R.ValidReg L (.letpair v r) P :=
  ValidReg.proof_letpair h

theorem ValidReg.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h₁ : R.ValidReg L.wk r₁ (P.wk.and (Assn.inlTop v.lg)))
    (h₂ : R.ValidReg L.wk r₂ (P.wk.and (Assn.inrTop v.lg))) :
    R.ValidReg L (.case v r₁ r₂) P :=
  ValidReg.proof_case h₁ h₂

theorem ValidReg.abort {P : CAssn T Γ} (v : Tm S .pure ξ.ctx .zero) :
    R.ValidReg L (.abort v) P := fun γ => (I.val v.lg γ).elim

/-- conseq -/
theorem ValidReg.conseq {P P' : CAssn T Γ} {r : CTm T Γ ξ l .reg} (h : R.ValidReg L r P)
    (hP : P'.Entails P) : R.ValidReg L r P' := fun γ ρ hρ D hD hK => h γ ρ (hP γ hρ) D hD hK

/-- A weaker stoup. -/
theorem ValidReg.narrow (hc : R.Cons) {L' : LTyR T.parts Γ l} {P : CAssn T Γ}
    {r : CTm T Γ ξ l .reg} (h : R.ValidReg L r P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    R.ValidReg L' r P := fun γ ρ hρ D hD hK => hc (hL γ) (h γ ρ hρ D hD hK)

/-- The rule `∨`. -/
theorem ValidReg.or {P P' : CAssn T Γ} {r : CTm T Γ ξ l .reg} (h : R.ValidReg L r P)
    (h' : R.ValidReg L r P') : R.ValidReg L r (P.or P') :=
  fun γ ρ hρ D hD hK => hρ.elim (fun h1 => h γ ρ h1 D hD hK) fun h1 => h' γ ρ h1 D hD hK

/-- The rule `⊥`. -/
theorem ValidReg.bot {r : CTm T Γ ξ l .reg} : R.ValidReg L r .bot := fun _ _ hρ => hρ.elim

/-- frame -/
theorem ValidReg.frame (hf : R.Frame) {P : CAssn T Γ} {r : CTm T Γ ξ l .reg}
    (h : R.ValidReg L r P) (F : CAssn T Γ) : R.ValidReg (L.star F) r (P.star F) :=
  ValidReg.proof_frame hf h F

/-- stoup-let, for a region -/
theorem ValidReg.slet (hs : R.Seq) {M : LTyR T.parts Γ k} {P : CAssn T Γ}
    {t : CTm T Γ ξ l (.lab k)} {r : CTm T Γ ξ k .reg} (ht : R.ValidLab L t M)
    (hr : R.ValidReg M r P) : R.ValidReg L (.slet t r) P := fun γ ρ hρ D hD hK =>
  hs (t.funSupports_den γ) (postSupp_at M γ) hD hK (hr γ ρ hρ D hD hK)
    fun x ρ' D' hDD hx hK' hρ' => ht γ x ρ' hρ' D' (Finset.union_subset (hD.trans hDD) hx) hK'

/-- The rule `∃` for a region. -/
theorem ValidReg.ex (hf : R.Forget) (hm : R.KnMono) {A : S.Ty} {r : CTm T Γ ξ l .reg}
    {P : CAssn T (A :: Γ)} (h : R.ValidReg L.wk r.wkG P) : R.ValidReg L r P.ex :=
  ValidReg.proof_ex hf hm h

/-- then, for a region. -/
theorem ValidReg.then_ (hc : R.Cons) {P : CAssn T Γ} {r : CTm T Γ ξ l .reg}
    (h : R.ValidReg L r P) (φ : Fx) : R.ValidReg (L.seq φ) r P :=
  h.narrow hc fun γ e => by rw [LTyR.at_seq]

end SafeRel

end Ref

end SSA.Designated
