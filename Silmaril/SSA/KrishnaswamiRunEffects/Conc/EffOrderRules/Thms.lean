module

public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrder.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRFrame.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoalsR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.PostP.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunEffects.Conc.EffOrderRules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderRules.lean
   Revision 8534662a670c931932688fa01a0e2080c3c3ea1b. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

section At

variable {l k : S.LTy} {L : LTyR T.parts Γ l} {π : Pred} {D : Finset 𝔸}
  {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}

theorem postX_wk {A : S.Ty} (L : LTyR T.parts Γ l) (π : Pred) :
    postX (L.wk (A := A)) π = postX L π :=
  proof_postX_wk L π

theorem _root_.SSA.Designated.SC.EffAtR.wk {A : S.Ty} :
    EffAtR π (L.wk (A := A)) D c q ↔ EffAtR π L D c q :=
  _root_.SSA.Designated.SC.EffAtR.proof_wk

theorem _root_.SSA.Designated.SC.EffAtR.conseq {L' : LTyR T.parts Γ l} (h : EffAtR π L D c q)
    (hfx : ∀ e, (L.fx e).has π → (L'.fx e).has π) : EffAtR π L' D c q :=
  _root_.SSA.Designated.SC.EffAtR.proof_conseq h hfx

theorem _root_.SSA.Designated.SC.EffAtR.then_ (h : EffAtR π L D c q) {φ : Fx} (hφ : φ.has π) :
    EffAtR π (L.seq φ) D c q :=
  _root_.SSA.Designated.SC.EffAtR.proof_then_ h hφ

theorem _root_.SSA.Designated.SC.EffAtR.frame (hW1 : NomSepAlg.W1 𝔸 W) {f qf : LPart 𝔸 W T.Fml}
    (h : EffAtR π L D c q) (F : CAssn T Γ) (hj : Join q f qf) : EffAtR π (L.star F) D c qf :=
  _root_.SSA.Designated.SC.EffAtR.proof_frame hW1 h F hj

theorem _root_.SSA.Designated.SC.EffAtR.bind (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {M : LTyR T.parts Γ k} {γ : I.env Γ}
    {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (hc : EffAtR π M D c q)
    (hR : _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => poolPost (M.at γ) q.2) (fun _ => ∅) D c q.1)
    (hk : ∀ (x : I.lab k), (M.fx x).has π → ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸,
      supp γ ∪ supp x ⊆ D' → supp q'.1 ⊆ D' → EffAtR π L D' (d x) q')
    (hU : π ≠ .ro → _root_.SSA.Pool.UnitR I.Mt T.sem π D (Tree.bind c d) q.1) :
    EffAtR π L D (Tree.bind c d) q :=
  _root_.SSA.Designated.SC.EffAtR.proof_bind hE hI hW1 hL hd hD hq hc hR hk hU

end At

section Rules

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem _root_.SSA.Designated.SC.CEffLabR.stoup (L : LTyR T.parts Γ l) : CEffLabR (ξ := ξ) L .stoup L :=
  fun _ _ _ hπ _ _ _ hD _ => EffAtR.ret (Finset.subset_union_right.trans hD) hπ

theorem _root_.SSA.Designated.SC.CEffLabR.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab (.prod k k'))} (h : CEffLabR L t (.prod M₁ M₂)) :
    CEffLabR L (.fst t) M₁ := fun π γ e hπ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h π γ (.inl e) hπ q hq D (by rw [e1]; exact hD) hqD

theorem _root_.SSA.Designated.SC.CEffLabR.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab (.prod k k'))} (h : CEffLabR L t (.prod M₁ M₂)) :
    CEffLabR L (.snd t) M₂ := fun π γ e hπ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h π γ (.inr e) hπ q hq D (by rw [e1]; exact hD) hqD

theorem _root_.SSA.Designated.SC.CEffLabR.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ l (.lab k')} (ht : CEffLabR L t M₁)
    (hs : CEffLabR L s M₂) : CEffLabR L (.pair t s) (.prod M₁ M₂) :=
  _root_.SSA.Designated.SC.CEffLabR.proof_pair ht hs

theorem _root_.SSA.Designated.SC.CEffLabR.top : CEffLabR (ξ := ξ) L .top .top := fun _ _ e => e.elim

theorem _root_.SSA.Designated.SC.CEffLabR.lam {A : S.Ty} {P : CAssn T (A :: Γ)}
    {r : CTm T (A :: Γ) ξ.c l .reg} {φ : Fx} (h : CEffRegR L.wk r P φ) :
    CEffLabR L (.lam r) (.arr A P φ) :=
  fun π γ a hπ q hq D hD hqD =>
    EffAtR.wk.1 (h π hπ (γ, a) q hq D (by rw [supp_cons]; exact hD) hqD)

theorem _root_.SSA.Designated.SC.CEffLabR.sub {M M' : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : CEffLabR L t M) (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e)
    (hfx : ∀ γ e, (M'.at γ e).Nonempty → (M.fx e).le (M'.fx e)) : CEffLabR L t M' :=
  fun π γ e hπ q hq D hD hqD => h π γ e ((hfx γ e ⟨q, hq⟩).has hπ) q (hM γ e hq) D hD hqD

theorem _root_.SSA.Designated.SC.CEffLabR.narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t : CTm T Γ ξ l (.lab k)} (h : CEffLabR L t M) (hR : (scRuns T).ValidLab L t M)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffLabR L' t M :=
  _root_.SSA.Designated.SC.CEffLabR.proof_narrow h hR hfx

theorem _root_.SSA.Designated.SC.CEffLabR.meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : CEffLabR L t M) (h' : CEffLabR L t M') : CEffLabR L t (M.meet M') :=
  _root_.SSA.Designated.SC.CEffLabR.proof_meet h h'

theorem _root_.SSA.Designated.SC.CEffLabR.then_ {M : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : CEffLabR L t M) (φ : Fx) : CEffLabR (L.seq φ) t (M.seq φ) :=
  _root_.SSA.Designated.SC.CEffLabR.proof_then_ h φ

theorem _root_.SSA.Designated.SC.CEffLabR.frame (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {t : CTm T Γ ξ l (.lab k)} (h : CEffLabR L t M) (F : CAssn T Γ) :
    CEffLabR (L.star F) t (M.star F) :=
  _root_.SSA.Designated.SC.CEffLabR.proof_frame hW1 h F

theorem _root_.SSA.Designated.SC.CEffLabR.slet (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {M : LTyR T.parts Γ k}
    {K : LTyR T.parts Γ k'} {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ k (.lab k')}
    (ht : CEffLabR L t M) (hs : CEffLabR M s K) (hR : (scRuns T).ValidLab M s K)
    (hU : ∀ π : Pred, π ≠ .ro → ∀ (γ : I.env Γ) (e : I.lab k'), (K.fx e).has π →
      ∀ q ∈ K.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
        _root_.SSA.Pool.UnitR I.Mt T.sem π D ((CTm.slet t s).den γ e) q.1) :
    CEffLabR L (.slet t s) K :=
  _root_.SSA.Designated.SC.CEffLabR.proof_slet hE hI hW1 hL ht hs hR hU

theorem _root_.SSA.Designated.SC.CEffRegR.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ ξ l (.lab (.arr A))} (h : CEffLabR L t (.arr A P φ))
    (v : Tm S .pure ξ.ctx A) : CEffRegR L (.app t v) (P.subst v.lg) φ :=
  _root_.SSA.Designated.SC.CEffRegR.proof_app h v

theorem _root_.SSA.Designated.SC.CEffRegR.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx A} {δ : Fx}
    {r : CTm T (A :: Γ) ξ.c l .reg} (h : CEffRegR L.wk r (P.wk.and (Assn.eqTop v.lg)) δ) :
    CEffRegR L (.let_ v r) P δ := fun π hπ γ q hq D hD hqD =>
  EffAtR.wk.1 (h π hπ (γ, I.val v.lg γ) q ⟨hq, (T.val_eq v.lg γ).symm⟩ D
    (by rw [supp_cons_val]; exact hD) hqD)

theorem _root_.SSA.Designated.SC.CEffRegR.letpair {A B : S.Ty} {P : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.prod A B)} {δ : Fx} {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CEffRegR L.wk.wk r (P.wk.wk.and (Assn.pairTop v.lg)) δ) :
    CEffRegR L (.letpair v r) P δ :=
  _root_.SSA.Designated.SC.CEffRegR.proof_letpair h

theorem _root_.SSA.Designated.SC.CEffRegR.case {A B : S.Ty} {P : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.sum A B)} {δ : Fx}
    {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h₁ : CEffRegR L.wk r₁ (P.wk.and (Assn.inlTop v.lg)) δ)
    (h₂ : CEffRegR L.wk r₂ (P.wk.and (Assn.inrTop v.lg)) δ) :
    CEffRegR L (.case v r₁ r₂) P δ :=
  _root_.SSA.Designated.SC.CEffRegR.proof_case h₁ h₂

theorem _root_.SSA.Designated.SC.CEffRegR.abort {P : CAssn T Γ} {δ : Fx} (v : Tm S .pure ξ.ctx .zero) :
    CEffRegR L (.abort v) P δ := fun _ _ γ => (I.val v.lg γ).elim

theorem _root_.SSA.Designated.SC.CEffRegR.conseq {P P' : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ l .reg}
    (h : CEffRegR L r P δ) (hP : P'.Entails P) : CEffRegR L r P' δ :=
  fun π hπ γ q hq D hD hqD => h π hπ γ q (hP γ hq) D hD hqD

theorem _root_.SSA.Designated.SC.CEffRegR.subEff {P : CAssn T Γ} {δ δ' : Fx} {r : CTm T Γ ξ l .reg}
    (h : CEffRegR L r P δ) (hle : δ.le δ') : CEffRegR L r P δ' :=
  fun π hπ => h π (hle.has hπ)

theorem _root_.SSA.Designated.SC.CEffRegR.narrow {L' : LTyR T.parts Γ l} {P : CAssn T Γ} {δ : Fx}
    {r : CTm T Γ ξ l .reg} (h : CEffRegR L r P δ) (hR : (scRuns T).ValidReg L r P)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffRegR L' r P δ :=
  _root_.SSA.Designated.SC.CEffRegR.proof_narrow h hR hfx

theorem _root_.SSA.Designated.SC.CEffRegR.or {P P' : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ l .reg}
    (h : CEffRegR L r P δ) (h' : CEffRegR L r P' δ) : CEffRegR L r (P.or P') δ :=
  fun π hπ γ q hq D hD hqD =>
    hq.elim (fun h1 => h π hπ γ q h1 D hD hqD) fun h1 => h' π hπ γ q h1 D hD hqD

theorem _root_.SSA.Designated.SC.CEffRegR.bot {δ : Fx} {r : CTm T Γ ξ l .reg} : CEffRegR L r .bot δ :=
  fun _ _ _ _ hq => hq.elim

theorem _root_.SSA.Designated.SC.CEffRegR.none {P : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ l .reg} :
    CEffRegR L r P (Fx.none.both δ) :=
  fun π hπ => (Fx.not_has_none π (Fx.has_both.1 hπ).1).elim

theorem _root_.SSA.Designated.SC.CEffRegR.then_ {P : CAssn T Γ} {r : CTm T Γ ξ l .reg} {δ : Fx}
    (h : CEffRegR L r P δ) (φ : Fx) : CEffRegR (L.seq φ) r P (δ.both φ) :=
  fun π hπ γ q hq D hD hqD =>
    (h π (Fx.has_both.1 hπ).1 γ q hq D hD hqD).then_ (Fx.has_both.1 hπ).2

theorem _root_.SSA.Designated.SC.CEffRegR.frame (hW1 : NomSepAlg.W1 𝔸 W) {P : CAssn T Γ} {δ : Fx}
    {r : CTm T Γ ξ l .reg} (h : CEffRegR L r P δ) (F : CAssn T Γ) :
    CEffRegR (L.star F) r (P.star F) δ := fun π hπ γ q hq D hD hqD => by
  obtain ⟨q₁, f, hq₁, -, hj⟩ := hq
  exact (h π hπ γ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)).frame hW1 F hj

theorem _root_.SSA.Designated.SC.CEffRegR.slet (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {M : LTyR T.parts Γ k}
    {P : CAssn T Γ} {δ : Fx} {t : CTm T Γ ξ l (.lab k)} {r : CTm T Γ ξ k .reg}
    (ht : CEffLabR L t M) (hr : CEffRegR M r P δ) (hR : (scRuns T).ValidReg M r P)
    (hU : ∀ π : Pred, π ≠ .ro → δ.has π → ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      supp γ ⊆ D → supp q.1 ⊆ D →
        _root_.SSA.Pool.UnitR I.Mt T.sem π D ((CTm.slet t r).den γ) q.1) :
    CEffRegR L (.slet t r) P δ :=
  _root_.SSA.Designated.SC.CEffRegR.proof_slet hE hI hW1 hL ht hr hR hU

end Rules

section Eq

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {l k : S.LTy} {L : LTyR T.parts Γ l}

include hW1 in
theorem _root_.SSA.Designated.SC.CEffRegR.of_eq {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ : Fx}
    (he : CEqReg (EqSem.poolR T hE hI hW1 hL) L r r' P) (h : CEffRegR L r P δ) :
    CEffRegR L r' P δ :=
  CEffRegR.of_le hW1 (fun γ q hq D hD hqD => (he γ q hq D hD hqD).2.2.2) h

include hW1 in
theorem _root_.SSA.Designated.SC.CEffLabR.of_eq {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (he : CEqLab (EqSem.poolR T hE hI hW1 hL) L t t' M) (h : CEffLabR L t M) :
    CEffLabR L t' M :=
  CEffLabR.of_le hW1 (fun γ e q hq D hD hqD => (he γ e q hq D hD hqD).2.2.2) h

include hE hW1 in
theorem effR_forkJoin {P₀ : CAssn T Γ} (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg)
    (r : CTm T Γ ξ l .reg) (hv : CValidReg L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam r.wk) c) P₀) {δ : Fx}
    (h : CEffRegR L (.slet (.lam r.wk) c) P₀ δ) :
    CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ δ :=
  proof_effR_forkJoin hE hW1 P Q c r hv hv' h

end Eq

end Ref

end SSA.Designated

-- Original SC spellings resolve to the same constants.

namespace SSA.Ref
export _root_.SSA.Designated.Ref (effR_forkJoin postX_wk)
end SSA.Ref

namespace SSA.SC.CEffLabR
export _root_.SSA.Designated.SC.CEffLabR (frame fst lam meet narrow of_eq pair slet snd stoup sub
  then_ top)
end SSA.SC.CEffLabR

namespace SSA.SC.CEffRegR
export _root_.SSA.Designated.SC.CEffRegR (abort app bot case conseq frame let_ letpair narrow none
  of_eq or slet subEff then_)
end SSA.SC.CEffRegR

namespace SSA.SC.EffAtR
export _root_.SSA.Designated.SC.EffAtR (bind conseq frame then_ wk)
end SSA.SC.EffAtR
