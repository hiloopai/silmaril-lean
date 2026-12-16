module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffValid.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EffValid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffValid.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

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

/-- The lockset of the token can be set, for a predicate other than `ro`; for `ro` it is set to
what it was. -/
theorem postE_set {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) (O : Finset ℕ)
    (π : Pred) (hO : π = .ro → o.set O = o) : postE L γ (o.set O) π = postE L γ o π :=
  proof_postE_set L γ o O π hO

theorem postE_wk {A : S.Ty} {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env (A :: Γ)) (o : Obs)
    (π : Pred) : postE (L.wk (A := A)) γ o π = postE L γ.1 o π :=
  proof_postE_wk L γ o π

variable (Es : EffSem I)

variable {Es}

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l} {π : Pred}

/-- At an exit the names of the part are known, if they are at the start. -/
theorem _root_.SSA.Designated.SC.EffAt.names (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAt Es π L γ D c q) (hq : supp q.1 ⊆ D) :
    I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π)
      (fun D => {y | y ∈ postE L γ q.2 π ∧ supp y.2 ⊆ D}) (fun _ => ∅) D c q.1 :=
  _root_.SSA.Designated.SC.EffAt.proof_names hW1 h hq

/-- Sequencing.  The second tree is `π`-safe from each part of an exit of the first whose effect
has `π`, knowing its names. -/
theorem _root_.SSA.Designated.SC.EffAt.bind (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k} {γ : I.env Γ}
    {D : Finset 𝔸}
    {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (hc : EffAt Es π M γ D c q)
    (hk : ∀ (x : I.lab k), (M.fx x).has π → ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸,
      supp γ ∪ supp x ⊆ D' → supp q'.1 ⊆ D' → EffAt Es π L γ D' (d x) q') :
    EffAt Es π L γ D (Tree.bind c d) q :=
  _root_.SSA.Designated.SC.EffAt.proof_bind hW1 hd hD hq hc hk

/-- A stronger stoup: more at each exit, and each exit keeps the predicate. -/
theorem _root_.SSA.Designated.SC.EffAt.narrow {L' : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAt Es π L γ D c q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e)
    (hfx : ∀ e, (L.at γ e).Nonempty → (L.fx e).has π → (L'.fx e).has π) :
    EffAt Es π L' γ D c q :=
  Machine.PiSafeRev.conseq h
    (fun _ y ⟨⟨O, hy, hro⟩, hπ⟩ => ⟨⟨O, hL y.1 hy, hro⟩, hfx y.1 ⟨_, hy⟩ hπ⟩)
    fun _ => subset_rfl

/-- The frame rule. -/
theorem _root_.SSA.Designated.SC.EffAt.frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml}
    (h : EffAt Es π L γ D c q) {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    EffAt Es π (L.star F) γ D c qf :=
  _root_.SSA.Designated.SC.EffAt.proof_frame hW1 hLoc h hf hj

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-! ### Label terms -/

/-- stoup-var -/
theorem _root_.SSA.Designated.SC.CEffLab.stoup (L : LTyR T.parts Γ l) : CEffLab (ξ := ξ) Es L .stoup L :=
  _root_.SSA.Designated.SC.CEffLab.proof_stoup L

theorem _root_.SSA.Designated.SC.CEffLab.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab (.prod k k'))} (h : CEffLab Es L t (.prod M₁ M₂)) :
    CEffLab Es L (.fst t) M₁ := fun π γ e hπ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h π γ (.inl e) hπ q hq D (by rw [e1]; exact hD) hqD

theorem _root_.SSA.Designated.SC.CEffLab.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab (.prod k k'))} (h : CEffLab Es L t (.prod M₁ M₂)) :
    CEffLab Es L (.snd t) M₂ := fun π γ e hπ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h π γ (.inr e) hπ q hq D (by rw [e1]; exact hD) hqD

theorem _root_.SSA.Designated.SC.CEffLab.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ l (.lab k')} (ht : CEffLab Es L t M₁)
    (hs : CEffLab Es L s M₂) : CEffLab Es L (.pair t s) (.prod M₁ M₂) :=
  _root_.SSA.Designated.SC.CEffLab.proof_pair ht hs

theorem _root_.SSA.Designated.SC.CEffLab.top : CEffLab (ξ := ξ) Es L .top .top := fun _ _ e => e.elim

/-- ⇒-intro -/
theorem _root_.SSA.Designated.SC.CEffLab.lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) ξ.c l .reg}
    {φ : Fx}
    (h : CEffReg Es L.wk r P φ) : CEffLab Es L (.lam r) (.arr A P φ) :=
  _root_.SSA.Designated.SC.CEffLab.proof_lam h

/-- sub: the assertion of a label is contravariant and its effect is covariant. -/
theorem _root_.SSA.Designated.SC.CEffLab.sub {M M' : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : CEffLab Es L t M)
    (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e)
    (hfx : ∀ γ e, (M'.at γ e).Nonempty → (M.fx e).le (M'.fx e)) : CEffLab Es L t M' :=
  fun π γ e hπ q hq D hD hqD => h π γ e ((hfx γ e ⟨q, hq⟩).has hπ) q (hM γ e hq) D hD hqD

theorem _root_.SSA.Designated.SC.CEffLab.narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t : CTm T Γ ξ l (.lab k)} (h : CEffLab Es L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffLab Es L' t M :=
  fun π γ e hπ q hq D hD hqD =>
    (h π γ e hπ q hq D hD hqD).narrow (hL γ) fun e hne h1 => (hfx γ e hne).has h1

theorem _root_.SSA.Designated.SC.CEffLab.frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    {M : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)} (h : CEffLab Es L t M) (F : CAssn T Γ) :
    CEffLab Es (L.star F) t (M.star F) :=
  _root_.SSA.Designated.SC.CEffLab.proof_frame hW1 hLoc h F

/-- stoup-let, for a label term -/
theorem _root_.SSA.Designated.SC.CEffLab.slet (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {K : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ k (.lab k')} (ht : CEffLab Es L t M)
    (hs : CEffLab Es M s K) : CEffLab Es L (.slet t s) K := fun π γ e hπ q hq D hD hqD =>
  EffAt.bind hW1 (t.funSupports_den γ) (Finset.subset_union_left.trans hD) hqD
    (hs π γ e hπ q hq D hD hqD) fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD'

/-- fix: the body is checked against `M` assuming `M`. -/
theorem _root_.SSA.Designated.SC.CEffLab.fix (hW1 : NomSepAlg.W1 𝔸 W) {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')} (hs : CEffLab Es L s K)
    (ht : CEffLab Es (.prod K M) t M) : CEffLab Es L (.fix s t) M :=
  _root_.SSA.Designated.SC.CEffLab.proof_fix hW1 hs ht

/-! ### Regions -/

/-- jump -/
theorem _root_.SSA.Designated.SC.CEffReg.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ ξ l (.lab (.arr A))} (h : CEffLab Es L t (.arr A P φ)) (v : Tm S .pure ξ.ctx A) :
    CEffReg Es L (.app t v) (P.subst v.lg) φ :=
  _root_.SSA.Designated.SC.CEffReg.proof_app h v

theorem _root_.SSA.Designated.SC.CEffReg.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx A} {δ : Fx}
    {r : CTm T (A :: Γ) ξ.c l .reg} (h : CEffReg Es L.wk r (P.wk.and (Assn.eqTop v.lg)) δ) :
    CEffReg Es L (.let_ v r) P δ :=
  _root_.SSA.Designated.SC.CEffReg.proof_let_ h

theorem _root_.SSA.Designated.SC.CEffReg.letpair {A B : S.Ty} {P : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.prod A B)} {δ : Fx}
    {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CEffReg Es L.wk.wk r (P.wk.wk.and (Assn.pairTop v.lg)) δ) :
    CEffReg Es L (.letpair v r) P δ :=
  _root_.SSA.Designated.SC.CEffReg.proof_letpair h

theorem _root_.SSA.Designated.SC.CEffReg.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx (.sum A B)}
    {δ : Fx}
    {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h₁ : CEffReg Es L.wk r₁ (P.wk.and (Assn.inlTop v.lg)) δ)
    (h₂ : CEffReg Es L.wk r₂ (P.wk.and (Assn.inrTop v.lg)) δ) :
    CEffReg Es L (.case v r₁ r₂) P δ :=
  _root_.SSA.Designated.SC.CEffReg.proof_case h₁ h₂

theorem _root_.SSA.Designated.SC.CEffReg.abort {P : CAssn T Γ} {δ : Fx} (v : Tm S .pure ξ.ctx .zero) :
    CEffReg Es L (.abort v) P δ := fun _ _ γ => (I.val v.lg γ).elim

/-- conseq -/
theorem _root_.SSA.Designated.SC.CEffReg.conseq {P P' : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ l .reg}
    (h : CEffReg Es L r P δ) (hP : P'.Entails P) : CEffReg Es L r P' δ :=
  fun π hπ γ q hq D hD hqD => h π hπ γ q (hP γ hq) D hD hqD

/-- sub-effect: a region with the predicates of `δ` has those of an effect above it. -/
theorem _root_.SSA.Designated.SC.CEffReg.subEff {P : CAssn T Γ} {δ δ' : Fx} {r : CTm T Γ ξ l .reg}
    (h : CEffReg Es L r P δ) (hle : δ.le δ') : CEffReg Es L r P δ' :=
  fun π hπ => h π (hle.has hπ)

theorem _root_.SSA.Designated.SC.CEffReg.narrow {L' : LTyR T.parts Γ l} {P : CAssn T Γ} {δ : Fx}
    {r : CTm T Γ ξ l .reg}
    (h : CEffReg Es L r P δ) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffReg Es L' r P δ :=
  fun π hπ γ q hq D hD hqD =>
    (h π hπ γ q hq D hD hqD).narrow (hL γ) fun e hne h1 => (hfx γ e hne).has h1

/-- The rule `∨`. -/
theorem _root_.SSA.Designated.SC.CEffReg.or {P P' : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ l .reg}
    (h : CEffReg Es L r P δ)
    (h' : CEffReg Es L r P' δ) : CEffReg Es L r (P.or P') δ :=
  fun π hπ γ q hq D hD hqD =>
    hq.elim (fun h1 => h π hπ γ q h1 D hD hqD) fun h1 => h' π hπ γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem _root_.SSA.Designated.SC.CEffReg.bot {δ : Fx} {r : CTm T Γ ξ l .reg} : CEffReg Es L r .bot δ :=
  fun _ _ _ _ hq => hq.elim

/-- frame -/
theorem _root_.SSA.Designated.SC.CEffReg.frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    {P : CAssn T Γ}
    {δ : Fx} {r : CTm T Γ ξ l .reg} (h : CEffReg Es L r P δ) (F : CAssn T Γ) :
    CEffReg Es (L.star F) r (P.star F) δ :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    exact (h π hπ γ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)).frame hW1 hLoc hf hj

/-- stoup-let, for a region: the region has the predicate, and each label that it reaches with the
predicate is checked. -/
theorem _root_.SSA.Designated.SC.CEffReg.slet (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k} {P : CAssn T Γ}
    {δ : Fx}
    {t : CTm T Γ ξ l (.lab k)} {r : CTm T Γ ξ k .reg} (ht : CEffLab Es L t M)
    (hr : CEffReg Es M r P δ) : CEffReg Es L (.slet t r) P δ :=
  fun π hπ γ q hq D hD hqD =>
    EffAt.bind hW1 (t.funSupports_den γ) hD hqD (hr π hπ γ q hq D hD hqD)
      fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD'

end Rules

end Ref

end SSA.Designated
