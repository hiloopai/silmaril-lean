module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffValid.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EffValid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffValid.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

variable (Es : EffSem I)

variable {Es}

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l} {π : Pred}

/-- Sequencing.  The second tree is `π`-safe from each part of an exit of the first whose effect
has `π`, knowing its names. -/
theorem EffAtRev.bind (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (hc : EffAtRev Es π M γ D c q)
    (hk : ∀ (x : I.lab k), (M.fx x).has π → ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸,
      supp γ ∪ supp x ⊆ D' → supp q'.1 ⊆ D' → EffAtRev Es π L γ D' (d x) q') :
    EffAtRev Es π L γ D (Tree.bind c d) q :=
  EffAtRev.proof_bind hW1 hd hD hq hc hk

/-- A stronger stoup: more at each exit, and each exit keeps the predicate. -/
theorem EffAtRev.narrow {L' : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAtRev Es π L γ D c q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e)
    (hfx : ∀ e, (L.at γ e).Nonempty → (L.fx e).has π → (L'.fx e).has π) :
    EffAtRev Es π L' γ D c q :=
  Machine.PiSafeRev.conseq h
    (fun _ y ⟨⟨O, hy, hro⟩, hπ⟩ => ⟨⟨O, hL y.1 hy, hro⟩, hfx y.1 ⟨_, hy⟩ hπ⟩)
    fun _ => subset_rfl

/-- The frame rule. -/
theorem EffAtRev.frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml}
    (h : EffAtRev Es π L γ D c q) {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    EffAtRev Es π (L.star F) γ D c qf :=
  EffAtRev.proof_frame hW1 hLoc h hf hj

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-! ### Label terms -/

/-- stoup-var -/
theorem CEffLabRev.stoup (L : LTyR T.parts Γ l) : CEffLabRev Es L .stoup L :=
  CEffLabRev.proof_stoup L

theorem CEffLabRev.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : CEffLabRev Es L t (.prod M₁ M₂)) :
    CEffLabRev Es L (.fst t) M₁ := fun π γ e hπ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h π γ (.inl e) hπ q hq D (by rw [e1]; exact hD) hqD

theorem CEffLabRev.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : CEffLabRev Es L t (.prod M₁ M₂)) :
    CEffLabRev Es L (.snd t) M₂ := fun π γ e hπ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h π γ (.inr e) hπ q hq D (by rw [e1]; exact hD) hqD

theorem CEffLabRev.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} (ht : CEffLabRev Es L t M₁)
    (hs : CEffLabRev Es L s M₂) : CEffLabRev Es L (.pair t s) (.prod M₁ M₂) :=
  CEffLabRev.proof_pair ht hs

theorem CEffLabRev.top : CEffLabRev Es L .top .top := fun _ _ e => e.elim

/-- ⇒-intro -/
theorem CEffLabRev.lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) l .reg} {φ : Fx}
    (h : CEffRegRev Es L.wk r P φ) : CEffLabRev Es L (.lam r) (.arr A P φ) :=
  CEffLabRev.proof_lam h

/-- sub: the assertion of a label is contravariant and its effect is covariant. -/
theorem CEffLabRev.sub {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : CEffLabRev Es L t M)
    (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e)
    (hfx : ∀ γ e, (M'.at γ e).Nonempty → (M.fx e).le (M'.fx e)) : CEffLabRev Es L t M' :=
  fun π γ e hπ q hq D hD hqD => h π γ e ((hfx γ e ⟨q, hq⟩).has hπ) q (hM γ e hq) D hD hqD

theorem CEffLabRev.narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : CEffLabRev Es L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffLabRev Es L' t M :=
  fun π γ e hπ q hq D hD hqD =>
    (h π γ e hπ q hq D hD hqD).narrow (hL γ) fun e hne h1 => (hfx γ e hne).has h1

theorem CEffLabRev.frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : CEffLabRev Es L t M) (F : CAssn T Γ) :
    CEffLabRev Es (L.star F) t (M.star F) :=
  CEffLabRev.proof_frame hW1 hLoc h F

/-- stoup-let, for a label term -/
theorem CEffLabRev.slet (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k} {K : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab k)} {s : CTm T Γ k (.lab k')} (ht : CEffLabRev Es L t M)
    (hs : CEffLabRev Es M s K) : CEffLabRev Es L (.slet t s) K := fun π γ e hπ q hq D hD hqD =>
  EffAtRev.bind hW1 (t.funSupports_den γ) (Finset.subset_union_left.trans hD) hqD
    (hs π γ e hπ q hq D hD hqD) fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD'

/-- fix: the body is checked against `M` assuming `M`. -/
theorem CEffLabRev.fix (hW1 : NomSepAlg.W1 𝔸 W) {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'}
    {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod k k') (.lab k')} (hs : CEffLabRev Es L s K)
    (ht : CEffLabRev Es (.prod K M) t M) : CEffLabRev Es L (.fix s t) M :=
  CEffLabRev.proof_fix hW1 hs ht

/-! ### Regions -/

/-- jump -/
theorem CEffRegRev.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ l (.lab (.arr A))} (h : CEffLabRev Es L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    CEffRegRev Es L (.app t v) (P.subst v) φ :=
  CEffRegRev.proof_app h v

theorem CEffRegRev.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ A} {δ : Fx}
    {r : CTm T (A :: Γ) l .reg} (h : CEffRegRev Es L.wk r (P.wk.and (Assn.eqTop v)) δ) :
    CEffRegRev Es L (.let_ v r) P δ :=
  CEffRegRev.proof_let_ h

theorem CEffRegRev.letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.prod A B)} {δ : Fx}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CEffRegRev Es L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) δ) :
    CEffRegRev Es L (.letpair v r) P δ :=
  CEffRegRev.proof_letpair h

theorem CEffRegRev.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.sum A B)} {δ : Fx}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h₁ : CEffRegRev Es L.wk r₁ (P.wk.and (Assn.inlTop v)) δ)
    (h₂ : CEffRegRev Es L.wk r₂ (P.wk.and (Assn.inrTop v)) δ) :
    CEffRegRev Es L (.case v r₁ r₂) P δ :=
  CEffRegRev.proof_case h₁ h₂

theorem CEffRegRev.abort {P : CAssn T Γ} {δ : Fx} (v : Tm S .pure Γ .zero) :
    CEffRegRev Es L (.abort v) P δ := fun _ _ γ => (I.val v γ).elim

/-- conseq -/
theorem CEffRegRev.conseq {P P' : CAssn T Γ} {δ : Fx} {r : CTm T Γ l .reg}
    (h : CEffRegRev Es L r P δ) (hP : P'.Entails P) : CEffRegRev Es L r P' δ :=
  fun π hπ γ q hq D hD hqD => h π hπ γ q (hP γ hq) D hD hqD

/-- sub-effect: a region with the predicates of `δ` has those of an effect above it. -/
theorem CEffRegRev.subEff {P : CAssn T Γ} {δ δ' : Fx} {r : CTm T Γ l .reg}
    (h : CEffRegRev Es L r P δ) (hle : δ.le δ') : CEffRegRev Es L r P δ' :=
  fun π hπ => h π (hle.has hπ)

theorem CEffRegRev.narrow {L' : LTyR T.parts Γ l} {P : CAssn T Γ} {δ : Fx} {r : CTm T Γ l .reg}
    (h : CEffRegRev Es L r P δ) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffRegRev Es L' r P δ :=
  fun π hπ γ q hq D hD hqD =>
    (h π hπ γ q hq D hD hqD).narrow (hL γ) fun e hne h1 => (hfx γ e hne).has h1

/-- The rule `∨`. -/
theorem CEffRegRev.or {P P' : CAssn T Γ} {δ : Fx} {r : CTm T Γ l .reg} (h : CEffRegRev Es L r P δ)
    (h' : CEffRegRev Es L r P' δ) : CEffRegRev Es L r (P.or P') δ :=
  fun π hπ γ q hq D hD hqD =>
    hq.elim (fun h1 => h π hπ γ q h1 D hD hqD) fun h1 => h' π hπ γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CEffRegRev.bot {δ : Fx} {r : CTm T Γ l .reg} : CEffRegRev Es L r .bot δ :=
  fun _ _ _ _ hq => hq.elim

/-- frame -/
theorem CEffRegRev.frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a) {P : CAssn T Γ}
    {δ : Fx} {r : CTm T Γ l .reg} (h : CEffRegRev Es L r P δ) (F : CAssn T Γ) :
    CEffRegRev Es (L.star F) r (P.star F) δ :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    exact (h π hπ γ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)).frame hW1 hLoc hf hj

/-- stoup-let, for a region: the region has the predicate, and each label that it reaches with the
predicate is checked. -/
theorem CEffRegRev.slet (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k} {P : CAssn T Γ} {δ : Fx}
    {t : CTm T Γ l (.lab k)} {r : CTm T Γ k .reg} (ht : CEffLabRev Es L t M)
    (hr : CEffRegRev Es M r P δ) : CEffRegRev Es L (.slet t r) P δ :=
  fun π hπ γ q hq D hD hqD =>
    EffAtRev.bind hW1 (t.funSupports_den γ) hD hqD (hr π hπ γ q hq D hD hqD)
      fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD'

end Rules

end Ref

end SSA
