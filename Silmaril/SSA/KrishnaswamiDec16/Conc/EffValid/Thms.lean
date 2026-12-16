module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffValid.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EffValid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffValid.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S}

/-- The lockset of the token can be set, for a predicate other than `ro`; for `ro` it is set to
what it was. -/
theorem postE_setD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (o : Obs) (O : Finset ℕ)
    (π : Pred) (hO : π = .ro → o.set O = o) : postED16 L γ (o.set O) π = postED16 L γ o π :=
  proof_postE_setD16 L γ o O π hO

theorem postE_wkD16 {A : S.Ty} {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env (A :: Γ)) (o : Obs)
    (π : Pred) : postED16 (L.wk (A := A)) γ o π = postED16 L γ.1 o π :=
  proof_postE_wkD16 L γ o π

variable (Es : EffSemD16 I)

variable {Es}

section Laws

variable {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l} {π : Pred}

/-- At an exit the names of the part are known, if they are at the start. -/
theorem EffAtD16.names (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAtD16 Es π L γ D c q) (hq : supp q.1 ⊆ D) :
    I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π)
      (fun D => {y | y ∈ postED16 L γ q.2 π ∧ supp y.2 ⊆ D}) (fun _ => ∅) D c q.1 :=
  EffAtD16.proof_names hW1 h hq

/-- Sequencing.  The second tree is `π`-safe from each part of an exit of the first whose effect
has `π`, knowing its names. -/
theorem EffAtD16.bind (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyRD16 T.parts Γ k} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (hc : EffAtD16 Es π M γ D c q)
    (hk : ∀ (x : I.lab k), (M.fx x).has π → ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸,
      supp γ ∪ supp x ⊆ D' → supp q'.1 ⊆ D' → EffAtD16 Es π L γ D' (d x) q') :
    EffAtD16 Es π L γ D (Tree.bind c d) q :=
  EffAtD16.proof_bind hW1 hd hD hq hc hk

/-- A stronger stoup: more at each exit, and each exit keeps the predicate. -/
theorem EffAtD16.narrow {L' : LTyRD16 T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAtD16 Es π L γ D c q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e)
    (hfx : ∀ e, (L.at γ e).Nonempty → (L.fx e).has π → (L'.fx e).has π) :
    EffAtD16 Es π L' γ D c q :=
  Machine.PiSafeRev.conseq h
    (fun _ y ⟨⟨O, hy, hro⟩, hπ⟩ => ⟨⟨O, hL y.1 hy, hro⟩, hfx y.1 ⟨_, hy⟩ hπ⟩)
    fun _ => subset_rfl

/-- The frame rule. -/
theorem EffAtD16.frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml}
    (h : EffAtD16 Es π L γ D c q) {F : CAssnD16 T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    EffAtD16 Es π (L.star F) γ D c qf :=
  EffAtD16.proof_frame hW1 hLoc h hf hj

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-! ### Label terms -/

/-- stoup-var -/
theorem CEffLabD16.stoup (L : LTyRD16 T.parts Γ l) : CEffLabD16 Es L .stoup L :=
  CEffLabD16.proof_stoup L

theorem CEffLabD16.fst {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTmD16 T Γ l (.lab (.prod k k'))} (h : CEffLabD16 Es L t (.prod M₁ M₂)) :
    CEffLabD16 Es L (.fst t) M₁ := fun π γ e hπ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h π γ (.inl e) hπ q hq D (by rw [e1]; exact hD) hqD

theorem CEffLabD16.snd {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTmD16 T Γ l (.lab (.prod k k'))} (h : CEffLabD16 Es L t (.prod M₁ M₂)) :
    CEffLabD16 Es L (.snd t) M₂ := fun π γ e hπ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h π γ (.inr e) hπ q hq D (by rw [e1]; exact hD) hqD

theorem CEffLabD16.pair {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTmD16 T Γ l (.lab k)} {s : CTmD16 T Γ l (.lab k')} (ht : CEffLabD16 Es L t M₁)
    (hs : CEffLabD16 Es L s M₂) : CEffLabD16 Es L (.pair t s) (.prod M₁ M₂) :=
  CEffLabD16.proof_pair ht hs

theorem CEffLabD16.top : CEffLabD16 Es L .top .top := fun _ _ e => e.elim

/-- ⇒-intro -/
theorem CEffLabD16.lam {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {r : CTmD16 T (A :: Γ) l .reg} {φ : Fx}
    (h : CEffRegD16 Es L.wk r P φ) : CEffLabD16 Es L (.lam r) (.arr A P φ) :=
  CEffLabD16.proof_lam h

/-- sub: the assertion of a label is contravariant and its effect is covariant. -/
theorem CEffLabD16.sub {M M' : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)} (h : CEffLabD16 Es L t M)
    (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e)
    (hfx : ∀ γ e, (M'.at γ e).Nonempty → (M.fx e).le (M'.fx e)) : CEffLabD16 Es L t M' :=
  fun π γ e hπ q hq D hD hqD => h π γ e ((hfx γ e ⟨q, hq⟩).has hπ) q (hM γ e hq) D hD hqD

theorem CEffLabD16.narrow {L' : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    {t : CTmD16 T Γ l (.lab k)} (h : CEffLabD16 Es L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffLabD16 Es L' t M :=
  fun π γ e hπ q hq D hD hqD =>
    (h π γ e hπ q hq D hD hqD).narrow (hL γ) fun e hne h1 => (hfx γ e hne).has h1

theorem CEffLabD16.frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    {M : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)} (h : CEffLabD16 Es L t M) (F : CAssnD16 T Γ) :
    CEffLabD16 Es (L.star F) t (M.star F) :=
  CEffLabD16.proof_frame hW1 hLoc h F

/-- stoup-let, for a label term -/
theorem CEffLabD16.slet (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyRD16 T.parts Γ k} {K : LTyRD16 T.parts Γ k'}
    {t : CTmD16 T Γ l (.lab k)} {s : CTmD16 T Γ k (.lab k')} (ht : CEffLabD16 Es L t M)
    (hs : CEffLabD16 Es M s K) : CEffLabD16 Es L (.slet t s) K := fun π γ e hπ q hq D hD hqD =>
  EffAtD16.bind hW1 (t.funSupports_den γ) (Finset.subset_union_left.trans hD) hqD
    (hs π γ e hπ q hq D hD hqD) fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD'

/-- fix: the body is checked against `M` assuming `M`. -/
theorem CEffLabD16.fix (hW1 : NomSepAlg.W1 𝔸 W) {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ k'}
    {s : CTmD16 T Γ l (.lab k)} {t : CTmD16 T Γ (.prod k k') (.lab k')} (hs : CEffLabD16 Es L s K)
    (ht : CEffLabD16 Es (.prod K M) t M) : CEffLabD16 Es L (.fix s t) M :=
  CEffLabD16.proof_fix hW1 hs ht

/-! ### Regions -/

/-- jump -/
theorem CEffRegD16.app {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    {t : CTmD16 T Γ l (.lab (.arr A))} (h : CEffLabD16 Es L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    CEffRegD16 Es L (.app t v) (P.subst v) φ :=
  CEffRegD16.proof_app h v

theorem CEffRegD16.let_ {A : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ A} {δ : Fx}
    {r : CTmD16 T (A :: Γ) l .reg} (h : CEffRegD16 Es L.wk r (P.wk.and (AssnD16.eqTop v)) δ) :
    CEffRegD16 Es L (.let_ v r) P δ :=
  CEffRegD16.proof_let_ h

theorem CEffRegD16.letpair {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ (.prod A B)} {δ : Fx}
    {r : CTmD16 T (B :: A :: Γ) l .reg}
    (h : CEffRegD16 Es L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v)) δ) :
    CEffRegD16 Es L (.letpair v r) P δ :=
  CEffRegD16.proof_letpair h

theorem CEffRegD16.case {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ (.sum A B)} {δ : Fx}
    {r₁ : CTmD16 T (A :: Γ) l .reg} {r₂ : CTmD16 T (B :: Γ) l .reg}
    (h₁ : CEffRegD16 Es L.wk r₁ (P.wk.and (AssnD16.inlTop v)) δ)
    (h₂ : CEffRegD16 Es L.wk r₂ (P.wk.and (AssnD16.inrTop v)) δ) :
    CEffRegD16 Es L (.case v r₁ r₂) P δ :=
  CEffRegD16.proof_case h₁ h₂

theorem CEffRegD16.abort {P : CAssnD16 T Γ} {δ : Fx} (v : Tm S .pure Γ .zero) :
    CEffRegD16 Es L (.abort v) P δ := fun _ _ γ => (I.val v γ).elim

/-- conseq -/
theorem CEffRegD16.conseq {P P' : CAssnD16 T Γ} {δ : Fx} {r : CTmD16 T Γ l .reg}
    (h : CEffRegD16 Es L r P δ) (hP : P'.Entails P) : CEffRegD16 Es L r P' δ :=
  fun π hπ γ q hq D hD hqD => h π hπ γ q (hP γ hq) D hD hqD

/-- sub-effect: a region with the predicates of `δ` has those of an effect above it. -/
theorem CEffRegD16.subEff {P : CAssnD16 T Γ} {δ δ' : Fx} {r : CTmD16 T Γ l .reg}
    (h : CEffRegD16 Es L r P δ) (hle : δ.le δ') : CEffRegD16 Es L r P δ' :=
  fun π hπ => h π (hle.has hπ)

theorem CEffRegD16.narrow {L' : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {δ : Fx} {r : CTmD16 T Γ l .reg}
    (h : CEffRegD16 Es L r P δ) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffRegD16 Es L' r P δ :=
  fun π hπ γ q hq D hD hqD =>
    (h π hπ γ q hq D hD hqD).narrow (hL γ) fun e hne h1 => (hfx γ e hne).has h1

/-- The rule `∨`. -/
theorem CEffRegD16.or {P P' : CAssnD16 T Γ} {δ : Fx} {r : CTmD16 T Γ l .reg} (h : CEffRegD16 Es L r P δ)
    (h' : CEffRegD16 Es L r P' δ) : CEffRegD16 Es L r (P.or P') δ :=
  fun π hπ γ q hq D hD hqD =>
    hq.elim (fun h1 => h π hπ γ q h1 D hD hqD) fun h1 => h' π hπ γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CEffRegD16.bot {δ : Fx} {r : CTmD16 T Γ l .reg} : CEffRegD16 Es L r .bot δ :=
  fun _ _ _ _ hq => hq.elim

/-- frame -/
theorem CEffRegD16.frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a) {P : CAssnD16 T Γ}
    {δ : Fx} {r : CTmD16 T Γ l .reg} (h : CEffRegD16 Es L r P δ) (F : CAssnD16 T Γ) :
    CEffRegD16 Es (L.star F) r (P.star F) δ :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    exact (h π hπ γ q₁ hq₁ D hD ((supp_left_of_joinD16 hW1 hj).trans hqD)).frame hW1 hLoc hf hj

/-- stoup-let, for a region: the region has the predicate, and each label that it reaches with the
predicate is checked. -/
theorem CEffRegD16.slet (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyRD16 T.parts Γ k} {P : CAssnD16 T Γ} {δ : Fx}
    {t : CTmD16 T Γ l (.lab k)} {r : CTmD16 T Γ k .reg} (ht : CEffLabD16 Es L t M)
    (hr : CEffRegD16 Es M r P δ) : CEffRegD16 Es L (.slet t r) P δ :=
  fun π hπ γ q hq D hD hqD =>
    EffAtD16.bind hW1 (t.funSupports_den γ) hD hqD (hr π hπ γ q hq D hD hqD)
      fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD'

end Rules

end Ref

end SSA
