module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Valid.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.Valid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Valid.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- At an exit the names of the part are known, if they are at the start. -/
theorem SafeAtRev.names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (h : SafeAtRev L γ D c q)
    (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) :
    I.Mt.SafeDRev T.sem (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D c q.1 :=
  SafeAtRev.proof_names hE hW1 h hD hq

/-- Sequencing.  The second tree is safe from each part of an exit of the first, knowing its
names. -/
theorem SafeAtRev.bind (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (hc : SafeAtRev M γ D c q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → SafeAtRev L γ D' (d x) q') :
    SafeAtRev L γ D (Tree.bind c d) q :=
  SafeAtRev.proof_bind hE hW1 hd hD hq hc hk

/-- A stronger stoup. -/
theorem SafeAtRev.narrow {L' : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : SafeAtRev L γ D c q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) :
    SafeAtRev L' γ D c q :=
  Machine.SafeDRev.conseq h (fun _ y ⟨O, hy⟩ => ⟨O, hL y.1 hy⟩) fun _ => subset_rfl

/-- The frame rule. -/
theorem SafeAtRev.frame {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml}
    (h : SafeAtRev L γ D c q) {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    SafeAtRev (L.star F) γ D c qf :=
  SafeAtRev.proof_frame h hf hj

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-! ### Label terms -/

/-- stoup-var -/
theorem CValidLabRev.stoup (L : LTyR T.parts Γ l) : CValidLabRev L .stoup L :=
  CValidLabRev.proof_stoup L

theorem CValidLabRev.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : CValidLabRev L t (.prod M₁ M₂)) :
    CValidLabRev L (.fst t) M₁ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLabRev.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : CValidLabRev L t (.prod M₁ M₂)) :
    CValidLabRev L (.snd t) M₂ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLabRev.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} (ht : CValidLabRev L t M₁)
    (hs : CValidLabRev L s M₂) : CValidLabRev L (.pair t s) (.prod M₁ M₂) :=
  CValidLabRev.proof_pair ht hs

theorem CValidLabRev.top : CValidLabRev L .top .top := fun _ e => e.elim

/-- ⇒-intro -/
theorem CValidLabRev.lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) l .reg} (φ : Fx)
    (h : CValidRegRev L.wk r P) : CValidLabRev L (.lam r) (.arr A P φ) :=
  CValidLabRev.proof_lam φ h

/-- sub -/
theorem CValidLabRev.sub {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : CValidLabRev L t M)
    (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : CValidLabRev L t M' :=
  fun γ e q hq D hD hqD => h γ e q (hM γ e hq) D hD hqD

/-- meet -/
theorem CValidLabRev.meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : CValidLabRev L t M) (h' : CValidLabRev L t M') : CValidLabRev L t (M.meet M') :=
  fun γ e q hq D hD hqD => by
    rw [LTyR.at_meet] at hq
    exact hq.elim (fun h1 => h γ e q h1 D hD hqD) fun h1 => h' γ e q h1 D hD hqD

theorem CValidLabRev.narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : CValidLabRev L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    CValidLabRev L' t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).narrow (hL γ)

theorem CValidLabRev.frame (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : CValidLabRev L t M) (F : CAssn T Γ) :
    CValidLabRev (L.star F) t (M.star F) :=
  CValidLabRev.proof_frame hW1 h F

/-- stoup-let, for a label term -/
theorem CValidLabRev.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k} {K : LTyR T.parts Γ k'} {t : CTm T Γ l (.lab k)}
    {s : CTm T Γ k (.lab k')} (ht : CValidLabRev L t M) (hs : CValidLabRev M s K) :
    CValidLabRev L (.slet t s) K := fun γ e q hq D hD hqD =>
  SafeAtRev.bind hE hW1 (t.funSupports_den γ) (Finset.subset_union_left.trans hD) hqD
    (hs γ e q hq D hD hqD) fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

/-- fix: the body is checked against `M` assuming `M`. -/
theorem CValidLabRev.fix (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'} {s : CTm T Γ l (.lab k)}
    {t : CTm T Γ (.prod k k') (.lab k')} (hs : CValidLabRev L s K)
    (ht : CValidLabRev (.prod K M) t M) : CValidLabRev L (.fix s t) M :=
  CValidLabRev.proof_fix hE hW1 hs ht

/-! ### Regions -/

/-- jump -/
theorem CValidRegRev.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ l (.lab (.arr A))} (h : CValidLabRev L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    CValidRegRev L (.app t v) (P.subst v) :=
  CValidRegRev.proof_app h v

theorem CValidRegRev.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (h : CValidRegRev L.wk r (P.wk.and (Assn.eqTop v))) :
    CValidRegRev L (.let_ v r) P :=
  CValidRegRev.proof_let_ h

theorem CValidRegRev.letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CValidRegRev L.wk.wk r (P.wk.wk.and (Assn.pairTop v))) :
    CValidRegRev L (.letpair v r) P :=
  CValidRegRev.proof_letpair h

theorem CValidRegRev.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h₁ : CValidRegRev L.wk r₁ (P.wk.and (Assn.inlTop v)))
    (h₂ : CValidRegRev L.wk r₂ (P.wk.and (Assn.inrTop v))) :
    CValidRegRev L (.case v r₁ r₂) P :=
  CValidRegRev.proof_case h₁ h₂

theorem CValidRegRev.abort {P : CAssn T Γ} (v : Tm S .pure Γ .zero) :
    CValidRegRev L (.abort v) P := fun γ => (I.val v γ).elim

/-- conseq -/
theorem CValidRegRev.conseq {P P' : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidRegRev L r P)
    (hP : P'.Entails P) : CValidRegRev L r P' := fun γ q hq D hD hqD => h γ q (hP γ hq) D hD hqD

theorem CValidRegRev.narrow {L' : LTyR T.parts Γ l} {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (h : CValidRegRev L r P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : CValidRegRev L' r P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).narrow (hL γ)

/-- The rule `∨`. -/
theorem CValidRegRev.or {P P' : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidRegRev L r P)
    (h' : CValidRegRev L r P') : CValidRegRev L r (P.or P') :=
  fun γ q hq D hD hqD => hq.elim (fun h1 => h γ q h1 D hD hqD) fun h1 => h' γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CValidRegRev.bot {r : CTm T Γ l .reg} : CValidRegRev L r .bot := fun _ _ hq => hq.elim

/-- frame -/
theorem CValidRegRev.frame (hW1 : NomSepAlg.W1 𝔸 W) {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (h : CValidRegRev L r P) (F : CAssn T Γ) : CValidRegRev (L.star F) r (P.star F) :=
  fun γ q hq D hD hqD => by
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    exact (h γ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)).frame hf hj

/-- stoup-let, for a region -/
theorem CValidRegRev.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k} {P : CAssn T Γ} {t : CTm T Γ l (.lab k)} {r : CTm T Γ k .reg}
    (ht : CValidLabRev L t M) (hr : CValidRegRev M r P) : CValidRegRev L (.slet t r) P :=
  fun γ q hq D hD hqD =>
    SafeAtRev.bind hE hW1 (t.funSupports_den γ) hD hqD (hr γ q hq D hD hqD)
      fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

end Rules

end Ref

end SSA
