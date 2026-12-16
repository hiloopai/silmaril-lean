module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Valid.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.Valid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Valid.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S}

section Laws

variable {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- At an exit the names of the part are known, if they are at the start. -/
theorem SafeAtD16.names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (h : SafeAtD16 L γ D c q)
    (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) :
    I.Mt.SafeDRev T.sem (Machine.namesPost (postDD16 L γ q.2)) (fun _ => ∅) D c q.1 :=
  SafeAtD16.proof_names hE hW1 h hD hq

/-- Sequencing.  The second tree is safe from each part of an exit of the first, knowing its
names. -/
theorem SafeAtD16.bind (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyRD16 T.parts Γ k}
    {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (hc : SafeAtD16 M γ D c q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → SafeAtD16 L γ D' (d x) q') :
    SafeAtD16 L γ D (Tree.bind c d) q :=
  SafeAtD16.proof_bind hE hW1 hd hD hq hc hk

/-- A stronger stoup. -/
theorem SafeAtD16.narrow {L' : LTyRD16 T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : SafeAtD16 L γ D c q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) :
    SafeAtD16 L' γ D c q :=
  Machine.SafeDRev.conseq h (fun _ y ⟨O, hy⟩ => ⟨O, hL y.1 hy⟩) fun _ => subset_rfl

/-- The frame rule. -/
theorem SafeAtD16.frame {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml}
    (h : SafeAtD16 L γ D c q) {F : CAssnD16 T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    SafeAtD16 (L.star F) γ D c qf :=
  SafeAtD16.proof_frame h hf hj

/-- The names of one side of a join are names of the whole. -/
theorem supp_left_of_joinD16 (hW1 : NomSepAlg.W1 𝔸 W) {q f qf : LPart 𝔸 W T.Fml}
    (hj : Join q f qf) : supp (𝔸 := 𝔸) q.1 ⊆ supp qf.1 :=
  proof_supp_left_of_joinD16 hW1 hj

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-! ### Label terms -/

/-- stoup-var -/
theorem CValidLabD16.stoup (L : LTyRD16 T.parts Γ l) : CValidLabD16 L .stoup L :=
  CValidLabD16.proof_stoup L

theorem CValidLabD16.fst {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTmD16 T Γ l (.lab (.prod k k'))} (h : CValidLabD16 L t (.prod M₁ M₂)) :
    CValidLabD16 L (.fst t) M₁ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLabD16.snd {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTmD16 T Γ l (.lab (.prod k k'))} (h : CValidLabD16 L t (.prod M₁ M₂)) :
    CValidLabD16 L (.snd t) M₂ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLabD16.pair {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTmD16 T Γ l (.lab k)} {s : CTmD16 T Γ l (.lab k')} (ht : CValidLabD16 L t M₁)
    (hs : CValidLabD16 L s M₂) : CValidLabD16 L (.pair t s) (.prod M₁ M₂) :=
  CValidLabD16.proof_pair ht hs

theorem CValidLabD16.top : CValidLabD16 L .top .top := fun _ e => e.elim

/-- ⇒-intro -/
theorem CValidLabD16.lam {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {r : CTmD16 T (A :: Γ) l .reg} (φ : Fx)
    (h : CValidRegD16 L.wk r P) : CValidLabD16 L (.lam r) (.arr A P φ) :=
  CValidLabD16.proof_lam φ h

/-- sub -/
theorem CValidLabD16.sub {M M' : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)} (h : CValidLabD16 L t M)
    (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : CValidLabD16 L t M' :=
  fun γ e q hq D hD hqD => h γ e q (hM γ e hq) D hD hqD

/-- meet -/
theorem CValidLabD16.meet {M M' : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)}
    (h : CValidLabD16 L t M) (h' : CValidLabD16 L t M') : CValidLabD16 L t (M.meet M') :=
  fun γ e q hq D hD hqD => by
    rw [LTyRD16.at_meet] at hq
    exact hq.elim (fun h1 => h γ e q h1 D hD hqD) fun h1 => h' γ e q h1 D hD hqD

theorem CValidLabD16.narrow {L' : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    {t : CTmD16 T Γ l (.lab k)} (h : CValidLabD16 L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    CValidLabD16 L' t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).narrow (hL γ)

theorem CValidLabD16.frame (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyRD16 T.parts Γ k}
    {t : CTmD16 T Γ l (.lab k)} (h : CValidLabD16 L t M) (F : CAssnD16 T Γ) :
    CValidLabD16 (L.star F) t (M.star F) :=
  CValidLabD16.proof_frame hW1 h F

/-- stoup-let, for a label term -/
theorem CValidLabD16.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyRD16 T.parts Γ k} {K : LTyRD16 T.parts Γ k'} {t : CTmD16 T Γ l (.lab k)}
    {s : CTmD16 T Γ k (.lab k')} (ht : CValidLabD16 L t M) (hs : CValidLabD16 M s K) :
    CValidLabD16 L (.slet t s) K := fun γ e q hq D hD hqD =>
  SafeAtD16.bind hE hW1 (t.funSupports_den γ) (Finset.subset_union_left.trans hD) hqD
    (hs γ e q hq D hD hqD) fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

/-- fix: the body is checked against `M` assuming `M`. -/
theorem CValidLabD16.fix (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ k'} {s : CTmD16 T Γ l (.lab k)}
    {t : CTmD16 T Γ (.prod k k') (.lab k')} (hs : CValidLabD16 L s K)
    (ht : CValidLabD16 (.prod K M) t M) : CValidLabD16 L (.fix s t) M :=
  CValidLabD16.proof_fix hE hW1 hs ht

/-! ### Regions -/

/-- jump -/
theorem CValidRegD16.app {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    {t : CTmD16 T Γ l (.lab (.arr A))} (h : CValidLabD16 L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    CValidRegD16 L (.app t v) (P.subst v) :=
  CValidRegD16.proof_app h v

theorem CValidRegD16.let_ {A : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ A}
    {r : CTmD16 T (A :: Γ) l .reg} (h : CValidRegD16 L.wk r (P.wk.and (AssnD16.eqTop v))) :
    CValidRegD16 L (.let_ v r) P :=
  CValidRegD16.proof_let_ h

theorem CValidRegD16.letpair {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : CTmD16 T (B :: A :: Γ) l .reg}
    (h : CValidRegD16 L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v))) :
    CValidRegD16 L (.letpair v r) P :=
  CValidRegD16.proof_letpair h

theorem CValidRegD16.case {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTmD16 T (A :: Γ) l .reg} {r₂ : CTmD16 T (B :: Γ) l .reg}
    (h₁ : CValidRegD16 L.wk r₁ (P.wk.and (AssnD16.inlTop v)))
    (h₂ : CValidRegD16 L.wk r₂ (P.wk.and (AssnD16.inrTop v))) :
    CValidRegD16 L (.case v r₁ r₂) P :=
  CValidRegD16.proof_case h₁ h₂

theorem CValidRegD16.abort {P : CAssnD16 T Γ} (v : Tm S .pure Γ .zero) :
    CValidRegD16 L (.abort v) P := fun γ => (I.val v γ).elim

/-- conseq -/
theorem CValidRegD16.conseq {P P' : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} (h : CValidRegD16 L r P)
    (hP : P'.Entails P) : CValidRegD16 L r P' := fun γ q hq D hD hqD => h γ q (hP γ hq) D hD hqD

theorem CValidRegD16.narrow {L' : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg}
    (h : CValidRegD16 L r P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : CValidRegD16 L' r P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).narrow (hL γ)

/-- The rule `∨`. -/
theorem CValidRegD16.or {P P' : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} (h : CValidRegD16 L r P)
    (h' : CValidRegD16 L r P') : CValidRegD16 L r (P.or P') :=
  fun γ q hq D hD hqD => hq.elim (fun h1 => h γ q h1 D hD hqD) fun h1 => h' γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CValidRegD16.bot {r : CTmD16 T Γ l .reg} : CValidRegD16 L r .bot := fun _ _ hq => hq.elim

/-- frame -/
theorem CValidRegD16.frame (hW1 : NomSepAlg.W1 𝔸 W) {P : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg}
    (h : CValidRegD16 L r P) (F : CAssnD16 T Γ) : CValidRegD16 (L.star F) r (P.star F) :=
  fun γ q hq D hD hqD => by
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    exact (h γ q₁ hq₁ D hD ((supp_left_of_joinD16 hW1 hj).trans hqD)).frame hf hj

/-- stoup-let, for a region -/
theorem CValidRegD16.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyRD16 T.parts Γ k} {P : CAssnD16 T Γ} {t : CTmD16 T Γ l (.lab k)} {r : CTmD16 T Γ k .reg}
    (ht : CValidLabD16 L t M) (hr : CValidRegD16 M r P) : CValidRegD16 L (.slet t r) P :=
  fun γ q hq D hD hqD =>
    SafeAtD16.bind hE hW1 (t.funSupports_den γ) hD hqD (hr γ q hq D hD hqD)
      fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

end Rules

end Ref

end SSA
