module

public import Silmaril.SSA.Krishnaswami.Conc.Valid.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.Valid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Valid.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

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
theorem SafeAt.names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (h : SafeAt L γ D c q)
    (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) :
    I.Mt.SafeD T.sem (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D c q.1 :=
  SafeAt.proof_names hE hW1 h hD hq

/-- Sequencing.  The second tree is safe from each part of an exit of the first, knowing its
names. -/
theorem SafeAt.bind (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (hc : SafeAt M γ D c q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → SafeAt L γ D' (d x) q') :
    SafeAt L γ D (Tree.bind c d) q :=
  SafeAt.proof_bind hE hW1 hd hD hq hc hk

/-- A stronger stoup. -/
theorem SafeAt.narrow {L' : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : SafeAt L γ D c q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) :
    SafeAt L' γ D c q :=
  Machine.SafeD.conseq h (fun _ y ⟨O, hy⟩ => ⟨O, hL y.1 hy⟩) fun _ => subset_rfl

/-- The frame rule. -/
theorem SafeAt.frame {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml}
    (h : SafeAt L γ D c q) {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    SafeAt (L.star F) γ D c qf :=
  SafeAt.proof_frame h hf hj

/-- The names of one side of a join are names of the whole. -/
theorem supp_left_of_join (hW1 : NomSepAlg.W1 𝔸 W) {q f qf : LPart 𝔸 W T.Fml}
    (hj : Join q f qf) : supp (𝔸 := 𝔸) q.1 ⊆ supp qf.1 :=
  proof_supp_left_of_join hW1 hj

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-! ### Label terms -/

/-- stoup-var -/
theorem CValidLab.stoup (L : LTyR T.parts Γ l) : CValidLab L .stoup L :=
  CValidLab.proof_stoup L

theorem CValidLab.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : CValidLab L t (.prod M₁ M₂)) :
    CValidLab L (.fst t) M₁ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLab.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : CValidLab L t (.prod M₁ M₂)) :
    CValidLab L (.snd t) M₂ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLab.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} (ht : CValidLab L t M₁)
    (hs : CValidLab L s M₂) : CValidLab L (.pair t s) (.prod M₁ M₂) :=
  CValidLab.proof_pair ht hs

theorem CValidLab.top : CValidLab L .top .top := fun _ e => e.elim

/-- ⇒-intro -/
theorem CValidLab.lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) l .reg} (φ : Fx)
    (h : CValidReg L.wk r P) : CValidLab L (.lam r) (.arr A P φ) :=
  CValidLab.proof_lam φ h

/-- sub -/
theorem CValidLab.sub {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : CValidLab L t M)
    (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : CValidLab L t M' :=
  fun γ e q hq D hD hqD => h γ e q (hM γ e hq) D hD hqD

/-- meet -/
theorem CValidLab.meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : CValidLab L t M) (h' : CValidLab L t M') : CValidLab L t (M.meet M') :=
  fun γ e q hq D hD hqD => by
    rw [LTyR.at_meet] at hq
    exact hq.elim (fun h1 => h γ e q h1 D hD hqD) fun h1 => h' γ e q h1 D hD hqD

theorem CValidLab.narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : CValidLab L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    CValidLab L' t M := fun γ e q hq D hD hqD => (h γ e q hq D hD hqD).narrow (hL γ)

theorem CValidLab.frame (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : CValidLab L t M) (F : CAssn T Γ) :
    CValidLab (L.star F) t (M.star F) :=
  CValidLab.proof_frame hW1 h F

/-- stoup-let, for a label term -/
theorem CValidLab.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k} {K : LTyR T.parts Γ k'} {t : CTm T Γ l (.lab k)}
    {s : CTm T Γ k (.lab k')} (ht : CValidLab L t M) (hs : CValidLab M s K) :
    CValidLab L (.slet t s) K := fun γ e q hq D hD hqD =>
  SafeAt.bind hE hW1 (t.funSupports_den γ) (Finset.subset_union_left.trans hD) hqD
    (hs γ e q hq D hD hqD) fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

/-- fix: the body is checked against `M` assuming `M`. -/
theorem CValidLab.fix (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'} {s : CTm T Γ l (.lab k)}
    {t : CTm T Γ (.prod k k') (.lab k')} (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) : CValidLab L (.fix s t) M :=
  CValidLab.proof_fix hE hW1 hs ht

/-! ### Regions -/

/-- jump -/
theorem CValidReg.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ l (.lab (.arr A))} (h : CValidLab L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    CValidReg L (.app t v) (P.subst v) :=
  CValidReg.proof_app h v

theorem CValidReg.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (h : CValidReg L.wk r (P.wk.and (Assn.eqTop v))) :
    CValidReg L (.let_ v r) P :=
  CValidReg.proof_let_ h

theorem CValidReg.letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CValidReg L.wk.wk r (P.wk.wk.and (Assn.pairTop v))) :
    CValidReg L (.letpair v r) P :=
  CValidReg.proof_letpair h

theorem CValidReg.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h₁ : CValidReg L.wk r₁ (P.wk.and (Assn.inlTop v)))
    (h₂ : CValidReg L.wk r₂ (P.wk.and (Assn.inrTop v))) :
    CValidReg L (.case v r₁ r₂) P :=
  CValidReg.proof_case h₁ h₂

theorem CValidReg.abort {P : CAssn T Γ} (v : Tm S .pure Γ .zero) :
    CValidReg L (.abort v) P := fun γ => (I.val v γ).elim

/-- conseq -/
theorem CValidReg.conseq {P P' : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidReg L r P)
    (hP : P'.Entails P) : CValidReg L r P' := fun γ q hq D hD hqD => h γ q (hP γ hq) D hD hqD

theorem CValidReg.narrow {L' : LTyR T.parts Γ l} {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (h : CValidReg L r P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : CValidReg L' r P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).narrow (hL γ)

/-- The rule `∨`. -/
theorem CValidReg.or {P P' : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidReg L r P)
    (h' : CValidReg L r P') : CValidReg L r (P.or P') :=
  fun γ q hq D hD hqD => hq.elim (fun h1 => h γ q h1 D hD hqD) fun h1 => h' γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CValidReg.bot {r : CTm T Γ l .reg} : CValidReg L r .bot := fun _ _ hq => hq.elim

/-- frame -/
theorem CValidReg.frame (hW1 : NomSepAlg.W1 𝔸 W) {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (h : CValidReg L r P) (F : CAssn T Γ) : CValidReg (L.star F) r (P.star F) :=
  fun γ q hq D hD hqD => by
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    exact (h γ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)).frame hf hj

/-- stoup-let, for a region -/
theorem CValidReg.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k} {P : CAssn T Γ} {t : CTm T Γ l (.lab k)} {r : CTm T Γ k .reg}
    (ht : CValidLab L t M) (hr : CValidReg M r P) : CValidReg L (.slet t r) P :=
  fun γ q hq D hD hqD =>
    SafeAt.bind hE hW1 (t.funSupports_den γ) hD hqD (hr γ q hq D hD hqD)
      fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

end Rules

end Ref

end SSA
