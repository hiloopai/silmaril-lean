module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.ValidTot.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.ValidTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ValidTot.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S}

theorem postT_wkD16 {A : S.Ty} {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env (A :: Γ)) (o : Obs)
    (O O' : Finset ℕ) : postTD16 (L.wk (A := A)) γ o O O' = postTD16 L γ.1 o O O' :=
  proof_postT_wkD16 L γ o O O'

/-- The postcondition of a region that goes on from an exit of another. -/
theorem postT_set_subsetD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (o : Obs)
    {O O' : Finset ℕ} (h : o = Obs.none → O' = O) (O'' : Finset ℕ) :
    postTD16 L γ (o.set O') O' O'' ⊆ postTD16 L γ o O O'' :=
  proof_postT_set_subsetD16 L γ o h O''

/-- The postcondition of a region is supported by the names of the environment. -/
theorem supports_postTD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (o : Obs)
    (O O' : Finset ℕ) : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (postTD16 L γ o O O') :=
  proof_supports_postTD16 L γ o O O'

section Laws

variable {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- Safety in the total mode is safety in the partial mode. -/
theorem SafeAtTD16.safeAt {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (h : SafeAtTD16 L γ D c q m O) : SafeAtD16 L γ D c q :=
  Machine.SafeDRev.conseq (Machine.SafeDTotRev.safeD h) (fun _ _ ⟨O', hy, _⟩ => ⟨O', hy⟩)
    fun _ _ ⟨_, hy⟩ => hy.elim

/-- forget-↓, for a region. -/
theorem CValidRegTD16.forget {P : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} (h : CValidRegTD16 L r P) :
    CValidRegD16 L r P := fun γ q hq D hD hqD => by
  obtain ⟨m, O, ha⟩ := exists_allows q.2
  exact (h γ q hq D hD hqD m O ha).safeAt

/-- forget-↓, for a label term. -/
theorem CValidLabTD16.forget {M : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)}
    (h : CValidLabTD16 L t M) : CValidLabD16 L t M := fun γ e q hq D hD hqD => by
  obtain ⟨m, O, ha⟩ := exists_allows q.2
  exact (h γ e q hq D hD hqD m O ha).safeAt

/-- At an exit the names of the part are known, if they are at the start. -/
theorem SafeAtTD16.names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (h : SafeAtTD16 L γ D c q m O) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) :
    I.Mt.SafeDTotRev True T.sem T.lvl (Machine.namesPostT (postTD16 L γ q.2 O)) (fun _ _ => ∅) D c q.1
      m O :=
  SafeAtTD16.proof_names hE hW1 h hD hq

/-- Sequencing.  The second tree is safe from each part of an exit of the first, knowing its
names, with the lockset of the exit. -/
theorem SafeAtTD16.bind (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyRD16 T.parts Γ k}
    {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (ha : q.2.Allows m O) (hc : SafeAtTD16 M γ D c q m O)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → ∀ O' : Finset ℕ, q'.2.Allows m O' → SafeAtTD16 L γ D' (d x) q' m O') :
    SafeAtTD16 L γ D (Tree.bind c d) q m O :=
  SafeAtTD16.proof_bind hE hW1 hd hD hq ha hc hk

/-- A stronger stoup. -/
theorem SafeAtTD16.narrow {L' : LTyRD16 T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (h : SafeAtTD16 L γ D c q m O) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) : SafeAtTD16 L' γ D c q m O :=
  Machine.SafeDTotRev.conseq h (fun _ _ y ⟨hy, h2⟩ => ⟨hL y.1 hy, h2⟩) fun _ _ => subset_rfl

/-- The frame rule. -/
theorem SafeAtTD16.frame {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ} (h : SafeAtTD16 L γ D c q m O)
    {F : CAssnD16 T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) (ha : qf.2.Allows m O) :
    SafeAtTD16 (L.star F) γ D c qf m O :=
  SafeAtTD16.proof_frame h hf hj ha

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-! ### Label terms -/

/-- stoup-var -/
theorem CValidLabTD16.stoup (L : LTyRD16 T.parts Γ l) : CValidLabTD16 L .stoup L :=
  CValidLabTD16.proof_stoup L

theorem CValidLabTD16.fst {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTmD16 T Γ l (.lab (.prod k k'))} (h : CValidLabTD16 L t (.prod M₁ M₂)) :
    CValidLabTD16 L (.fst t) M₁ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLabTD16.snd {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTmD16 T Γ l (.lab (.prod k k'))} (h : CValidLabTD16 L t (.prod M₁ M₂)) :
    CValidLabTD16 L (.snd t) M₂ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLabTD16.pair {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTmD16 T Γ l (.lab k)} {s : CTmD16 T Γ l (.lab k')} (ht : CValidLabTD16 L t M₁)
    (hs : CValidLabTD16 L s M₂) : CValidLabTD16 L (.pair t s) (.prod M₁ M₂) :=
  CValidLabTD16.proof_pair ht hs

theorem CValidLabTD16.top : CValidLabTD16 L .top .top := fun _ e => e.elim

/-- ⇒-intro -/
theorem CValidLabTD16.lam {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {r : CTmD16 T (A :: Γ) l .reg} (φ : Fx)
    (h : CValidRegTD16 L.wk r P) : CValidLabTD16 L (.lam r) (.arr A P φ) :=
  CValidLabTD16.proof_lam φ h

/-- sub -/
theorem CValidLabTD16.sub {M M' : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)}
    (h : CValidLabTD16 L t M) (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : CValidLabTD16 L t M' :=
  fun γ e q hq D hD hqD => h γ e q (hM γ e hq) D hD hqD

/-- meet -/
theorem CValidLabTD16.meet {M M' : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)}
    (h : CValidLabTD16 L t M) (h' : CValidLabTD16 L t M') : CValidLabTD16 L t (M.meet M') :=
  fun γ e q hq D hD hqD => by
    rw [LTyRD16.at_meet] at hq
    exact hq.elim (fun h1 => h γ e q h1 D hD hqD) fun h1 => h' γ e q h1 D hD hqD

theorem CValidLabTD16.narrow {L' : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    {t : CTmD16 T Γ l (.lab k)} (h : CValidLabTD16 L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    CValidLabTD16 L' t M := fun γ e q hq D hD hqD m O ha =>
  (h γ e q hq D hD hqD m O ha).narrow (hL γ)

theorem CValidLabTD16.frame (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyRD16 T.parts Γ k}
    {t : CTmD16 T Γ l (.lab k)} (h : CValidLabTD16 L t M) (F : CAssnD16 T Γ) :
    CValidLabTD16 (L.star F) t (M.star F) :=
  CValidLabTD16.proof_frame hW1 h F

/-- stoup-let, for a label term -/
theorem CValidLabTD16.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyRD16 T.parts Γ k} {K : LTyRD16 T.parts Γ k'} {t : CTmD16 T Γ l (.lab k)}
    {s : CTmD16 T Γ k (.lab k')} (ht : CValidLabTD16 L t M) (hs : CValidLabTD16 M s K) :
    CValidLabTD16 L (.slet t s) K :=
  CValidLabTD16.proof_slet hE hW1 ht hs

/-- fix↓.  The invariant has a variant in a well-founded order, and each back edge establishes it
at a smaller one.  The names of the variant are not known to the thread: the body is safe
knowing them, and they are forgotten.  So the invariant of the loop is `M` at a variant moved by
a permutation of names. -/
theorem CValidLabTD16.fix (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {O : S.Ty}
    {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'} {s : CTmD16 T Γ l (.lab k)}
    {t : CTmD16 T Γ (.prod k k') (.lab k')} (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : CValidLabTD16 L s K) (ht : CValidLabTD16 (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    CValidLabTD16 L (.fix s t) M.ex :=
  CValidLabTD16.proof_fix hE hW1 ρ hρ hwf hs ht

/-- The rule `∃` for a label term. -/
theorem CValidLabTD16.ex (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts (A :: Γ) k}
    (h : CValidLabTD16 L.wk t.wk M) : CValidLabTD16 L t M.ex :=
  CValidLabTD16.proof_ex hE hW1 h

/-! ### Regions -/

/-- jump -/
theorem CValidRegTD16.app {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    {t : CTmD16 T Γ l (.lab (.arr A))} (h : CValidLabTD16 L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    CValidRegTD16 L (.app t v) (P.subst v) :=
  CValidRegTD16.proof_app h v

theorem CValidRegTD16.let_ {A : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ A}
    {r : CTmD16 T (A :: Γ) l .reg} (h : CValidRegTD16 L.wk r (P.wk.and (AssnD16.eqTop v))) :
    CValidRegTD16 L (.let_ v r) P :=
  CValidRegTD16.proof_let_ h

theorem CValidRegTD16.letpair {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : CTmD16 T (B :: A :: Γ) l .reg}
    (h : CValidRegTD16 L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v))) :
    CValidRegTD16 L (.letpair v r) P :=
  CValidRegTD16.proof_letpair h

theorem CValidRegTD16.case {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTmD16 T (A :: Γ) l .reg} {r₂ : CTmD16 T (B :: Γ) l .reg}
    (h₁ : CValidRegTD16 L.wk r₁ (P.wk.and (AssnD16.inlTop v)))
    (h₂ : CValidRegTD16 L.wk r₂ (P.wk.and (AssnD16.inrTop v))) :
    CValidRegTD16 L (.case v r₁ r₂) P :=
  CValidRegTD16.proof_case h₁ h₂

theorem CValidRegTD16.abort {P : CAssnD16 T Γ} (v : Tm S .pure Γ .zero) :
    CValidRegTD16 L (.abort v) P := fun γ => (I.val v γ).elim

/-- conseq -/
theorem CValidRegTD16.conseq {P P' : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} (h : CValidRegTD16 L r P)
    (hP : P'.Entails P) : CValidRegTD16 L r P' := fun γ q hq D hD hqD => h γ q (hP γ hq) D hD hqD

theorem CValidRegTD16.narrow {L' : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg}
    (h : CValidRegTD16 L r P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : CValidRegTD16 L' r P :=
  fun γ q hq D hD hqD m O ha => (h γ q hq D hD hqD m O ha).narrow (hL γ)

/-- The rule `∨`. -/
theorem CValidRegTD16.or {P P' : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} (h : CValidRegTD16 L r P)
    (h' : CValidRegTD16 L r P') : CValidRegTD16 L r (P.or P') :=
  fun γ q hq D hD hqD => hq.elim (fun h1 => h γ q h1 D hD hqD) fun h1 => h' γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CValidRegTD16.bot {r : CTmD16 T Γ l .reg} : CValidRegTD16 L r .bot := fun _ _ hq => hq.elim

/-- frame -/
theorem CValidRegTD16.frame (hW1 : NomSepAlg.W1 𝔸 W) {P : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg}
    (h : CValidRegTD16 L r P) (F : CAssnD16 T Γ) : CValidRegTD16 (L.star F) r (P.star F) :=
  CValidRegTD16.proof_frame hW1 h F

/-- stoup-let, for a region -/
theorem CValidRegTD16.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyRD16 T.parts Γ k} {P : CAssnD16 T Γ} {t : CTmD16 T Γ l (.lab k)} {r : CTmD16 T Γ k .reg}
    (ht : CValidLabTD16 L t M) (hr : CValidRegTD16 M r P) : CValidRegTD16 L (.slet t r) P :=
  fun γ q hq D hD hqD m O ha =>
    SafeAtTD16.bind hE hW1 (t.funSupports_den γ) hD hqD ha (hr γ q hq D hD hqD m O ha)
      fun x q' hq' D' hD' hqD' O' ha' => ht γ x q' hq' D' hD' hqD' m O' ha'

/-- The rule `∃` for a region. -/
theorem CValidRegTD16.ex (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    {r : CTmD16 T Γ l .reg} {P : CAssnD16 T (A :: Γ)} (h : CValidRegTD16 L.wk r.wk P) :
    CValidRegTD16 L r P.ex :=
  CValidRegTD16.proof_ex hE hW1 h

end Rules

end Ref

end SSA
