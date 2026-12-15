module

public import Silmaril.SSA.Krishnaswami.Conc.ValidTot.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.ValidTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ValidTot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

theorem postT_wk {A : S.Ty} {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env (A :: Γ)) (o : Obs)
    (O O' : Finset ℕ) : postT (L.wk (A := A)) γ o O O' = postT L γ.1 o O O' :=
  proof_postT_wk L γ o O O'

/-- The postcondition of a region that goes on from an exit of another. -/
theorem postT_set_subset {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs)
    {O O' : Finset ℕ} (h : o = Obs.none → O' = O) (O'' : Finset ℕ) :
    postT L γ (o.set O') O' O'' ⊆ postT L γ o O O'' :=
  proof_postT_set_subset L γ o h O''

/-- The postcondition of a region is supported by the names of the environment. -/
theorem supports_postT {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs)
    (O O' : Finset ℕ) : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (postT L γ o O O') :=
  proof_supports_postT L γ o O O'

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- A token allows some level and lockset. -/
theorem exists_allows (o : Obs) : ∃ (m : WithTop ℕ) (O : Finset ℕ), o.Allows m O := by
  cases o with
  | none => exact ⟨⊤, ∅, Obs.allows_none _ _⟩
  | obs m O => exact ⟨m, O, Obs.allows_self m O⟩

/-- Safety in the total mode is safety in the partial mode. -/
theorem SafeAtT.safeAt {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (h : SafeAtT L γ D c q m O) : SafeAt L γ D c q :=
  Machine.SafeD.conseq (Machine.SafeDTot.safeD h) (fun _ _ ⟨O', hy, _⟩ => ⟨O', hy⟩)
    fun _ _ ⟨_, hy⟩ => hy.elim

/-- forget-↓, for a region. -/
theorem CValidRegT.forget {P : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidRegT L r P) :
    CValidReg L r P := fun γ q hq D hD hqD => by
  obtain ⟨m, O, ha⟩ := exists_allows q.2
  exact (h γ q hq D hD hqD m O ha).safeAt

/-- forget-↓, for a label term. -/
theorem CValidLabT.forget {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : CValidLabT L t M) : CValidLab L t M := fun γ e q hq D hD hqD => by
  obtain ⟨m, O, ha⟩ := exists_allows q.2
  exact (h γ e q hq D hD hqD m O ha).safeAt

/-- At an exit the names of the part are known, if they are at the start. -/
theorem SafeAtT.names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (h : SafeAtT L γ D c q m O) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) :
    I.Mt.SafeDTot True T.sem T.lvl (Machine.namesPostT (postT L γ q.2 O)) (fun _ _ => ∅) D c q.1
      m O :=
  SafeAtT.proof_names hE hW1 h hD hq

/-- Sequencing.  The second tree is safe from each part of an exit of the first, knowing its
names, with the lockset of the exit. -/
theorem SafeAtT.bind (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (ha : q.2.Allows m O) (hc : SafeAtT M γ D c q m O)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → ∀ O' : Finset ℕ, q'.2.Allows m O' → SafeAtT L γ D' (d x) q' m O') :
    SafeAtT L γ D (Tree.bind c d) q m O :=
  SafeAtT.proof_bind hE hW1 hd hD hq ha hc hk

/-- A stronger stoup. -/
theorem SafeAtT.narrow {L' : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (h : SafeAtT L γ D c q m O) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) : SafeAtT L' γ D c q m O :=
  Machine.SafeDTot.conseq h (fun _ _ y ⟨hy, h2⟩ => ⟨hL y.1 hy, h2⟩) fun _ _ => subset_rfl

/-- The frame rule. -/
theorem SafeAtT.frame {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ} (h : SafeAtT L γ D c q m O)
    {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) (ha : qf.2.Allows m O) :
    SafeAtT (L.star F) γ D c qf m O :=
  SafeAtT.proof_frame h hf hj ha

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-! ### Label terms -/

/-- stoup-var -/
theorem CValidLabT.stoup (L : LTyR T.parts Γ l) : CValidLabT L .stoup L :=
  CValidLabT.proof_stoup L

theorem CValidLabT.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : CValidLabT L t (.prod M₁ M₂)) :
    CValidLabT L (.fst t) M₁ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLabT.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : CValidLabT L t (.prod M₁ M₂)) :
    CValidLabT L (.snd t) M₂ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLabT.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} (ht : CValidLabT L t M₁)
    (hs : CValidLabT L s M₂) : CValidLabT L (.pair t s) (.prod M₁ M₂) :=
  CValidLabT.proof_pair ht hs

theorem CValidLabT.top : CValidLabT L .top .top := fun _ e => e.elim

/-- ⇒-intro -/
theorem CValidLabT.lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) l .reg} (φ : Fx)
    (h : CValidRegT L.wk r P) : CValidLabT L (.lam r) (.arr A P φ) :=
  CValidLabT.proof_lam φ h

/-- sub -/
theorem CValidLabT.sub {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : CValidLabT L t M) (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : CValidLabT L t M' :=
  fun γ e q hq D hD hqD => h γ e q (hM γ e hq) D hD hqD

/-- meet -/
theorem CValidLabT.meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : CValidLabT L t M) (h' : CValidLabT L t M') : CValidLabT L t (M.meet M') :=
  fun γ e q hq D hD hqD => by
    rw [LTyR.at_meet] at hq
    exact hq.elim (fun h1 => h γ e q h1 D hD hqD) fun h1 => h' γ e q h1 D hD hqD

theorem CValidLabT.narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : CValidLabT L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    CValidLabT L' t M := fun γ e q hq D hD hqD m O ha =>
  (h γ e q hq D hD hqD m O ha).narrow (hL γ)

theorem CValidLabT.frame (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : CValidLabT L t M) (F : CAssn T Γ) :
    CValidLabT (L.star F) t (M.star F) :=
  CValidLabT.proof_frame hW1 h F

/-- stoup-let, for a label term -/
theorem CValidLabT.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k} {K : LTyR T.parts Γ k'} {t : CTm T Γ l (.lab k)}
    {s : CTm T Γ k (.lab k')} (ht : CValidLabT L t M) (hs : CValidLabT M s K) :
    CValidLabT L (.slet t s) K :=
  CValidLabT.proof_slet hE hW1 ht hs

/-- fix↓.  The invariant has a variant in a well-founded order, and each back edge establishes it
at a smaller one.  The names of the variant are not known to the thread: the body is safe
knowing them, and they are forgotten.  So the invariant of the loop is `M` at a variant moved by
a permutation of names. -/
theorem CValidLabT.fix (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {s : CTm T Γ l (.lab k)}
    {t : CTm T Γ (.prod k k') (.lab k')} (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : CValidLabT L s K) (ht : CValidLabT (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    CValidLabT L (.fix s t) M.ex :=
  CValidLabT.proof_fix hE hW1 ρ hρ hwf hs ht

/-- The rule `∃` for a label term. -/
theorem CValidLabT.ex (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CValidLabT L.wk t.wk M) : CValidLabT L t M.ex :=
  CValidLabT.proof_ex hE hW1 h

/-! ### Regions -/

/-- jump -/
theorem CValidRegT.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ l (.lab (.arr A))} (h : CValidLabT L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    CValidRegT L (.app t v) (P.subst v) :=
  CValidRegT.proof_app h v

theorem CValidRegT.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (h : CValidRegT L.wk r (P.wk.and (Assn.eqTop v))) :
    CValidRegT L (.let_ v r) P :=
  CValidRegT.proof_let_ h

theorem CValidRegT.letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CValidRegT L.wk.wk r (P.wk.wk.and (Assn.pairTop v))) :
    CValidRegT L (.letpair v r) P :=
  CValidRegT.proof_letpair h

theorem CValidRegT.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h₁ : CValidRegT L.wk r₁ (P.wk.and (Assn.inlTop v)))
    (h₂ : CValidRegT L.wk r₂ (P.wk.and (Assn.inrTop v))) :
    CValidRegT L (.case v r₁ r₂) P :=
  CValidRegT.proof_case h₁ h₂

theorem CValidRegT.abort {P : CAssn T Γ} (v : Tm S .pure Γ .zero) :
    CValidRegT L (.abort v) P := fun γ => (I.val v γ).elim

/-- conseq -/
theorem CValidRegT.conseq {P P' : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidRegT L r P)
    (hP : P'.Entails P) : CValidRegT L r P' := fun γ q hq D hD hqD => h γ q (hP γ hq) D hD hqD

theorem CValidRegT.narrow {L' : LTyR T.parts Γ l} {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (h : CValidRegT L r P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : CValidRegT L' r P :=
  fun γ q hq D hD hqD m O ha => (h γ q hq D hD hqD m O ha).narrow (hL γ)

/-- The rule `∨`. -/
theorem CValidRegT.or {P P' : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidRegT L r P)
    (h' : CValidRegT L r P') : CValidRegT L r (P.or P') :=
  fun γ q hq D hD hqD => hq.elim (fun h1 => h γ q h1 D hD hqD) fun h1 => h' γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CValidRegT.bot {r : CTm T Γ l .reg} : CValidRegT L r .bot := fun _ _ hq => hq.elim

/-- frame -/
theorem CValidRegT.frame (hW1 : NomSepAlg.W1 𝔸 W) {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (h : CValidRegT L r P) (F : CAssn T Γ) : CValidRegT (L.star F) r (P.star F) :=
  CValidRegT.proof_frame hW1 h F

/-- stoup-let, for a region -/
theorem CValidRegT.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k} {P : CAssn T Γ} {t : CTm T Γ l (.lab k)} {r : CTm T Γ k .reg}
    (ht : CValidLabT L t M) (hr : CValidRegT M r P) : CValidRegT L (.slet t r) P :=
  fun γ q hq D hD hqD m O ha =>
    SafeAtT.bind hE hW1 (t.funSupports_den γ) hD hqD ha (hr γ q hq D hD hqD m O ha)
      fun x q' hq' D' hD' hqD' O' ha' => ht γ x q' hq' D' hD' hqD' m O' ha'

/-- The rule `∃` for a region. -/
theorem CValidRegT.ex (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    {r : CTm T Γ l .reg} {P : CAssn T (A :: Γ)} (h : CValidRegT L.wk r.wk P) :
    CValidRegT L r P.ex :=
  CValidRegT.proof_ex hE hW1 h

end Rules

end Ref

end SSA
