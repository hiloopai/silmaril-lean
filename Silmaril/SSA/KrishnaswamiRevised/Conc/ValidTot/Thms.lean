module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.ValidTot.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.ValidTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ValidTot.lean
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
theorem SafeAtTRev.names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (h : SafeAtTRev L γ D c q m O) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) :
    I.Mt.SafeDTotRev True T.sem T.lvl (Machine.namesPostT (postT L γ q.2 O)) (fun _ _ => ∅) D c q.1
      m O :=
  SafeAtTRev.proof_names hE hW1 h hD hq

/-- Sequencing.  The second tree is safe from each part of an exit of the first, knowing its
names, with the lockset of the exit. -/
theorem SafeAtTRev.bind (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (ha : q.2.Allows m O) (hc : SafeAtTRev M γ D c q m O)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → ∀ O' : Finset ℕ, q'.2.Allows m O' → SafeAtTRev L γ D' (d x) q' m O') :
    SafeAtTRev L γ D (Tree.bind c d) q m O :=
  SafeAtTRev.proof_bind hE hW1 hd hD hq ha hc hk

/-- A stronger stoup. -/
theorem SafeAtTRev.narrow {L' : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (h : SafeAtTRev L γ D c q m O) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) : SafeAtTRev L' γ D c q m O :=
  Machine.SafeDTotRev.conseq h (fun _ _ y ⟨hy, h2⟩ => ⟨hL y.1 hy, h2⟩) fun _ _ => subset_rfl

/-- The frame rule. -/
theorem SafeAtTRev.frame {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ} (h : SafeAtTRev L γ D c q m O)
    {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) (ha : qf.2.Allows m O) :
    SafeAtTRev (L.star F) γ D c qf m O :=
  SafeAtTRev.proof_frame h hf hj ha

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-! ### Label terms -/

/-- stoup-var -/
theorem CValidLabTRev.stoup (L : LTyR T.parts Γ l) : CValidLabTRev L .stoup L :=
  CValidLabTRev.proof_stoup L

theorem CValidLabTRev.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : CValidLabTRev L t (.prod M₁ M₂)) :
    CValidLabTRev L (.fst t) M₁ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLabTRev.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : CValidLabTRev L t (.prod M₁ M₂)) :
    CValidLabTRev L (.snd t) M₂ := fun γ e q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) q hq D (by rw [e1]; exact hD) hqD

theorem CValidLabTRev.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} (ht : CValidLabTRev L t M₁)
    (hs : CValidLabTRev L s M₂) : CValidLabTRev L (.pair t s) (.prod M₁ M₂) :=
  CValidLabTRev.proof_pair ht hs

theorem CValidLabTRev.top : CValidLabTRev L .top .top := fun _ e => e.elim

/-- ⇒-intro -/
theorem CValidLabTRev.lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) l .reg} (φ : Fx)
    (h : CValidRegTRev L.wk r P) : CValidLabTRev L (.lam r) (.arr A P φ) :=
  CValidLabTRev.proof_lam φ h

/-- sub -/
theorem CValidLabTRev.sub {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : CValidLabTRev L t M) (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : CValidLabTRev L t M' :=
  fun γ e q hq D hD hqD => h γ e q (hM γ e hq) D hD hqD

/-- meet -/
theorem CValidLabTRev.meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : CValidLabTRev L t M) (h' : CValidLabTRev L t M') : CValidLabTRev L t (M.meet M') :=
  fun γ e q hq D hD hqD => by
    rw [LTyR.at_meet] at hq
    exact hq.elim (fun h1 => h γ e q h1 D hD hqD) fun h1 => h' γ e q h1 D hD hqD

theorem CValidLabTRev.narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : CValidLabTRev L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    CValidLabTRev L' t M := fun γ e q hq D hD hqD m O ha =>
  (h γ e q hq D hD hqD m O ha).narrow (hL γ)

theorem CValidLabTRev.frame (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : CValidLabTRev L t M) (F : CAssn T Γ) :
    CValidLabTRev (L.star F) t (M.star F) :=
  CValidLabTRev.proof_frame hW1 h F

/-- stoup-let, for a label term -/
theorem CValidLabTRev.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k} {K : LTyR T.parts Γ k'} {t : CTm T Γ l (.lab k)}
    {s : CTm T Γ k (.lab k')} (ht : CValidLabTRev L t M) (hs : CValidLabTRev M s K) :
    CValidLabTRev L (.slet t s) K :=
  CValidLabTRev.proof_slet hE hW1 ht hs

/-- fix↓.  The invariant has a variant in a well-founded order, and each back edge establishes it
at a smaller one.  The names of the variant are not known to the thread: the body is safe
knowing them, and they are forgotten.  So the invariant of the loop is `M` at a variant moved by
a permutation of names. -/
theorem CValidLabTRev.fix (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {s : CTm T Γ l (.lab k)}
    {t : CTm T Γ (.prod k k') (.lab k')} (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : CValidLabTRev L s K) (ht : CValidLabTRev (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    CValidLabTRev L (.fix s t) M.ex :=
  CValidLabTRev.proof_fix hE hW1 ρ hρ hwf hs ht

/-- The rule `∃` for a label term. -/
theorem CValidLabTRev.ex (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CValidLabTRev L.wk t.wk M) : CValidLabTRev L t M.ex :=
  CValidLabTRev.proof_ex hE hW1 h

/-! ### Regions -/

/-- jump -/
theorem CValidRegTRev.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ l (.lab (.arr A))} (h : CValidLabTRev L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    CValidRegTRev L (.app t v) (P.subst v) :=
  CValidRegTRev.proof_app h v

theorem CValidRegTRev.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (h : CValidRegTRev L.wk r (P.wk.and (Assn.eqTop v))) :
    CValidRegTRev L (.let_ v r) P :=
  CValidRegTRev.proof_let_ h

theorem CValidRegTRev.letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CValidRegTRev L.wk.wk r (P.wk.wk.and (Assn.pairTop v))) :
    CValidRegTRev L (.letpair v r) P :=
  CValidRegTRev.proof_letpair h

theorem CValidRegTRev.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h₁ : CValidRegTRev L.wk r₁ (P.wk.and (Assn.inlTop v)))
    (h₂ : CValidRegTRev L.wk r₂ (P.wk.and (Assn.inrTop v))) :
    CValidRegTRev L (.case v r₁ r₂) P :=
  CValidRegTRev.proof_case h₁ h₂

theorem CValidRegTRev.abort {P : CAssn T Γ} (v : Tm S .pure Γ .zero) :
    CValidRegTRev L (.abort v) P := fun γ => (I.val v γ).elim

/-- conseq -/
theorem CValidRegTRev.conseq {P P' : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidRegTRev L r P)
    (hP : P'.Entails P) : CValidRegTRev L r P' := fun γ q hq D hD hqD => h γ q (hP γ hq) D hD hqD

theorem CValidRegTRev.narrow {L' : LTyR T.parts Γ l} {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (h : CValidRegTRev L r P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : CValidRegTRev L' r P :=
  fun γ q hq D hD hqD m O ha => (h γ q hq D hD hqD m O ha).narrow (hL γ)

/-- The rule `∨`. -/
theorem CValidRegTRev.or {P P' : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidRegTRev L r P)
    (h' : CValidRegTRev L r P') : CValidRegTRev L r (P.or P') :=
  fun γ q hq D hD hqD => hq.elim (fun h1 => h γ q h1 D hD hqD) fun h1 => h' γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CValidRegTRev.bot {r : CTm T Γ l .reg} : CValidRegTRev L r .bot := fun _ _ hq => hq.elim

/-- frame -/
theorem CValidRegTRev.frame (hW1 : NomSepAlg.W1 𝔸 W) {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (h : CValidRegTRev L r P) (F : CAssn T Γ) : CValidRegTRev (L.star F) r (P.star F) :=
  CValidRegTRev.proof_frame hW1 h F

/-- stoup-let, for a region -/
theorem CValidRegTRev.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k} {P : CAssn T Γ} {t : CTm T Γ l (.lab k)} {r : CTm T Γ k .reg}
    (ht : CValidLabTRev L t M) (hr : CValidRegTRev M r P) : CValidRegTRev L (.slet t r) P :=
  fun γ q hq D hD hqD m O ha =>
    SafeAtTRev.bind hE hW1 (t.funSupports_den γ) hD hqD ha (hr γ q hq D hD hqD m O ha)
      fun x q' hq' D' hD' hqD' O' ha' => ht γ x q' hq' D' hD' hqD' m O' ha'

/-- The rule `∃` for a region. -/
theorem CValidRegTRev.ex (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    {r : CTm T Γ l .reg} {P : CAssn T (A :: Γ)} (h : CValidRegTRev L.wk r.wk P) :
    CValidRegTRev L r P.ex :=
  CValidRegTRev.proof_ex hE hW1 h

end Rules

end Ref

end SSA
