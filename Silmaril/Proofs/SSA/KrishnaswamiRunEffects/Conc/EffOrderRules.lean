module

public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrder.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRFrame.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoalsR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.PostP.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderRules.lean
   Revision 8534662a670c931932688fa01a0e2080c3c3ea1b. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

public section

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

theorem proof_postX_wk {A : S.Ty} (L : LTyR T.parts Γ l) (π : Pred) :
    postX (L.wk (A := A)) π = postX L π := by
  ext y
  show ((L.wk (A := A)).fx y.1).has π ↔ _
  rw [LTyR.fx_wk]
  rfl

theorem _root_.SSA.Designated.SC.EffAtR.proof_wk {A : S.Ty} :
    EffAtR π (L.wk (A := A)) D c q ↔ EffAtR π L D c q := by
  unfold EffAtR ExitsAt
  rw [proof_postX_wk]

theorem _root_.SSA.Designated.SC.EffAtR.proof_conseq {L' : LTyR T.parts Γ l} (h : EffAtR π L D c q)
    (hfx : ∀ e, (L.fx e).has π → (L'.fx e).has π) : EffAtR π L' D c q :=
  ⟨_root_.SSA.Pool.ValidRuns.conseq h.1 (fun _ y hy => hfx y.1 hy) fun _ => subset_rfl, h.2⟩

theorem _root_.SSA.Designated.SC.EffAtR.proof_then_ (h : EffAtR π L D c q) {φ : Fx} (hφ : φ.has π) :
    EffAtR π (L.seq φ) D c q :=
  h.proof_conseq fun e he => by
    rw [LTyR.fx_seq_apply]
    exact Fx.has_both.2 ⟨he, hφ⟩

theorem _root_.SSA.Designated.SC.EffAtR.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) {f qf : LPart 𝔸 W T.Fml}
    (h : EffAtR π L D c q) (F : CAssn T Γ) (hj : Join q f qf) : EffAtR π (L.star F) D c qf :=
  ⟨_root_.SSA.Pool.ValidRuns.conseq (_root_.SSA.Pool.ValidRuns.frame hW1 T.sem_smul h.1 hj.1)
      (fun _ y hy => by
        obtain ⟨p, -, hp⟩ := hy
        show ((L.star F).fx y.1).has π
        rw [LTyR.fx_star]
        exact hp)
      fun _ => subset_rfl,
    _root_.SSA.Pool.UnitR.frame hW1 T.sem_smul h.1 h.2 hj.1⟩

theorem _root_.SSA.Designated.SC.EffAtR.proof_bind (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {M : LTyR T.parts Γ k} {γ : I.env Γ}
    {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (hc : EffAtR π M D c q)
    (hR : _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => poolPost (M.at γ) q.2) (fun _ => ∅) D c q.1)
    (hk : ∀ (x : I.lab k), (M.fx x).has π → ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸,
      supp γ ∪ supp x ⊆ D' → supp q'.1 ⊆ D' → EffAtR π L D' (d x) q')
    (hU : π ≠ .ro → _root_.SSA.Pool.UnitR I.Mt T.sem π D (Tree.bind c d) q.1) :
    EffAtR π L D (Tree.bind c d) q := by
  have hboth := _root_.SSA.Pool.ValidRuns.inter hc.1 hR
  have hx : ExitsAt π L D (Tree.bind c d) q := by
    refine _root_.SSA.Pool.ValidRuns.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hd hD (_root_.SSA.Pool.ValidRuns.names hW1 hboth)
      fun D' z r hDD hz hm => ?_
    obtain ⟨⟨hπz, O, hO⟩, hr⟩ := hm
    exact (hk z hπz (r, q.2.set O) hO D'
      (Finset.union_subset (hD.trans hDD) (Machine.supported_ret_subset hz)) hr).1
  refine ⟨hx, ?_⟩
  cases π with
  | ro =>
    refine _root_.SSA.Pool.RoR.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hd hD hc.2 (fun hs e hle => ?_) hx.univ
    obtain ⟨D', -, hπe, O, hO⟩ := _root_.SSA.Pool.LeRet.mem_post hs hle hboth
    exact (hk e hπe (q.1, q.2.set O) hO D
      (Finset.union_subset hD (Machine.supported_ret_subset hle.valid'.sup)) hq).2
  | det => exact hU (by simp)
  | nb => exact hU (by simp)

end At

section Rules

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem _root_.SSA.Designated.SC.CEffLabR.proof_pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ l (.lab k')} (ht : CEffLabR L t M₁)
    (hs : CEffLabR L s M₂) : CEffLabR L (.pair t s) (.prod M₁ M₂) :=
  fun π γ e hπ q hq D hD hqD => by
    cases e with
    | inl e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
      exact ht π γ e hπ q hq D (by rw [← e1]; exact hD) hqD
    | inr e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
      exact hs π γ e hπ q hq D (by rw [← e1]; exact hD) hqD

theorem _root_.SSA.Designated.SC.CEffLabR.proof_narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t : CTm T Γ ξ l (.lab k)} (h : CEffLabR L t M) (hR : (scRuns T).ValidLab L t M)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffLabR L' t M :=
  fun π γ e hπ q hq D hD hqD =>
    (h π γ e hπ q hq D hD hqD).exits (scRuns_validLab.1 hR γ e q hq D hD hqD)
      fun y hy h1 => by
        obtain ⟨O, hO⟩ := hy
        exact (hfx γ y.1 ⟨_, hO⟩).has h1

theorem _root_.SSA.Designated.SC.CEffLabR.proof_meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : CEffLabR L t M) (h' : CEffLabR L t M') : CEffLabR L t (M.meet M') :=
  fun π γ e hπ q hq D hD hqD => by
    rw [LTyR.fx_meet] at hπ
    rw [LTyR.at_meet] at hq
    exact hq.elim (fun h1 => h π γ e (Fx.has_both.1 hπ).1 q h1 D hD hqD)
      fun h1 => h' π γ e (Fx.has_both.1 hπ).2 q h1 D hD hqD

theorem _root_.SSA.Designated.SC.CEffLabR.proof_then_ {M : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : CEffLabR L t M) (φ : Fx) : CEffLabR (L.seq φ) t (M.seq φ) :=
  fun π γ e hπ q hq D hD hqD => by
    rw [LTyR.fx_seq_apply] at hπ
    rw [LTyR.at_seq] at hq
    exact (h π γ e (Fx.has_both.1 hπ).1 q hq D hD hqD).proof_then_ (Fx.has_both.1 hπ).2

theorem _root_.SSA.Designated.SC.CEffLabR.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {t : CTm T Γ ξ l (.lab k)} (h : CEffLabR L t M) (F : CAssn T Γ) :
    CEffLabR (L.star F) t (M.star F) := fun π γ e hπ q hq D hD hqD => by
  rw [LTyR.at_star] at hq
  rw [LTyR.fx_star] at hπ
  obtain ⟨q₁, f, hq₁, -, hj⟩ := hq
  exact (h π γ e hπ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)).proof_frame hW1 F hj

theorem _root_.SSA.Designated.SC.CEffLabR.proof_slet (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {M : LTyR T.parts Γ k}
    {K : LTyR T.parts Γ k'} {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ k (.lab k')}
    (ht : CEffLabR L t M) (hs : CEffLabR M s K) (hR : (scRuns T).ValidLab M s K)
    (hU : ∀ π : Pred, π ≠ .ro → ∀ (γ : I.env Γ) (e : I.lab k'), (K.fx e).has π →
      ∀ q ∈ K.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
        _root_.SSA.Pool.UnitR I.Mt T.sem π D ((CTm.slet t s).den γ e) q.1) :
    CEffLabR L (.slet t s) K := fun π γ e hπ q hq D hD hqD =>
  EffAtR.proof_bind hE hI hW1 hL (t.funSupports_den γ) (Finset.subset_union_left.trans hD) hqD
    (hs π γ e hπ q hq D hD hqD) (scRuns_validLab.1 hR γ e q hq D hD hqD)
    (fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD')
    fun hne => hU π hne γ e hπ q hq D hD hqD

theorem _root_.SSA.Designated.SC.CEffRegR.proof_app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ ξ l (.lab (.arr A))} (h : CEffLabR L t (.arr A P φ))
    (v : Tm S .pure ξ.ctx A) : CEffRegR L (.app t v) (P.subst v.lg) φ :=
  fun π hπ γ q hq D hD hqD => by
    have hq' : q ∈ P.sat (γ, T.parts.val v.lg γ) := hq
    rw [T.val_eq] at hq'
    exact h π γ (I.val v.lg γ) hπ q hq' D
      (Finset.union_subset hD ((supp_val v.lg γ).trans hD)) hqD

theorem _root_.SSA.Designated.SC.CEffRegR.proof_letpair {A B : S.Ty} {P : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.prod A B)} {δ : Fx} {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CEffRegR L.wk.wk r (P.wk.wk.and (Assn.pairTop v.lg)) δ) :
    CEffRegR L (.letpair v r) P δ := fun π hπ γ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) : I.env (B :: A :: Γ)) =
      supp γ := by
    have h0 : supp (𝔸 := 𝔸) (((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) : I.env (B :: A :: Γ)) =
        supp γ ∪ supp (I.val v.lg γ).1 ∪ supp (I.val v.lg γ).2 := by
      have := supp_cons (Γ := A :: Γ) (A := B) ((γ, (I.val v.lg γ).1) : I.env (A :: Γ))
        (I.val v.lg γ).2
      rw [supp_cons] at this
      exact this
    rw [h0, Finset.union_assoc]
    have h1 : supp (𝔸 := 𝔸) (I.val v.lg γ).1 ∪ supp (I.val v.lg γ).2 = supp (I.val v.lg γ) :=
      (supp_prod _ _).symm
    rw [h1]
    exact Finset.union_eq_left.2 (supp_val v.lg γ)
  exact EffAtR.proof_wk.1 (EffAtR.proof_wk.1
    (h π hπ ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) q ⟨hq, T.val_eq v.lg γ⟩ D
      (by rw [e1]; exact hD) hqD))

theorem _root_.SSA.Designated.SC.CEffRegR.proof_case {A B : S.Ty} {P : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.sum A B)} {δ : Fx}
    {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h₁ : CEffRegR L.wk r₁ (P.wk.and (Assn.inlTop v.lg)) δ)
    (h₂ : CEffRegR L.wk r₂ (P.wk.and (Assn.inrTop v.lg)) δ) :
    CEffRegR L (.case v r₁ r₂) P δ := fun π hπ γ q hq D hD hqD => by
  have hs := supp_val v.lg γ
  simp only [CTm.den]
  cases hv : I.val v.lg γ with
  | inl a =>
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    exact EffAtR.proof_wk.1 (h₁ π hπ (γ, a) q ⟨hq, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD)
  | inr b =>
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    exact EffAtR.proof_wk.1 (h₂ π hπ (γ, b) q ⟨hq, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD)

theorem _root_.SSA.Designated.SC.CEffRegR.proof_narrow {L' : LTyR T.parts Γ l} {P : CAssn T Γ} {δ : Fx}
    {r : CTm T Γ ξ l .reg} (h : CEffRegR L r P δ) (hR : (scRuns T).ValidReg L r P)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffRegR L' r P δ :=
  fun π hπ γ q hq D hD hqD =>
    (h π hπ γ q hq D hD hqD).exits (scRuns_validReg.1 hR γ q hq D hD hqD)
      fun y hy h1 => by
        obtain ⟨O, hO⟩ := hy
        exact (hfx γ y.1 ⟨_, hO⟩).has h1

theorem _root_.SSA.Designated.SC.CEffRegR.proof_slet (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {M : LTyR T.parts Γ k}
    {P : CAssn T Γ} {δ : Fx} {t : CTm T Γ ξ l (.lab k)} {r : CTm T Γ ξ k .reg}
    (ht : CEffLabR L t M) (hr : CEffRegR M r P δ) (hR : (scRuns T).ValidReg M r P)
    (hU : ∀ π : Pred, π ≠ .ro → δ.has π → ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      supp γ ⊆ D → supp q.1 ⊆ D →
        _root_.SSA.Pool.UnitR I.Mt T.sem π D ((CTm.slet t r).den γ) q.1) :
    CEffRegR L (.slet t r) P δ := fun π hπ γ q hq D hD hqD =>
  EffAtR.proof_bind hE hI hW1 hL (t.funSupports_den γ) hD hqD (hr π hπ γ q hq D hD hqD)
    (scRuns_validReg.1 hR γ q hq D hD hqD)
    (fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD')
    fun hne => hU π hne hπ γ q hq D hD hqD

end Rules

section Eq

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {l k : S.LTy} {L : LTyR T.parts Γ l}

include hE hW1 in
theorem proof_effR_forkJoin {P₀ : CAssn T Γ} (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg)
    (r : CTm T Γ ξ l .reg) (hv : CValidReg L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam r.wk) c) P₀) {δ : Fx}
    (h : CEffRegR L (.slet (.lam r.wk) c) P₀ δ) :
    CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ δ := by
  refine CEffRegR.of_le hW1 (fun γ q hq D hD hqD => ?_) h
  have s := safeD_univ (hv γ q hq D hD hqD)
  have s' := safeD_univ (hv' γ q hq D hD hqD)
  rw [den_forkJoin] at s ⊢
  rw [den_seq_wk] at s' ⊢
  exact (poolLawR_forkJoin hE hW1 (P.at γ) (Q.at γ) (c.den γ) (r.den γ)
    (CTm.den_childStops c γ) D q.1 hqD s s').1

end Eq

end Ref

end SSA.Designated
