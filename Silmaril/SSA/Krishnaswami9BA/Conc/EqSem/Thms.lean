module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSem.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqSem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSem.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

variable {Γ : Ctx S} {ξ : Comp Γ}

section Rules

variable {E : EqSemD16 T} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem CEqLab9BA.pair {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t t' : CTm9BA T Γ ξ l (.lab k)} {s s' : CTm9BA T Γ ξ l (.lab k')} (ht : CEqLab9BA E L t t' M₁)
    (hs : CEqLab9BA E L s s' M₂) : CEqLab9BA E L (.pair t s) (.pair t' s') (.prod M₁ M₂) :=
  CEqLab9BA.proof_pair ht hs

/-- cong-λ -/
theorem CEqLab9BA.lam {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {r r' : CTm9BA T (A :: Γ) ξ.c l .reg} (φ : Fx)
    (h : CEqReg9BA E L.wk r r' P) : CEqLab9BA E L (.lam r) (.lam r') (.arr A P φ) :=
  CEqLab9BA.proof_lam φ h

/-- cong-jump -/
theorem CEqReg9BA.app {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    {t t' : CTm9BA T Γ ξ l (.lab (.arr A))} (h : CEqLab9BA E L t t' (.arr A P φ))
    (v : Tm S .pure ξ.ctx A) : CEqReg9BA E L (.app t v) (.app t' v) (P.subst v.lg) :=
  CEqReg9BA.proof_app h v

/-- cong-let -/
theorem CEqReg9BA.let_ {A : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx A}
    {r r' : CTm9BA T (A :: Γ) ξ.c l .reg} (h : CEqReg9BA E L.wk r r' (P.wk.and (AssnD16.eqTop v.lg))) :
    CEqReg9BA E L (.let_ v r) (.let_ v r') P :=
  CEqReg9BA.proof_let_ h

/-- cong-let-pair -/
theorem CEqReg9BA.letpair {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r r' : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CEqReg9BA E L.wk.wk r r' (P.wk.wk.and (AssnD16.pairTop v.lg))) :
    CEqReg9BA E L (.letpair v r) (.letpair v r') P :=
  CEqReg9BA.proof_letpair h

/-- cong-case -/
theorem CEqReg9BA.case {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r₁ r₁' : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ r₂' : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h₁ : CEqReg9BA E L.wk r₁ r₁' (P.wk.and (AssnD16.inlTop v.lg)))
    (h₂ : CEqReg9BA E L.wk r₂ r₂' (P.wk.and (AssnD16.inrTop v.lg))) :
    CEqReg9BA E L (.case v r₁ r₂) (.case v r₁' r₂') P :=
  CEqReg9BA.proof_case h₁ h₂

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-! ### Reflexivity, and two terms with the same trees -/

/-- refl -/
theorem CEqReg9BA.refl {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : CValidReg9BA L r P) :
    CEqReg9BA E L r r P := fun γ q hq D hD hqD => RelAtD16.refl E hE hW1 hD hqD (h γ q hq D hD hqD)

/-- Two regions with the same tree at each environment at which `P` has a part are equal at
`P`, if one is valid. -/
theorem CEqReg9BA.of_eq {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : CValidReg9BA L r P)
    (he : ∀ γ, (P.sat γ).Nonempty → r.den γ = r'.den γ) : CEqReg9BA E L r r' P :=
  fun γ q hq D hD hqD => by
    rw [← he γ ⟨q, hq⟩]
    exact CEqReg9BA.refl hE hW1 h γ q hq D hD hqD

/-- refl, for a label term -/
theorem CEqLab9BA.refl {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CValidLab9BA L t M) :
    CEqLab9BA E L t t M := fun γ e q hq D hD hqD =>
  RelAtD16.refl E hE hW1 (Finset.subset_union_left.trans hD) hqD (h γ e q hq D hD hqD)

/-- Two label terms with the same trees are equal, if one is valid. -/
theorem CEqLab9BA.of_eq {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CValidLab9BA L t M)
    (he : ∀ γ, t.den γ = t'.den γ) : CEqLab9BA E L t t' M := fun γ e q hq D hD hqD => by
  rw [← he γ]
  exact CEqLab9BA.refl hE hW1 h γ e q hq D hD hqD

/-! ### Frame and `∃` -/

omit hE in
/-- frame -/
theorem CEqReg9BA.frame {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} (h : CEqReg9BA E L r r' P)
    (F : CAssnD16 T Γ) : CEqReg9BA E (L.star F) r r' (P.star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact RelAtD16.frame E hW1 hqD (h γ q₁ hq₁ D hD ((supp_left_of_joinD16 hW1 hj).trans hqD)) hf hj

omit hE in
/-- frame, for a label term -/
theorem CEqLab9BA.frame {M : LTyRD16 T.parts Γ k} {t t' : CTm9BA T Γ ξ l (.lab k)}
    (h : CEqLab9BA E L t t' M) (F : CAssnD16 T Γ) : CEqLab9BA E (L.star F) t t' (M.star F) :=
  CEqLab9BA.proof_frame hW1 h F

omit hE hW1 in
/-- The rule `∃` for regions. -/
theorem CEqReg9BA.ex {A : S.Ty} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T (A :: Γ)}
    (h : CEqReg9BA E L.wk r.wkG r'.wkG P) : CEqReg9BA E L r r' P.ex :=
  CEqReg9BA.proof_ex h

/-! ### Congruence for `stoup-let` and `fix` -/

omit hE hW1 in
/-- cong-stoup-let, for a label term -/
theorem CEqLab9BA.slet {M : LTyRD16 T.parts Γ k} {K : LTyRD16 T.parts Γ k'} {t t' : CTm9BA T Γ ξ l (.lab k)}
    {s s' : CTm9BA T Γ ξ k (.lab k')} (ht : CEqLab9BA E L t t' M) (hs : CEqLab9BA E M s s' K) :
    CEqLab9BA E L (.slet t s) (.slet t' s') K := fun γ e q hq D hD hqD =>
  RelAtD16.bind E (t.funSupports_den γ) (t'.funSupports_den γ) (Finset.subset_union_left.trans hD)
    hqD (hs γ e q hq D hD hqD) fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

omit hE hW1 in
/-- cong-stoup-let, for a region -/
theorem CEqReg9BA.slet {M : LTyRD16 T.parts Γ k} {P : CAssnD16 T Γ} {t t' : CTm9BA T Γ ξ l (.lab k)}
    {r r' : CTm9BA T Γ ξ k .reg} (ht : CEqLab9BA E L t t' M) (hr : CEqReg9BA E M r r' P) :
    CEqReg9BA E L (.slet t r) (.slet t' r') P := fun γ q hq D hD hqD =>
  RelAtD16.bind E (t.funSupports_den γ) (t'.funSupports_den γ) hD hqD (hr γ q hq D hD hqD)
    fun x q' hq' D' hD' hqD' => ht γ x q' hq' D' hD' hqD'

omit hE hW1 in
/-- cong-fix: the bodies are equal at `M` assuming `M`. -/
theorem CEqLab9BA.fix {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ k'} {s s' : CTm9BA T Γ ξ l (.lab k)}
    {t t' : CTm9BA T Γ ξ (.prod k k') (.lab k')} (hs : CEqLab9BA E L s s' K)
    (ht : CEqLab9BA E (.prod K M) t t' M) : CEqLab9BA E L (.fix s t) (.fix s' t') M :=
  CEqLab9BA.proof_fix hs ht

/-- `fix-unique`: a loop with a variant is the only solution of its unfolding equation.  By
induction on the variant: `u` is its unfolding, the unfolding of the loop is the loop, and the two
unfoldings run the body and then `s`, or `u` and the loop at a smaller variant. -/
theorem CEqLab9BA.fixUnique {O : S.Ty} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'}
    {s : CTm9BA T Γ ξ l (.lab k)} {t : CTm9BA T Γ ξ (.prod k k') (.lab k')} {u : CTm9BA T Γ ξ l (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : CValidLab9BA L s K) (ht : CValidLab9BA (.prod K.wk (M.lower ρ hρ)) t.wkG M)
    (hu : CEqLab9BA E L u (t.ssubst (.pair s u)) M.ex) : CEqLab9BA E L u (.fix s t) M.ex :=
  CEqLab9BA.proof_fixUnique hE hW1 ρ hρ hwf hs ht hu

omit hE hW1 in
theorem CTm9BA.den_retVar {A : S.Ty} (δ : I.env (A :: Γ)) :
    (CTm9BA.retVar T Γ ξ A).den δ = Tree.ret δ.2 :=
  CTm9BA.proof_den_retVar δ

omit hE hW1 in
/-- It has the type that the stoup asks for. -/
theorem CValidReg9BA.retVar {A : S.Ty} (P' : CAssnD16 T (A :: Γ)) (φ : Fx) :
    CValidReg9BA (LTyRD16.arr A P' φ).wk (CTm9BA.retVar T Γ ξ A) P' :=
  CValidReg9BA.proof_retVar P' φ

omit hE hW1 in
/-- The tree that returns a value to the stoup, at a part of the assertion of the value. -/
theorem safeAt_ret {A : S.Ty} (P' : CAssnD16 T (A :: Γ)) (φ : Fx) (γ : I.env Γ) (x : I.ty A)
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P'.sat (γ, x)) {D : Finset 𝔸}
    (hD : supp ((γ, x) : I.env (A :: Γ)) ⊆ D) (hqD : supp q.1 ⊆ D) :
    SafeAtD16 (LTyRD16.arr A P' φ).wk ((γ, x) : I.env (A :: Γ)) D (Tree.ret x) q := by
  have h := CValidReg9BA.retVar (ξ := Comp.all9BA Γ) P' φ (γ, x) q hq D hD hqD
  rwa [CTm9BA.den_retVar] at h

omit hE hW1 in
/-- It has the type that the stoup asks for. -/
theorem CValidReg9BA.retUnit (P' : CAssnD16 T Γ) (φ : Fx) :
    CValidReg9BA (LTyRD16.arr .unit (P'.wk (A := .unit)) φ) (CTm9BA.retUnit T Γ ξ) P' :=
  CValidReg9BA.proof_retUnit P' φ

omit hE hW1 in
/-- A node that returns the newest variable, and then a continuation. -/
theorem bind_retVar9BA {X Y : Type} {A : S.Ty} (c : T.Tr X) (j : X → I.ty A) (γ : I.env Γ)
    (d : I.ty A → T.Tr Y) :
    Tree.bind (Tree.bind c fun x => (CTm9BA.retVar T Γ ξ A).den (γ, j x)) d =
      Tree.bind c fun x => d (j x) :=
  proof_bind_retVar9BA c j γ d

omit hE hW1 in
/-- A node that returns `()`, and then a continuation. -/
theorem bind_retUnit9BA {X Y : Type} (c : T.Tr X) (γ : I.env Γ) (d : T.Tr Y) :
    Tree.bind (Tree.bind c fun _ => (CTm9BA.retUnit T Γ ξ).den γ) (fun _ => d) =
      Tree.bind c fun _ => d :=
  proof_bind_retUnit9BA c γ d

/-- A family of trees `c₀` whose exit binds a variable, and then a region: the continuations are
equal at the assertion of the exit.  The variable may be a ghost variable of the two regions: the
trees need not be the meaning of a region. -/
theorem CEqReg9BA.seqT {A : S.Ty} {P' : CAssnD16 T (A :: Γ)} {P : CAssnD16 T Γ} {φ : Fx}
    {s s' : CTm9BA T Γ ξ l .reg} {c₀ : I.env Γ → T.Tr (I.ty A)} {ξ' : Comp (A :: Γ)}
    {r r' : CTm9BA T (A :: Γ) ξ' l .reg}
    (h₀ : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      SafeAtD16 (.arr A P' φ) γ D (c₀ γ) q)
    (hs : ∀ γ, s.den γ = Tree.bind (c₀ γ) fun a => r.den (γ, a))
    (hs' : ∀ γ, s'.den γ = Tree.bind (c₀ γ) fun a => r'.den (γ, a))
    (hr : CEqReg9BA E L.wk r r' P') : CEqReg9BA E L s s' P :=
  CEqReg9BA.proof_seqT hE hW1 h₀ hs hs' hr

/-- A region `s₀` whose exit binds a variable, and then a region: the continuations are equal
at the assertion of the exit. -/
theorem CEqReg9BA.seq {A : S.Ty} {P' : CAssnD16 T (A :: Γ)} {P : CAssnD16 T Γ} {φ : Fx}
    {s s' : CTm9BA T Γ ξ l .reg} {s₀ : CTm9BA T Γ ξ (.arr A) .reg} {r r' : CTm9BA T (A :: Γ) ξ.c l .reg}
    (h₀ : CValidReg9BA (.arr A P' φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun a => r.den (γ, a))
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun a => r'.den (γ, a))
    (hr : CEqReg9BA E L.wk r r' P') : CEqReg9BA E L s s' P :=
  CEqReg9BA.seqT hE hW1 h₀ hs hs' hr

/-- A region `s₀` whose exit binds nothing, and then a region. -/
theorem CEqReg9BA.seqU {P' P : CAssnD16 T Γ} {φ : Fx} {s s' : CTm9BA T Γ ξ l .reg}
    {s₀ : CTm9BA T Γ ξ (.arr .unit) .reg} {r r' : CTm9BA T Γ ξ l .reg}
    (h₀ : CValidReg9BA (.arr .unit (P'.wk (A := .unit)) φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun _ => r.den γ)
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun _ => r'.den γ)
    (hr : CEqReg9BA E L r r' P') : CEqReg9BA E L s s' P :=
  CEqReg9BA.proof_seqU hE hW1 h₀ hs hs' hr

end Rules

end Ref

end SSA
