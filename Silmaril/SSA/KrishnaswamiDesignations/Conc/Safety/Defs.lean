module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Safety.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Ren.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.RulesTotal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Safety.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

/-- A postcondition of a tree with exits in `l`: for each exit, a set of parts of the calculus. -/
abbrev PostL (T : ThrModel I 𝒩) (l : S.LTy) : Type := I.lab l → Set (LPart 𝔸 W T.Fml)

variable {T : ThrModel I 𝒩}

/-- The postcondition is supported by `s`. -/
def PostSupp {l : S.LTy} (s : Finset 𝔸) (Post : PostL T l) : Prop :=
  ∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) → ∀ (e : I.lab l) (q : LPart 𝔸 W T.Fml),
    q ∈ Post e → π • q ∈ Post (π • e)

theorem PostSupp.mono {l : S.LTy} {s s' : Finset 𝔸} {Post : PostL T l} (h : PostSupp s Post)
    (hs : s ⊆ s') : PostSupp s' Post :=
  fun π hπ e q hq => h π (fun a ha => hπ a (hs ha)) e q hq

variable {Γ : Ctx S}

/-- The postcondition of a stoup type is supported by the names of the environment. -/
theorem postSupp_at {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) :
    PostSupp (T := T) (l := l) (supp γ) (L.at γ) := fun π hπ e q hq => by
  have := LTyR.at_smul_mem π L γ e q hq
  rwa [smul_eq_of_fixes_supp hπ] at this

/-- The postcondition of a weakened stoup type. -/
theorem at_wk_fun {A : S.Ty} {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (a : I.ty A) :
    (L.wk (A := A)).at ((γ, a) : I.env (A :: Γ)) = L.at γ :=
  funext fun e => LTyR.at_wk L _ e

/-- **The type of a safety relation** (safety.md 1.1). -/
structure SafeRel (T : ThrModel I 𝒩) where
  /-- the holdings: what a thread holds -/
  Rs : Type
  /-- the part of the calculus that a holding is read as -/
  er : Rs → LPart 𝔸 W T.Fml
  /-- the names known have those of the holding, and it is well formed for a thread -/
  Kn : Finset 𝔸 → Rs → Prop
  /-- the tree is safe with the holding, knowing the names, for the postcondition -/
  safe : {l : S.LTy} → PostL T l → Finset 𝔸 → T.Tr (I.lab l) → Rs → Prop

namespace SafeRel

variable (R : SafeRel T)

/-- The tree is safe at every holding of `A` that is known, knowing `s` or more. -/
def ValidAt {l : S.LTy} (Post : PostL T l) (s : Finset 𝔸) (c : T.Tr (I.lab l))
    (A : Set (LPart 𝔸 W T.Fml)) : Prop :=
  ∀ ρ : R.Rs, R.er ρ ∈ A → ∀ D : Finset 𝔸, s ⊆ D → R.Kn D ρ → R.safe Post D c ρ

/-- The same, where the names known support the tree. -/
def ValidAtS {l : S.LTy} (Post : PostL T l) (s : Finset 𝔸) (c : T.Tr (I.lab l))
    (A : Set (LPart 𝔸 W T.Fml)) : Prop :=
  ∀ ρ : R.Rs, R.er ρ ∈ A → ∀ D : Finset 𝔸, s ⊆ D → Supports (↑D : Set 𝔸) c → R.Kn D ρ →
    R.safe Post D c ρ

/-- `Γ | k : L ⊨ r : P` in the relation. -/
def ValidReg {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg)
    (P : CAssn T Γ) : Prop :=
  ∀ (γ : I.env Γ) (ρ : R.Rs), R.er ρ ∈ P.sat γ → ∀ D : Finset 𝔸, supp γ ⊆ D → R.Kn D ρ →
    R.safe (L.at γ) D (r.den γ) ρ

/-- `Γ | k : L ⊨ t : M` in the relation. -/
def ValidLab {ξ : Comp Γ} {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k) (ρ : R.Rs), R.er ρ ∈ M.at γ e → ∀ D : Finset 𝔸,
    supp γ ∪ supp e ⊆ D → R.Kn D ρ → R.safe (L.at γ) D (t.den γ e) ρ

/-! ## The laws (safety.md 1.2) -/

/-- (K): more names known. -/
def KnMono : Prop := ∀ {D D' : Finset 𝔸} {ρ : R.Rs}, D ⊆ D' → R.Kn D ρ → R.Kn D' ρ

/-- (ret) -/
def Ret : Prop := ∀ {l : S.LTy} {Post : PostL T l} {D : Finset 𝔸} {e : I.lab l} {ρ : R.Rs},
  supp e ⊆ D → R.Kn D ρ → R.er ρ ∈ Post e → R.safe Post D (Tree.ret e) ρ

/-- (cons) -/
def Cons : Prop := ∀ {l : S.LTy} {Post Post' : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
  {ρ : R.Rs}, (∀ e, Post e ⊆ Post' e) → R.safe Post D c ρ → R.safe Post' D c ρ

/-- (seq): sequencing.  The continuation is asked at the holdings that are known at the exit. -/
def Seq : Prop := ∀ {k l : S.LTy} {M : PostL T k} {Post : PostL T l} {s D : Finset 𝔸}
  {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)} {ρ : R.Rs},
  FunSupports (↑s : Set 𝔸) d → PostSupp s M → s ⊆ D → R.Kn D ρ → R.safe M D c ρ →
  (∀ (x : I.lab k) (ρ' : R.Rs) (D' : Finset 𝔸), D ⊆ D' → supp x ⊆ D' → R.Kn D' ρ' →
    R.er ρ' ∈ M x → R.safe Post D' (d x) ρ') →
  R.safe Post D (Tree.bind c d) ρ

/-- (frame), in the form of validity. -/
def Frame : Prop := ∀ {l : S.LTy} {Post : PostL T l} {A F : Set (LPart 𝔸 W T.Fml)}
  {D : Finset 𝔸} {c : T.Tr (I.lab l)} {ρ : R.Rs},
  (∀ ρ₁ : R.Rs, R.er ρ₁ ∈ A → R.Kn D ρ₁ → R.safe Post D c ρ₁) → R.er ρ ∈ SepAlg.star A F →
  R.Kn D ρ → R.safe (fun e => SepAlg.star (Post e) F) D c ρ

/-- (forget): names that support neither the tree nor the postcondition are forgotten. -/
def Forget : Prop := ∀ {l : S.LTy} {Post : PostL T l} {D D' : Finset 𝔸} {c : T.Tr (I.lab l)}
  {ρ : R.Rs}, PostSupp D Post → Supports (↑D : Set 𝔸) c → D ⊆ D' → R.Kn D ρ →
  R.safe Post D' c ρ → R.safe Post D c ρ

/-- (loop), of the partial mode: `M` is an invariant of the body. -/
def Loop : Prop := ∀ {k k' : S.LTy} {K : PostL T k} {M : PostL T k'} {s D : Finset 𝔸}
  {b : I.lab k' → T.Tr (I.lab (.prod k k'))} {e : I.lab k'} {ρ : R.Rs},
  FunSupports (↑s : Set 𝔸) b → PostSupp s K → PostSupp s M → s ⊆ D →
  (∀ (x : I.lab k') (ρ' : R.Rs) (D' : Finset 𝔸), s ⊆ D' → supp x ⊆ D' → R.Kn D' ρ' →
    R.er ρ' ∈ M x → R.safe (l := .prod k k') (Sum.elim K M) D' (b x) ρ') →
  supp e ⊆ D → R.Kn D ρ → R.er ρ ∈ M e → R.safe K D (Tree.dagger b e) ρ

/-- (loop↓), of the total mode: the invariant has a variant in a well-founded order, and each back
edge establishes it at a smaller one.  The body knows the names of the variant; the loop need
not. -/
def LoopT : Prop := ∀ {N : Type} [Nominal 𝔸 N] {k k' : S.LTy} {K : PostL T k}
  {M : N → PostL T k'} (r : N → N → Prop),
  (∀ (π : FinPerm 𝔸) m n, r m n → r (π • m) (π • n)) → WellFounded r →
  ∀ {s D : Finset 𝔸} {b : I.lab k' → T.Tr (I.lab (.prod k k'))} {e : I.lab k'} {ρ : R.Rs}
    {n₀ : N},
  FunSupports (↑s : Set 𝔸) b → PostSupp s K →
  (∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) → ∀ (n : N) (x : I.lab k')
    (q : LPart 𝔸 W T.Fml), q ∈ M n x → π • q ∈ M (π • n) (π • x)) → s ⊆ D →
  (∀ (n : N) (x : I.lab k') (ρ' : R.Rs) (D' : Finset 𝔸), s ⊆ D' → supp x ⊆ D' → R.Kn D' ρ' →
    R.er ρ' ∈ M n x →
    R.safe (l := .prod k k') (Sum.elim K fun y => {q | ∃ n', r n' n ∧ q ∈ M n' y})
      (D' ∪ supp n) (b x) ρ') →
  supp e ⊆ D → R.Kn D ρ → R.er ρ ∈ M n₀ e → R.safe K D (Tree.dagger b e) ρ

/-! ## The structural rules (safety.md 2.1) -/

variable {R} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- A typing is valid exactly if its tree is valid at each environment. -/
theorem validReg_iff {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    R.ValidReg L r P ↔ ∀ γ : I.env Γ, R.ValidAt (L.at γ) (supp γ) (r.den γ) (P.sat γ) :=
  Iff.rfl

/-! ### Label terms -/

/-- stoup-var -/
theorem ValidLab.stoup (hr : R.Ret) (L : LTyR T.parts Γ l) : R.ValidLab (ξ := ξ) L .stoup L :=
  fun _ _ _ hρ _ hD hK => hr (Finset.subset_union_right.trans hD) hK hρ

theorem ValidLab.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab (.prod k k'))} (h : R.ValidLab L t (.prod M₁ M₂)) :
    R.ValidLab L (.fst t) M₁ := fun γ e ρ hρ D hD hK => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h γ (.inl e) ρ hρ D (by rw [e1]; exact hD) hK

theorem ValidLab.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab (.prod k k'))} (h : R.ValidLab L t (.prod M₁ M₂)) :
    R.ValidLab L (.snd t) M₂ := fun γ e ρ hρ D hD hK => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h γ (.inr e) ρ hρ D (by rw [e1]; exact hD) hK

end SafeRel

end Ref

end SSA.Designated
