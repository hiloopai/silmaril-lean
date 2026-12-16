module

public import Silmaril.SSA.Krishnaswami.Conc.EqSem.Thms
public import Silmaril.SSA.Krishnaswami.Conc.SameTree.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Derived.Labels

/-! # Label equations and variant simulation in Neel Krishnaswami’s concurrent §4.11 -/

public section

namespace SSA.ContextsComparison.Derived

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k m : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
  {N : LTyR T.parts Γ m} {P : CAssn T Γ} {b : Bool}

variable {E : EqSem T} {A : S.Ty} {φ : Fx} {t t' : CTm T Γ l (.lab k)}

/-- Arrow extensionality in the calculus. Keep both η-expansion typings. -/
theorem extensional {u v : CTm T Γ l (.lab (.arr A))} {B : CAssn T (A :: Γ)}
    (hu : CDer Sg 𝓔 Ax (.lab .part L u (.arr A B φ)))
    (hv : CDer Sg 𝓔 Ax (.lab .part L v (.arr A B φ)))
    (hu' : CDer Sg 𝓔 Ax (.lab .part L (.lam (.app u.wk (.var .z))) (.arr A B φ)))
    (hv' : CDer Sg 𝓔 Ax (.lab .part L (.lam (.app v.wk (.var .z))) (.arr A B φ)))
    (eq : CDer Sg 𝓔 Ax (.eqReg b L.wk (.app u.wk (.var .z)) (.app v.wk (.var .z)) B)) :
    CDer Sg 𝓔 Ax (.eqLab b L u v (.arr A B φ)) :=
  Proofs.extensional hu hv hu' hv' eq

/-- The input of a label meet is a union, even for products of labels. -/
theorem meet {K : LTyR T.parts Γ k} (h : CEqLab E L t t' M) (h' : CEqLab E L t t' K) :
    CEqLab E L t t' (M.meet K) :=
  Proofs.meet h h'

/-- Open the witness with its names known, then forget just those names. -/
theorem exists_label {K : LTyR T.parts (A :: Γ) k} (h : CEqLab E L.wk t.wk t'.wk K) :
    CEqLab E L t t' K.ex :=
  Proofs.exists_label h

/-- A known left summand suffices on the environments with an admissible input. -/
theorem branch (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {B : S.Ty} {v : Tm S .pure Γ (.sum A B)} {u : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} {s : CTm T (B :: Γ) l .reg}
    (h : CValidReg L (.case v r s) P) (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = .inl (I.val u γ)) :
    CEqReg E L (.case v r s) (r.subst₁ u) P :=
  Proofs.branch hE hW h eq

/-- A typed region cannot distinguish replacements of a label with empty entry domain. -/
theorem dead_block (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {r : CTm T Γ (.prod k m) .reg} (hr : CValidReg (.prod M N) r P) (ht : CValidLab L t M)
    (empty : ∀ γ x, N.at γ x = ∅) (u v : CTm T Γ l (.lab m)) :
    CEqReg E L (.slet (.pair t u) r) (.slet (.pair t v) r) P :=
  Proofs.dead_block hE hW hr ht empty u v

/-- With an equivariant well-founded variant on the first loop, a commuting
square implies simulation at any equality model. The second loop only
needs partial validity. The mediator need not be total or deterministic. -/
theorem variant (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {i : S.LTy} {J : LTyR T.parts (A :: Γ) i} {s : CTm T Γ l (.lab k)}
    {f : CTm T Γ (.prod k i) (.lab i)} {g : CTm T Γ (.prod k m) (.lab m)}
    {z : CTm T Γ m (.lab i)} (ρ : T.parts.ty A → T.parts.ty A → Prop)
    (eqv : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)) (wf : WellFounded ρ)
    (hs : CValidLab L s M) (hf : CValidLab (.prod M.wk (J.lower ρ eqv)) f.wk J)
    (hg : CValidLab (.prod M N) g N)
    (square : CEqLab E (.prod M N)
      (f.ssubst (.pair (.fst .stoup) (z.ssubst (.snd .stoup)))) (z.ssubst g) J.ex) :
    CEqLab E L (.fix s f) (z.ssubst (.fix s g)) J.ex :=
  Proofs.variant hE hW ρ eqv wf hs hf hg square

end SSA.ContextsComparison.Derived
