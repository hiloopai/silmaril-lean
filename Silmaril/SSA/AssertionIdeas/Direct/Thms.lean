module

public import Silmaril.SSA.AssertionIdeas.Direct.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Direct.Thms

/-! # Hoare types, relative equations and the two original translations -/

public section
namespace Silmaril.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset _root_.SSA
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S}
  {Γ Δ : Ctx S} {L M N : S.LTy} {K : S.CTy} {ε : Eff} {A : S.Ty}
  {U : C.Refine Γ K} {Q : C.Refine Γ (.lab L)}

/-- Includes labels and regions. Neither translation needs valid
instruction contracts for this equivalence of semantic judgments. -/
theorem relative_iff_D (t s : LTm S Γ L K) :
    Relative C t s U Q ↔ Direct C t.D s.D (entry C K U) (returns C K Q) :=
  Proofs.SSA.AssertionIdeas.relative_iff_D t s

/-- Reflection by dispatch, for an arbitrary record of exits. -/
theorem direct_iff_C (L : S.LTy) (a b : Tm S ε Γ L.erase)
    {P : C.Env Γ → Set H} {R : C.Refine Γ (.lab L)} :
    Direct C a b P R ↔ Relative C (a.C (LTm.dispatch L (.var .z) .stoup))
      (b.C (LTm.dispatch L (.var .z) .stoup)) (fun γ _ => P γ) R :=
  Proofs.SSA.AssertionIdeas.direct_iff_C L a b

/-- An arbitrary continuation need only agree at the direct
postcondition. -/
theorem Direct.cps {a b : Tm S ε Γ A} {P : C.Env Γ → Set H}
    {R : C.Env Γ → Post H (C.impl.ty A)} {r s : Reg S (A :: Γ) L}
    (e : Direct C a b P R)
    (k : Relative C r s (fun γ _ => R γ.1 γ.2) (fun γ => Q γ.1)) :
    Relative C (a.C r) (b.C s) (fun γ _ => P γ) Q :=
  Proofs.SSA.AssertionIdeas.Direct.cps e k

/-- Relative completeness for the direct calculus via the translated
region. The same bare Ext rule and primitive hypotheses are used. -/
theorem direct_complete (L : S.LTy) (a b : Tm S ε Γ L.erase)
    {P : C.Env Γ → Set H} {R : C.Refine Γ (.lab L)} {G : C.Schemas}
    (v : C.Valid) (p : C.Precise) (g : C.Models G) :
    Derives C G (a.C (LTm.dispatch L (.var .z) .stoup))
      (b.C (LTm.dispatch L (.var .z) .stoup)) (fun γ _ => P γ) R ↔ Direct C a b P R :=
  Proofs.SSA.AssertionIdeas.direct_complete L a b v p g

end Silmaril.SSA.AssertionIdeas
