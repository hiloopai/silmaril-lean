module

public import Silmaril.SSA.AssertionIdeas.Language.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Language.Thms

/-! # Source typing, locality and relative completeness on bare heaps -/

public section
namespace Silmaril.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset
open _root_.SSA _root_.SSA.SepAlg

universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S}
  {Γ : Ctx S} {L : S.LTy} {K : S.CTy} {G : C.Schemas} {t s : LTm S Γ L K}
  {U : C.Refine Γ K} {Q : C.Refine Γ (.lab L)}

/-- The original hypotheses suffice for the port's framed operation rule. -/
theorem specs_valid (loc : ∀ f a, Local (C.impl.eop f a))
    (ok : ∀ f a e, (C.contract f a).pre e ⊆ raw (C.impl.eop f a) ((C.contract f a).post e)) :
    C.Valid :=
  Proofs.SSA.AssertionIdeas.specs_valid loc ok

theorem typed_sound (v : C.Valid) (ht : C.Typed t U Q) :
    ∀ γ x, U γ x ⊆ raw (C.run t γ x) (Q γ) :=
  Proofs.SSA.AssertionIdeas.typed_sound v ht

theorem need_eq_raw (v : C.Valid) (p : C.Precise) (t : LTm S Γ L K)
    (γ : C.Env Γ) (x : C.Arg K) (B : Post H (C.Exit L)) :
    C.need t γ x B = raw (C.run t γ x) B :=
  Proofs.SSA.AssertionIdeas.need_eq_raw v p t γ x B

/-- Every term is local, even without a typing or a complete declared spec. -/
theorem run_local (loc : ∀ f a, Local (C.impl.eop f a))
    (t : LTm S Γ L K) (γ : C.Env Γ) (x : C.Arg K) : Local (C.run t γ x) :=
  Proofs.SSA.AssertionIdeas.run_local loc t γ x

theorem typed_iff_raw (v : C.Valid) (p : C.Precise) :
    C.Typed t U Q ↔ ∀ γ x, U γ x ⊆ raw (C.run t γ x) (Q γ) :=
  Proofs.SSA.AssertionIdeas.typed_iff_raw v p

/-- Full λ_lab, arbitrary exit records, all predicates and the Ext rule. -/
theorem targetD (v : C.Valid) (p : C.Precise) (g : C.Models G) :
    Derives C G t s U Q ↔ Relative C t s U Q :=
  Proofs.SSA.AssertionIdeas.targetD v p g

/-- The four heap specifications discharge all primitive assumptions. -/
theorem heap_complete (D : HeapTheory.Data) [DecidableEq D.Loc] [Infinite D.Loc]
    {Δ : Ctx D.sig} {M : D.sig.LTy} {B : D.sig.CTy} {r r' : LTm D.sig Δ M B}
    {P : D.spec.Refine Δ B} {R : D.spec.Refine Δ (.lab M)} :
    Derives D.spec (HeapTheory.Law D) r r' P R ↔ Relative D.spec r r' P R :=
  Proofs.SSA.AssertionIdeas.heap_complete D

end Silmaril.SSA.AssertionIdeas
