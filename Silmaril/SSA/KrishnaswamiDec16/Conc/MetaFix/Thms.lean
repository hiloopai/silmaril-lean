module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBetaLab.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaFix

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaFix.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# (S7) `fix-nat` and `fix-diag` (notes/concurrent/theorems.md 6.1, equations.md 4.6)

```
fix (u[s/k₀]) (k'. t)        =  fix s (k'. t[⟨u[fst k'/k₀], snd k'⟩/k'])     fix-nat
fix s (k₁. fix k₁ (k₂. t))   =  fix s (k'. t[⟨k', snd k'⟩/k₂])               fix-diag
```

**From the typings of the parts.**  The notes give each rule with the typings of its parts:
`s : K'`, `u : K` in the stoup `k₀ : K'` and `t : M` in the stoup `k' : K & M` for fix-nat; `s : K`
and `t : M` in the stoup `k₂ : (K & M) & M` for fix-diag.  From them both sides are typed, by the
rule `fix` and (S4), so the rule of `CDer`, which has the typings of the two sides as premises, is
applied: `CDer.fixNat_of`, `CDer.fixDiag_of`.  As (S4), for derivations of `u` and `t` without
`ro-inv`, and laws closed under substitution.

**Neither side from the other.**  The typing of one side is not a rearrangement of that of the
other.  A typing of a side is a tree of `meet` and `∃` over instances of the rule `fix` ((S6)), and
an instance gives the typings of the parts of that side only.  The parts of the other side are
got by taking a substitution back, the converse of (S4), and that asks one type for the term that
was substituted, below every type at which the derivation uses it.  The stoup and its projections
have a least type.  A block does not: it may be typed at `(x : A) ⇒ P₁ ! φ₁` and at
`(x : A) ⇒ P₂ ! φ₂`, and `meet` gives `(x : A) ⇒ P₁ ∨ P₂ ! φ₁ ⊔ φ₂`, which is below neither when
the effects differ.  For fix-nat, from left to right, the term is `u = ⟨k₀, k₀⟩`, `t = fst k'`, at
`M = K₁ & K₂`, for a block `s` typed at `K₁` and at `K₂` and at no type below both: the left side
is `fix ⟨s, s⟩ (k'. fst k')`, typed by one rule `fix`, and no `K'` has `s : K'` and
`⟨k₀, k₀⟩ : K₁ & K₂` in the stoup `k₀ : K'`.

**The right side of that term is typed all the same** (`CDer.fix_pair_meet`): by `meet` of two
derivations, each with its own invariant, `K₁ & K₁` and `K₂ & K₂`, after subtyping at a label that
cannot be entered: `K₁ & K₁ ≤ K₁ & ((x : A) ⇒ ⊥ ! 1)`.  So the term does not refute that the
typing of one side gives that of the other; it shows that the derivation of the other side is not
made of the parts of the given one at their types.

**Not decided**: whether the typing of one side gives that of the other, for either rule.  No term
is known at which it fails.  In those tried the other side is typed as above: `meet` after `fix`,
one loop for each entry of `M`, with the other entries at fewer predicates (`then`) or at a type
that cannot be entered.  That takes the given derivation apart by entry, rule by rule, and is not
a rearrangement by the structural rules.  fix-diag from left to right does not use the converse of
(S4), since the two sides have the one body `t`: where the inner loop is typed by one instance of
`fix`, at `M₁ ≤ M`, the right side is typed at `M₁`; where it is the `meet` of two instances, at
`M₁` and `M₂`, the one loop of the right side asks an invariant below both, and `M₁ ⊓ M₂` is below
neither.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}
  {l : S.LTy} {L : LTyRD16 T.parts Γ l}

section Parts

variable (hlaw : CLawD16.SubstClosed 𝓔 Ax) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .roInv)

include hlaw hR

/-- **fix-nat, from the typings of its parts** (equations.md 4.6): `s : K'`, `u : K` in the stoup
`k₀ : K'`, and `t : M` in the stoup `k' : K & M` give the two sides at `M`, and the equation. -/
theorem CDerD16.fixNat_of {b : Bool} {k k' k'' : S.LTy} {K' : LTyRD16 T.parts Γ k''}
    {K : LTyRD16 T.parts Γ k'} {M : LTyRD16 T.parts Γ k} {s : CTmD16 T Γ l (.lab k'')}
    {u : CTmD16 T Γ k'' (.lab k')} {t : CTmD16 T Γ (.prod k' k) (.lab k)}
    (hs : CDerD16 Sg 𝓔 Ax (.lab .part L s K')) (hu : CDerOnD16 Sg 𝓔 Ax R (.lab .part K' u K))
    (ht : CDerOnD16 Sg 𝓔 Ax R (.lab .part (.prod K M) t M)) :
    CDerD16 Sg 𝓔 Ax (.eqLab b L (.fix (u.ssubst s) t)
      (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) :=
  CDerD16.proof_fixNat_of hlaw hR hs hu ht

/-- **fix-diag, from the typings of its parts** (equations.md 4.6): `s : K` and `t : M` in the
stoup `k₂ : (K & M) & M` give the two sides at `M`, and the equation. -/
theorem CDerD16.fixDiag_of {b : Bool} {k k' : S.LTy} {K : LTyRD16 T.parts Γ k'}
    {M : LTyRD16 T.parts Γ k} {s : CTmD16 T Γ l (.lab k')}
    {t : CTmD16 T Γ (.prod (.prod k' k) k) (.lab k)}
    (hs : CDerD16 Sg 𝓔 Ax (.lab .part L s K))
    (ht : CDerOnD16 Sg 𝓔 Ax R (.lab .part (.prod (.prod K M) M) t M)) :
    CDerD16 Sg 𝓔 Ax (.eqLab b L (.fix s (.fix .stoup t))
      (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) :=
  CDerD16.proof_fixDiag_of hlaw hR hs ht

end Parts

/-- The right side of fix-nat at `u = ⟨k₀, k₀⟩` and `t = fst k'`. -/
theorem CTmD16.fixNat_pair_fst {A : S.Ty} :
    (CTmD16.fst (.stoup) : CTmD16 T Γ (.prod (.prod (.arr A) (.arr A)) (.prod (.arr A) (.arr A)))
        (.lab (.prod (.arr A) (.arr A)))).ssubst
      (.pair ((CTmD16.pair .stoup .stoup).ssubst (.fst .stoup)) (.snd .stoup)) =
    .fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup)) := rfl

/-- **A block typed at two types, and the right side of fix-nat.**  For `s` typed at
`K₁ = (x : A) ⇒ P₁ ! φ₁` and at `K₂ = (x : A) ⇒ P₂ ! φ₂`, the right side of fix-nat at
`u = ⟨k₀, k₀⟩` and `t = fst k'`, which is `fix s (k'. fst ⟨⟨fst k', fst k'⟩, snd k'⟩)`, has the
type `K₁ & K₂` of the left side `fix ⟨s, s⟩ (k'. fst k')`.  No one instance of the rule `fix`
gives it when no type of `s` is below `K₁` and `K₂`: it is the `meet` of the loop at the invariant
`K₁ & K₁` and of the loop at the invariant `K₂ & K₂`, each used at a type whose other component
cannot be entered. -/
theorem CDerD16.fix_pair_meet {A : S.Ty} {P₁ P₂ : CAssnD16 T (A :: Γ)} {φ₁ φ₂ : Fx}
    {s : CTmD16 T Γ l (.lab (.arr A))} (h₁ : CDerD16 Sg 𝓔 Ax (.lab .part L s (.arr A P₁ φ₁)))
    (h₂ : CDerD16 Sg 𝓔 Ax (.lab .part L s (.arr A P₂ φ₂))) :
    CDerD16 Sg 𝓔 Ax (.lab .part L
      (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
      (.prod (.arr A P₁ φ₁) (.arr A P₂ φ₂))) :=
  CDerD16.proof_fix_pair_meet h₁ h₂

end Ref

end SSA
