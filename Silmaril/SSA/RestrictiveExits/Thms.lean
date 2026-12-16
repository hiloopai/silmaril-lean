module

public import Silmaril.SSA.RestrictiveExits.Contracts
public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.Standard

/-!
# S8 at arbitrary exit assertions

New results for Neel Krishnaswami's λ_lab and the pinned threaded calculus.
See `docs/projects/compilers/ssa-restrictive-exits.md` for hypotheses and limitations.
-/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}

open ConcurrentSyntax (BasicEq Within)

variable {L : LTyR T.parts Γ l} {M : Refinement T Γ p} {u v : LTm S Γ l p}
  {R : CRule → Prop} {μ : Mode}

theorem wp_mono (t : CTm T Γ l p) (γ : I.env Γ) : Monotone (wp Sg B t γ) :=
  Proofs.mono t γ

/-- Arbitrary exit families, even without equivariance. -/
theorem wp_equal (eq : BasicEq u v) (γ : I.env Γ) (Q : Family T (I.lab l)) :
    wp Sg B (u.emb T) γ Q = wp Sg B (v.emb T) γ Q :=
  Proofs.wp_equal eq γ Q

theorem admits_iff (eq : BasicEq u v) :
    Admits Sg B L (u.emb T) M ↔ Admits Sg B L (v.emb T) M :=
  ⟨Proofs.transfer eq, Proofs.transfer (.symm (by decide) eq)⟩

/-- The equation in the unmodified calculus, with either thread-law flag. -/
theorem lift (eq : BasicEq u v) (h : Admits Sg B L (u.emb T) M) :
    CEq Sg 𝓔 Ax b (equation L u v M) :=
  Proofs.lift eq h

theorem type_reg {r : Reg S Γ l} {P : CAssn T Γ} (h : Admits Sg B L (r.emb T) P) :
    Typed Sg 𝓔 Ax L r P := by
  obtain ⟨ε, d⟩ := Proofs.typed_reg (𝓔 := 𝓔) h
  exact ⟨ε, Proofs.extend d⟩

theorem type_lab {t : Lbl S Γ l k} {N : LTyR T.parts Γ k} (h : Admits Sg B L (t.emb T) N) :
    Typed Sg 𝓔 Ax L t (N.set .none) :=
  Proofs.extend (Proofs.typed_lab h)

/-- Recover the first endpoint's effect after lifting. -/
theorem same_reg {r s : Reg S Γ l} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (eq : BasicEq r s) (h : Admits Sg B L (r.emb T) P)
    (d : CDer Sg 𝓔 Ax (.reg .part L (r.emb T) P ε)) :
    CDer Sg 𝓔 Ax (.reg .part L (s.emb T) P ε) :=
  Proofs.same_reg eq h d

theorem same_lab {s t : Lbl S Γ l k} {N : LTyR T.parts Γ k}
    (eq : BasicEq s t) (h : Admits Sg B L (s.emb T) N)
    (d : CDer Sg 𝓔 Ax (.lab .part L (s.emb T) N)) :
    CDer Sg 𝓔 Ax (.lab .part L (t.emb T) N) :=
  Proofs.same_lab eq h d

/-- Only the read-only invariant rule is excluded. -/
theorem without_inv (no : ¬ R .roInv) (h : TypedOn Sg 𝓔 Ax R μ L u M) :
    ∃ B, Admits Sg B L (u.emb T) M :=
  Proofs.without_inv no h

theorem lift_without_inv (eq : BasicEq u v) (no : ¬ R .roInv) (h : TypedOn Sg 𝓔 Ax R μ L u M) :
    CEq Sg 𝓔 Ax b (equation L u v M) :=
  lift eq (without_inv no h).choose_spec

/-- Track read-only effects instead. Only symbols in the first endpoint are tested. -/
theorem graded (no : ¬ (R .eqEffectReg ∨ R .eqEffectLab)) (hu : Within (RespectsRO Sg 𝓔) u)
    (h : TypedOn Sg 𝓔 Ax R μ L u M) : ∃ B, Admits Sg B L (u.emb T) M :=
  Proofs.graded no hu h

theorem lift_graded (eq : BasicEq u v) (no : ¬ (R .eqEffectReg ∨ R .eqEffectLab))
    (hu : Within (RespectsRO Sg 𝓔) u) (h : TypedOn Sg 𝓔 Ax R μ L u M) :
    CEq Sg 𝓔 Ax b (equation L u v M) :=
  lift eq (graded no hu h).choose_spec

/-- Full endpoint typing, including equality-based effects. -/
theorem unchanged (hu : Within (Unchanged Sg) u) (h : Typed Sg 𝓔 Ax L u M) :
    ∃ B, Admits Sg B L (u.emb T) M :=
  Proofs.unchanged hu h

theorem lift_unchanged (eq : BasicEq u v) (hu : Within (Unchanged Sg) u)
    (h : Typed Sg 𝓔 Ax L u M) : CEq Sg 𝓔 Ax b (equation L u v M) :=
  lift eq (unchanged hu h).choose_spec

/-- A pure first endpoint permits all typing rules and arbitrary specifications.
The equational path and second endpoint need not be pure. -/
theorem lift_pure (eq : BasicEq u v) (pure : u.Pure) (h : Typed Sg 𝓔 Ax L u M) :
    CEq Sg 𝓔 Ax b (equation L u v M) :=
  lift_unchanged eq (Proofs.within_pure pure) h

theorem reg_iff {r : Reg S Γ l} {P : CAssn T Γ} (hr : Within (Unchanged Sg) r) :
    Typed Sg 𝓔 Ax L r P ↔ ∃ B, Admits Sg B L (r.emb T) P :=
  ⟨unchanged hr, fun h => type_reg h.choose_spec⟩

section Standard

open _root_.SSA.Std

theorem read_unchanged : Unchanged (specs 𝔸) .read := Proofs.read_unchanged

theorem choice_unchanged : Unchanged (specs 𝔸) .ch := Proofs.choice_unchanged

theorem std_ro (f : SEOp) : RespectsRO (specs 𝔸) (eff 𝔸) f := Proofs.std_ro f

/-- All heap actions, both modes, both equation flags and arbitrary region axioms. -/
theorem lift_std {Γ : Ctx sig} {l : sig.LTy} {p : sig.CTy} {u v : LTm sig Γ l p}
    {Ax : CAx (thr 𝔸)} {L : LTyR (thr 𝔸).parts Γ l} {M : Refinement (thr 𝔸) Γ p}
    (eq : BasicEq u v) (h : TypedOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect μ L u M) :
    CEq (specs 𝔸) (eff 𝔸) Ax b (equation L u v M) :=
  lift_graded eq CRule.NoEqEffect.not_or (ConcurrentSyntax.within_all _ std_ro u) h

end Standard

end Silmaril.SSA.RestrictiveExits
