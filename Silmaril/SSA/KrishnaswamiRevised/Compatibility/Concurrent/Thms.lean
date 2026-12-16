module

public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqAt.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Eff.Thms

/-!
# Concurrent validity, pool equations and effect order

New Silmaril proofs comparing Neel Krishnaswami's *ssa-v2* at `80df7ea` and
`dc29232`. The judgments are from `lean/SSA/Conc/` and the standard effect
model from `lean/SSA/Std/Eff.lean`. See `docs/ssa/guides/ssa-krishnaswami-revised.md`.

The machine and pool observations are shared. A pool equation is tested
on parts where **both** trees are safe. Strengthening safety narrows this
test domain. Consequently, pinned pool equations already apply to the
revised model. In the other direction we use precision to restore safety.
-/

public section

namespace SSA

open Nom
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Ref

variable {S : Sig} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 S W}
  {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {L' : LTyR T.parts Γ k} {r r' : CTm T Γ l .reg} {t : CTm T Γ l (.lab k)}
  {P : CAssn T Γ} {X : Type} [Nominal 𝔸 X] {c c' : T.Tr X}

/-- Restrict the old pool comparison to the revised safety domain. -/
theorem PoolEqT.toRevised (h : PoolEqT T c c') : PoolEqTRev T c c' := by
  intro D p hp hs hs'
  obtain ⟨u, v⟩ := h D p hp (Machine.SafeDRev.toPinned hs) (Machine.SafeDRev.toPinned hs')
  exact ⟨⟨hs, hs', u.shows⟩, ⟨hs', hs, v.shows⟩⟩

theorem PoolEqTRev.toPinned (h : PoolEqTRev T c c') (hP : ∀ φ, Precise T.sem φ) :
    PoolEqT T c c' := by
  intro D p hp hs hs'
  obtain ⟨u, v⟩ := h D p hp ((Machine.SafeDRev.iff_pinned hP).2 hs) ((Machine.SafeDRev.iff_pinned hP).2 hs')
  exact ⟨⟨hs, hs', u.shows⟩, ⟨hs', hs, v.shows⟩⟩

theorem PoolEqTRev.iff_pinned (hP : ∀ φ, Precise T.sem φ) :
    PoolEqTRev T c c' ↔ PoolEqT T c c' :=
  ⟨fun h => h.toPinned hP, PoolEqT.toRevised⟩

/-- Equality at a type requires safety in its conclusion. -/
theorem TEqAtRev.toPinned (h : TEqAtRev L r r' P) : TEqAt L r r' P :=
  fun γ q hq D hγ hd => (h γ q hq D hγ hd).toPinned

theorem TEqAtRev.iff_pinned (hP : ∀ φ, Precise T.sem φ) :
    TEqAtRev L r r' P ↔ TEqAt L r r' P :=
  ⟨TEqAtRev.toPinned, fun h γ q hq D hγ hd =>
    (Machine.TEqRev.iff_pinned hP).2 (h γ q hq D hγ hd)⟩

theorem CValidRegRev.iff_pinned (hP : ∀ φ, Precise T.sem φ) :
    CValidRegRev L r P ↔ CValidReg L r P := by
  simp only [CValidRegRev, CValidReg, SafeAtRev, SafeAt, Machine.SafeDRev.iff_pinned hP]

theorem CValidLabRev.iff_pinned (hP : ∀ φ, Precise T.sem φ) :
    CValidLabRev L t L' ↔ CValidLab L t L' := by
  simp only [CValidLabRev, CValidLab, SafeAtRev, SafeAt, Machine.SafeDRev.iff_pinned hP]

theorem CValidRegTRev.iff_pinned (hP : ∀ φ, Precise T.sem φ) :
    CValidRegTRev L r P ↔ CValidRegT L r P := by
  simp only [CValidRegTRev, CValidRegT, SafeAtTRev, SafeAtT, Machine.SafeDTotRev.iff_pinned hP]

theorem CValidLabTRev.iff_pinned (hP : ∀ φ, Precise T.sem φ) :
    CValidLabTRev L t L' ↔ CValidLabT L t L' := by
  simp only [CValidLabTRev, CValidLabT, SafeAtTRev, SafeAtT, Machine.SafeDTotRev.iff_pinned hP]

/-- (F5) and (F9). The satisfiability guard is necessary even for a single
predicate. At an impossible precondition, inhale is below the unit effect.
The unit has every predicate and inhale has none. -/
theorem CEffAlgRev.pred_le_iff (𝓔 : CEffAlgRev T) (π : Pred) (P : CAssn T Γ) :
    (∀ ε ε', 𝓔.le P ε ε' → 𝓔.pred π ε' → 𝓔.pred π ε) ↔ ¬ P.Entails .bot :=
  ⟨fun down h => 𝓔.not_inhale π (down _ _ (𝓔.le_bot _ _ h) (𝓔.pred_one π)),
    fun h ε ε' he => 𝓔.pred_le π P ε ε' he h⟩

/-- The original algebra violates (F9) at bottom. -/
theorem CEffAlg.not_inhale_le_one (𝓔 : CEffAlg T) (P : CAssn T Γ) :
    ¬ 𝓔.le P 𝓔.inhale 𝓔.one :=
  fun h => 𝓔.not_inhale .nb (𝓔.pred_le .nb P _ _ h (𝓔.pred_one .nb))

end Ref

namespace Std

/-- The two standard effect orders agree at every satisfiable precondition. -/
theorem effRev_le_iff {Γ : Ctx sig} (P : Ref.CAssn (thr 𝔸) Γ) (ε ε' : Fx) :
    (effRev 𝔸).le P ε ε' ↔ P.Entails .bot ∨ (eff 𝔸).le P ε ε' := Iff.rfl

theorem poolEqTRev_iff_pinned {X : Type} [Nominal 𝔸 X] {c c' : (thr 𝔸).Tr X} :
    Ref.PoolEqTRev (thr 𝔸) c c' ↔ Ref.PoolEqT (thr 𝔸) c c' :=
  Ref.PoolEqTRev.iff_pinned thr_precise

end Std
end SSA
