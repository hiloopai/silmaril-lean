module

public import Silmaril.SSA.OuterSoundness.Defs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqEff.Thms
public import Silmaril.SSA.PoolBisim.Thms
import Silmaril.Proofs.SSA.OuterSoundness.Transfer

/-!
# When pool equality preserves effects

New T4 result using Neel Krishnaswami's P9b converse at token-free
parts and the unbounded Silmaril P7 theorem. The empty-token test
is also used in `DeterministicRule`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.OuterSoundness

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
  (hl : ∀ a, I.mach.LocalAct a) (hp : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)

/-- Ordinary heap assertions provide the required test at every input. -/
theorem AdmitsEmptyTokens.lift (P : Assn I Γ) (γ : I.env Γ) :
    AdmitsEmptyTokens T ((liftA T P).sat γ) :=
  fun _ h => ⟨.none, h.1, rfl, rfl⟩

theorem SequentialLabel.lam {A : S.Ty} {r : CTm T (A :: Γ) l .reg}
    (h : DeterministicRule.Sequential r) : SequentialLabel (.lam r) :=
  fun γ e => h (γ, e)

theorem region_iff {a b : CTm T Γ l .reg} {P : CAssn T Γ}
    (ha : DeterministicRule.Sequential a) (hb : DeterministicRule.Sequential b)
    (empty : ∀ γ, AdmitsEmptyTokens T (P.sat γ)) :
    CEqReg (EqSem.pool T he hi hw hl) L a b P ↔ CEqReg (EqSem.ofTEq T he hi hw hp) L a b P :=
  Proofs.region_iff he hi hw hl hp ha hb empty

include hp in
/-- All entry effect predicates transfer in both directions. -/
theorem region_effects {a b : CTm T Γ l .reg} {P : CAssn T Γ}
    (ha : DeterministicRule.Sequential a) (hb : DeterministicRule.Sequential b)
    (empty : ∀ γ, AdmitsEmptyTokens T (P.sat γ))
    (eq : CEqReg (EqSem.pool T he hi hw hl) L a b P) (δ : Fx) :
    CEffReg (EffSem.std he hi hw hl) L a P δ ↔ CEffReg (EffSem.std he hi hw hl) L b P δ := by
  have h := (region_iff he hi hw hl hp ha hb empty).mp eq
  have keep : (EqSem.ofTEq T he hi hw hp).KeepsEff _ := keepsEff_ofTEq he hi hw hl hp
  exact ⟨CEffReg.of_eq hw keep h.symm, CEffReg.of_eq hw keep h⟩

theorem label_iff {a b : CTm T Γ l (.lab k)} {P : LTyR T.parts Γ k}
    (ha : SequentialLabel a) (hb : SequentialLabel b)
    (empty : ∀ γ e, AdmitsEmptyTokens T (P.at γ e)) :
    CEqLab (EqSem.pool T he hi hw hl) L a b P ↔ CEqLab (EqSem.ofTEq T he hi hw hp) L a b P :=
  Proofs.label_iff he hi hw hl hp ha hb empty

include hp in
/-- All entry effect predicates transfer in both directions. -/
theorem label_effects {a b : CTm T Γ l (.lab k)} {P : LTyR T.parts Γ k}
    (ha : SequentialLabel a) (hb : SequentialLabel b)
    (empty : ∀ γ e, AdmitsEmptyTokens T (P.at γ e))
    (eq : CEqLab (EqSem.pool T he hi hw hl) L a b P) :
    CEffLab (EffSem.std he hi hw hl) L a P ↔ CEffLab (EffSem.std he hi hw hl) L b P := by
  have h := (label_iff he hi hw hl hp ha hb empty).mp eq
  have keep : (EqSem.ofTEq T he hi hw hp).KeepsEff _ := keepsEff_ofTEq he hi hw hl hp
  exact ⟨CEffLab.of_eq hw keep h.symm, CEffLab.of_eq hw keep h⟩

end SSA.OuterSoundness
