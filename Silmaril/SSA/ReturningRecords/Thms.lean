module

public import Silmaril.SSA.ReturningRecords.Defs
public import Silmaril.SSA.BaseRuleRepair.Records.Defs
import Silmaril.Proofs.SSA.ReturningRecords.Substitution

/-! New normalization and record equations for Neel Krishnaswami's *ssa-v2*.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section
namespace SSA.ReturningRecords

open Ref SSA.Std RecordSaturation Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}

/-- One returning run suffices for a λ_lab equation to a loop-free heap
program after any symbolic substitution with the same input sum tags.
No typing, heap bound, or agreement on individual addresses is required. -/
theorem normalize {r : Reg sig Γ l} {γ : (model N).env Γ} {σ : Subst Γ Δ}
    {w B y q} (ok : HeapProgram r) (h : Fits σ γ)
    (run : (model N).M.Exits ((realize (model N) r).den γ) w B y q) :
    ∃ s, Straight s ∧ LEqv (r.subst σ) s :=
  Proofs.normalize ok h run

open HeapTypicality BaseRuleRepair

variable {L : LTyR (model N) Γ l} {M Y : LTyR (model N) Γ k} {t u : Lbl sig Γ l k}

/-- A total typing discharges the run test, regardless of entry or exit effects. -/
theorem returns_of_total (d : Der (specs N) (effects N) (.lab .tot L (realize (model N) t) M)) :
    ReturnsOn t M :=
  Proofs.total d

/-- Typed C2 for returning recursive heap regions. Only the left region needs a
returning-run test. Compare outcomes on every owned heap without adjoining a frame. -/
theorem region_iff {r s : Reg sig Γ l} {P : Assn (model N) Γ} {ε δ : Fx}
    (hr : HeapProgram r) (hs : HeapProgram s) (ret : ReturnsFrom r P)
    (a : Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε))
    (b : Der (specs N) (effects N) (.reg .part L (realize (model N) s) P δ)) :
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) ↔
      ∀ γ w, w ∈ P.sat γ →
        (model N).M.out ((realize (model N) r).den γ) w = (model N).M.out ((realize (model N) s).den γ) w :=
  ⟨Proofs.agree, Proofs.decides hr hs (a.subEffectReg (Fx.le_none _)) (b.subEffectReg (Fx.le_none _)) ret⟩

/-- The corresponding exact test at every entry of a label record. -/
theorem label_iff (ht : HeapProgram t) (hu : HeapProgram u) (ret : ReturnsOn t M)
    (a : Der (specs N) (effects N) (.lab .part L (realize (model N) t) (M.set .none)))
    (b : Der (specs N) (effects N) (.lab .part L (realize (model N) u) (M.set .none))) :
    Der (specs N) (effects N) (.eqLab L (realize (model N) t) (realize (model N) u) M) ↔
      ∀ γ x w, w ∈ M.at γ x →
        (model N).M.out ((realize (model N) t).den γ x) w =
          (model N).M.out ((realize (model N) u).den γ x) w :=
  ⟨fun h γ x w hw => (Proofs.sound h).2.2 γ x w hw _ w (SepAlg.join_emp w), Proofs.of_bare ht hu a b ret⟩

/-- Base §4.11, theory §1.9. The domains may overlap arbitrarily.
Neither equation proof is restricted. -/
theorem meet (ht : HeapProgram t) (hu : HeapProgram u) (ret : ReturnsOn t (M.meet Y))
    (d : TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) M)
    (e : TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) Y) :
    TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) (M.meet Y) :=
  Proofs.meet ht hu ret d e

/-- Hide any witness sort absent from the terms and stoup. Neither the
argument's support nor the witness's support is restricted. -/
theorem ex {A : sig.Ty} {B : LTyR (model N) (A :: Γ) k} (ht : HeapProgram t) (hu : HeapProgram u)
    (ret : ReturnsOn t B.ex)
    (d : TypedEquation (specs N) (effects N) L.wk (realize (model N) t).wk (realize (model N) u).wk B) :
    TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) B.ex :=
  Proofs.ex ht hu ret d

/-- Arbitrary simultaneous pure substitution, even if it drops names from the
target environment. Only the endpoints are tested, never the transitivity path. -/
theorem substitute_reg {r s : Reg sig Γ l} {P : Assn (model N) Γ} (σ : Subst Γ Δ)
    (hr : HeapProgram r) (hs : HeapProgram s) (ret : ReturnsFrom r P)
    (d : Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P)) :
    Der (specs N) (effects N)
      (.eqReg (L.substS σ) ((realize (model N) r).subst σ) ((realize (model N) s).subst σ) (P.substS σ)) :=
  Proofs.substitute_reg σ hr hs ret d

/-- The record version of substitution. The equation supplies its own two
partial typings under the original contracts. -/
theorem substitute_lab (σ : Subst Γ Δ) (ht : HeapProgram t) (hu : HeapProgram u) (ret : ReturnsOn t M)
    (d : Der (specs N) (effects N) (.eqLab L (realize (model N) t) (realize (model N) u) M)) :
    TypedEquation (specs N) (effects N) (L.substS σ) ((realize (model N) t).subst σ)
      ((realize (model N) u).subst σ) (M.substS σ) :=
  Proofs.substitute_lab σ ht hu ret d

end SSA.ReturningRecords
