module

public import Silmaril.Proofs.SSA.BasePreservation.RootBeta.Pair

/-! Both projection equations work in either direction.
The ignored term is typed by factoring a constant top label. -/

public section

namespace SSA.BasePreservation.RootBeta.Proofs

open Nom Ref SSA.Std BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)} {Γ : Ctx sig}
  {A : sig.Ty} {l k k' : sig.LTy} {L : LTyR (model N) Γ l} {μ : Mode} {ε : Fx}

variable {M : LTyR (model N) Γ k} {s t : RTm (model N) Γ l (.lab k)}

private theorem equation (b : LabBeta s t) (hp : projection s)
    (d : D S (.lab μ L s M)) (h : D S (.lab μ L t M)) : D S (.eqLab L s t M) := by
  cases b with
  | fst => exact .andBeta1 (part d) (part h)
  | snd => exact .andBeta2 (part d) (part h)
  | slet | fix => exact hp.elim

private def Stable (S : Specs (model N)) : Judg (model N) (HeapTypicality.effects N) → Prop
  | .lab μ L s M => ∀ t, LabBeta s t → projection s → D S (.lab μ L t M)
  | _ => True

private theorem stable {j} (d : D S j) : Stable S j := by
  induction d
  all_goals try exact trivial
  all_goals intro t b hp
  case subLab h ih => exact .subLab (ih t b hp) h
  case narrowLab h ih => exact .narrowLab (ih t b hp) h
  case meet ih ik => exact .meet (ih t b hp) (ik t b hp)
  case frameLab F ih => exact .frameLab (ih t b hp) F
  case thenLab φ ih => exact .thenLab (ih t b hp) φ
  case exLab ih => exact .exLab (ih _ (labBeta_wk b _) (by cases b <;> exact hp))
  case forgetLab ih => exact .forgetLab (ih t b hp)
  case eqEffectLab d he e a ih _ _ =>
    have h := ih t b hp
    exact .eqEffectLab h he (.transLab (.effEqLab (.symmLab (equation b hp d h)) rfl he) e) a
  case fst d _ => cases b; exact (pair_iff.mp d).1
  case snd d _ => cases b; exact (pair_iff.mp d).2
  all_goals exact hp.elim

theorem project (b : LabBeta s t) (hp : projection s) (d : D S (.lab μ L s M)) :
    D S (.lab μ L t M) ∧ D S (.eqLab L s t M) := by
  have h := stable d t b hp
  exact ⟨h, equation b hp d h⟩

private theorem unused (u : RTm (model N) Γ l (.lab k')) :
    ∃ K, D S (.lab μ L u K) := by
  obtain ⟨K, hu, _⟩ := Expansion.factor_lab (t := u) (s := .top) (m := μ) (L := L)
    (G := S) (.top (by unfold Standard.NoInv; decide))
  exact ⟨K, toDer hu⟩

theorem expand (b : LabBeta s t) (hp : projection s) (d : D S (.lab μ L t M)) :
    D S (.lab μ L s M) ∧ D S (.eqLab L s t M) := by
  suffices h : D S (.lab μ L s M) from ⟨h, equation b hp h d⟩
  cases b with
  | fst _ u =>
    obtain ⟨_, hu⟩ := unused (S := S) (μ := μ) (L := L) u
    exact .fst (.pair d hu)
  | snd u _ =>
    obtain ⟨_, hu⟩ := unused (S := S) (μ := μ) (L := L) u
    exact .snd (.pair hu d)
  | slet | fix => exact hp.elim

end SSA.BasePreservation.RootBeta.Proofs
