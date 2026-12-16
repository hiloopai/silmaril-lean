module

public import Silmaril.Proofs.SSA.RestrictiveExits.Uniform.Measured

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Uniform.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {b : Bool}

open _root_.SSA.Std Uniform.Stages
variable {Γ : Ctx sig}

private abbrev Phase : sig.Ty := .sum .unit .unit
private def smaller (i j : (thr 𝔸).parts.ty Phase) : Prop :=
  i = .inl () ∧ j = .inr ()

private theorem equi (π : FinPerm 𝔸) (i j : (thr 𝔸).parts.ty Phase) (a : smaller i j) :
    smaller (π • i) (π • j) := by
  obtain ⟨rfl, rfl⟩ := a
  exact ⟨rfl, rfl⟩

private theorem wf : WellFounded (smaller (𝔸 := 𝔸)) :=
  ⟨fun x => .intro x fun y h => .intro y fun _ h' =>
    (Sum.inl_ne_inr (h.1.symm.trans h'.2)).elim⟩

private def atPhase (P : CAssn (thr 𝔸) Γ) (i : Tm sig .pure Γ Phase) :
    LTyR (thr 𝔸).parts (Phase :: Γ) ret :=
  .arr .unit (P.wk.and (Assn.eqTop i)).wk .none

private def phases (P : CAssn (thr 𝔸) Γ) : LTyR (thr 𝔸).parts (Phase :: Γ) live :=
  .prod (atPhase P (.inl .unit)) (atPhase P (.inr .unit))

variable (P : CAssn (thr 𝔸) Γ) (Q : CAssn (thr 𝔸) (.unit :: Γ)) (φ : Fx)
  (exit : ∀ γ, P.sat γ ⊆ Q.sat (γ, ()))

include exit in
private theorem decreases :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part
      (.prod (LTyR.arr .unit Q φ).wk ((phases P).lower smaller equi))
      ((body (Γ := Γ)).emb (thr 𝔸)).wk (phases P)) := by
  refine .pair _ (.subLab _ (.fst _ (.stoup _)) ?_) (.subLab _ (.fst _ (.snd _ (.stoup _))) ?_)
  · refine .arr ?_ (Fx.le_none _)
    rintro ⟨⟨γ, i⟩, x⟩ w ⟨hp, _⟩
    exact exit γ hp
  · refine .arr ?_ (Fx.le_none _)
    rintro ⟨⟨γ, i⟩, x⟩ w ⟨hp, hi⟩
    change i = (thr 𝔸).parts.val (.inr .unit) γ at hi
    simp only [Model.val] at hi
    refine ⟨.inl (), ⟨rfl, hi⟩, hp, ?_⟩
    change Sum.inl () = (thr 𝔸).parts.val (.inl .unit : Tm sig .pure Γ Phase) γ
    simp only [Model.val]

include exit in
theorem stages :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b (.arr .unit Q φ)
      (short.emb (thr 𝔸)) (padded.emb (thr 𝔸)) P) := by
  let extra : Lbl sig Γ (.prod ret (.prod live ret)) ret := .snd (.snd .stoup)
  have eq := (heap_measured (b := b) (s := .stoup) (t := body) (h := .fst .stoup)
    (u := .pair (LTm.dropR body) extra) (.fst .stoup)
    (.symm (by decide) (.fst_pair (by decide) _ _)) wf (.stoup _) (decreases P Q φ exit)).1
  refine .eqConseq (.congApp (.congSnd eq) .unit) ?_
  intro γ w hp
  refine ⟨.inr (), hp, ?_⟩
  change Sum.inr () = (thr 𝔸).parts.val (.inr .unit : Tm sig .pure Γ Phase) γ
  simp only [Model.val]

end Silmaril.SSA.RestrictiveExits.Uniform.Arguments
