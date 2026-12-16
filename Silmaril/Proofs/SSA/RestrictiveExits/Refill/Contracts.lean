module

public import Silmaril.SSA.RestrictiveExits.Refill.Defs
public import Silmaril.SSA.HavocDerivations.Cover.Thms
public import Silmaril.SSA.HavocDerivations.Removal.Thms
public import Silmaril.SSA.ContextsComparison.Motion.Thms
public import Silmaril.SSA.OuterSoundness.Sound

/-! # Nonempty split contracts and semantic validity for the response tests -/

@[expose] public section
noncomputable section
namespace SSA.HavocIndependence.Arguments

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

theorem precise (n : Size) :
    ∀ γ, (((part (𝔸 := 𝔸) n).wk (A := .unit)).fam γ).Determinate := by
  cases n
  · exact formula_determinate (fml_ptAny_assn x 0)
  · apply formula_determinate (φ := ((BodyIn.ptAny x).star (BodyIn.ptAny z)).fml 0)
    rw [fml_star_assn _ _ _ 0 0, fml_ptAny_assn, fml_ptAny_assn, part, liftA_star]

theorem entails (a : Instruction) :
    (initial a).Entails (((specs 𝔸).sp a.code).preAt a.arg a.ghost) := by
  cases a
  · exact entails_refl _
  · simp only [Instruction.code, Instruction.arg, Instruction.ghost, write_preAt]
    exact fun _ _ h => ⟨_, h⟩
  · simp only [Instruction.code, Instruction.arg, Instruction.ghost, free_preAt]
    exact fun _ _ h => ⟨_, h⟩

private theorem pre (n : Size) (a : Instruction) :
    (entry n a).Entails (liftA T ((part n).star (((specs 𝔸).sp a.code).preAt a.arg a.ghost))) :=
  liftA_mono (fun γ _ ⟨u, v, p, q, j⟩ => ⟨u, v, p, entails a γ q, j⟩)

theorem typed (n : Size) (a : Instruction) (p : Placement) :
    D (.reg .part (exit n a) (program n a p) (entry n a) Fx.none) := by
  apply CDer.conseq .part _ (pre n a)
  rw [← star_emp (liftA T _), ← input_eq]
  apply HavocDerivations.typed (ε := Fx.none) p (precise n)
  rw [input_eq, wk_emp, star_emp]
  unfold exit resultType response
  refine SSA.Std.CDer.exit (𝓔 := eff 𝔸) (ε := Fx.none) .part (.var .z) (Fx.le_refl _) ?_
  rintro ⟨γ, t⟩ _ h
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using h

theorem cell_past (b : Bool) (a : Instruction) :
    D (.eqReg b (exit .one a) (program .one a .both) (program .one a .after) (entry .one a)) := by
  apply CDer.eqConseq _ (pre .one a)
  exact (response_iff (p := .both) (t := .after) (precise .one) (entails_refl _)).mpr
    (fun _ _ _ _ _ h => HavocDerivations.cell_past (l := x) (entails_refl _) h)

theorem semantics (n : Size) (a : Instruction) (p : Placement) (k : p = .both ∨ (p = .before ∧ a ≠ .free)) :
    TEqAt (exit (𝔸 := 𝔸) n a) (program n a p) (program n a .after) (entry n a) ∧
    PoolEqAt (program (𝔸 := 𝔸) n a p) (program n a .after) (entry n a) := by
  have guard : (entry n a).Entails ((liftA T ((part n).star
      (((specs 𝔸).sp a.code).preAt a.arg a.ghost))).star .top) :=
    fun γ w h => ⟨w, _, pre n a γ h, trivial, SepAlg.join_emp w⟩
  have val (i : Placement) := (OuterSoundness.standard (typed (𝔸 := 𝔸) n a i)).1
  rcases k with rfl | ⟨rfl, nf⟩
  · exact ContextsComparison.Motion.standard_past a.ghost (precise n) guard _ (val .both) (val .after)
  · have ne : a.code ≠ .free := by cases a <;> simp_all [Instruction.code]
    exact ContextsComparison.Motion.standard_commute ne a.ghost (precise n) guard _ (val .before) (val .after)

end SSA.HavocIndependence.Arguments
