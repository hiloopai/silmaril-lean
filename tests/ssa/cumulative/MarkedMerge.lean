module

import Silmaril.SSA.KrishnaswamiCurrent.Thms

/-!
Silmaril examples combining Neel Krishnaswami’s guarded merge with
his marked systems and his orbit argument for a halted observer.
-/

universe u

namespace SSA.Ve4af7af9.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- An inherited mark gives a marked move, and an old thread's mark
gives a step at a marked state. Both count in the marked system. -/
private theorem mergeMarks (w1 : NomSepAlg.W1 𝔸 W) (eqv : M.Equivariant) (inv : M.NoInvent)
    (pers : ∀ a, M.PersAct a) (loc : ∀ a, M.LocalAct a)
    (form : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (tok : TokNamed sem) (named : E.Named G) {F : E.Q → Prop}
    (fixed : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {π : FinPerm 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {z : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (related : LibJoinF M sem E G π v z m) (run : (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Inf v) :
    (markSys M sem E F).Inf z := by
  refine Sys.inf_of (R := fun s t => ∃ ρ n, LibJoinF M sem E G ρ s t n)
    ?_ ?_ ⟨π, m, related⟩ run
  · rintro s t s' ⟨ρ, n, rel⟩ path
    obtain ⟨ρ', t', n', reach, rel'⟩ :=
      libJoinF_reach w1 eqv inv pers loc form tok named F rel path
    exact ⟨t', Sys.mark_reach_iff.mpr reach, ρ', n', rel'⟩
  · rintro s t s' ⟨ρ, n, rel⟩ move
    obtain ⟨ρ', t', n', step | inherited, rel'⟩ :=
      libJoinF_move w1 eqv inv pers loc form tok named F rel move
    · have mark : F t.2.2 := by
        rw [rel.base.base.env]
        exact fixed ρ rel.base.base.fixG _ (step.1 rfl)
      exact ⟨t, t', .refl _, .inr (.inl ⟨step.2, fun _ => mark⟩), ρ', n', rel'⟩
    · exact ⟨t, t', .refl _, .inl inherited, ρ', n', rel'⟩

/-- A prefix of the recipient may lead to the merge point at either
value of the halt bit. The original reservation determines the orbit.
The conclusion names the original observer state exactly. -/
private theorem mergedDivAt (w1 : NomSepAlg.W1 𝔸 W) (eqv : M.Equivariant) (inv : M.NoInvent)
    (pers : ∀ a, M.PersAct a) (loc : ∀ a, M.LocalAct a)
    (form : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (tok : TokNamed sem) {D : Finset 𝔸} (sub : D ⊆ G) {σ : Cfg 𝔸 S W Fml X} {q q₀ : E.Q}
    (known : Known E D σ q) :
    let H := fun q' : E.Q => ∃ ρ : FinPerm 𝔸, (∀ a ∈ D, ρ a = a) ∧ q' = ρ • q₀
    let F := fun r : (E.halt H).Q => r.2 = true ∧ H r.1
    ∀ {π v z m}, LibJoinF M sem (E.halt H) G π v z m →
      (sys M sem E).Reach (D, σ, q) (z.1, z.2.1, z.2.2.1) →
      (sys M sem (SSA.SC.Pool.Env.liberal M sem (E.halt H) F)).Inf v →
      DivAt M sem E D σ q q₀ := by
  intro H F π v z m rel path run
  have orbit : ∀ ρ : FinPerm 𝔸, (∀ a ∈ G, ρ a = a) → ∀ r, H r → H (ρ • r) := by
    rintro ρ fixes _ ⟨κ, kept, rfl⟩
    refine ⟨ρ * κ, fun a ha => ?_, (mul_smul ρ κ q₀).symm⟩
    rw [FinPerm.mul_apply, kept a ha, fixes a (sub ha)]
  have hi := mergeMarks w1 eqv inv pers loc form tok ((known.env.mono sub).halt orbit)
    (F := F) (fun ρ fixes _ h => ⟨h.1, orbit ρ fixes _ h.2⟩) rel run
  have quiet : ∀ s acc t, F s.2.2 → ¬ (sys M sem (E.halt H)).move s acc t := by
    rintro s acc t hf hm
    cases hm with
    | mk _ obs _ _ _ => exact Bool.noConfusion (hf.1.symm.trans obs.1)
  have stays : ∀ s t, F s.2.2 → (sys M sem (E.halt H)).tr s t → F t.2.2 := by
    rintro s t hf (step | ⟨acc, move⟩)
    · cases step with
      | mk _ _ _ => exact hf
    · exact (quiet _ acc _ hf move).elim
  rcases Sys.mark_inf_cases (Up := fun _ _ => False) stays
    (fun s a t hf hm => (quiet s a t hf hm).elim) (fun _ _ h => h.elim) hi with
    inherited | ⟨w, reach, mark, div⟩
  · obtain ⟨_, _, _, move, _⟩ := inherited.unfold
    cases move with
    | mk _ obs _ _ _ => exact Bool.noConfusion obs.2.1
  · obtain ⟨A, τ, r, b⟩ := w
    obtain ⟨_, ρ, fixes, rfl⟩ : b = true ∧ H r := mark
    let proj := halt_sim (M := M) (sem := sem) H
    obtain ⟨_, reach', rfl⟩ := proj.reach rfl reach
    exact DivAt.rename eqv form known fixes ⟨A, τ, path.trans reach', proj.div rfl div⟩

#print axioms mergeMarks
#print axioms mergedDivAt

end SSA.Ve4af7af9.SC.Pool
