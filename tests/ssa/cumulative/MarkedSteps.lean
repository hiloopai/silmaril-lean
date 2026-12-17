module

import Silmaril.SSA.KrishnaswamiCurrent.Thms

/-!
A Silmaril client of Neel Krishnaswami's backward simulation at a marking.
On a run of pool steps only, the lazy observer stays fixed. Each step
can give an actual marked move of the liberal observer.
-/

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open scoped ProdAlg

/-- Krishnaswami uses the halted bit and an orbit under permutations
fixing `D` in `PoolLoopCong6`. This is `hFeq` for any `G` containing `D`. -/
example {𝔸 W Fml Y : Type u} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {D G : Finset 𝔸} (q₀ : E.Q) (sub : D ⊆ G) :
    let Hh := fun q : E.Q => ∃ ρ : FinPerm 𝔸, (∀ a ∈ D, ρ a = a) ∧ q = ρ • q₀
    let Fh := fun q : (E.halt Hh).Q => q.2 = true ∧ Hh q.1
    ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, Fh q → Fh (π • q) := by
  rintro Hh Fh π fixes q ⟨halted, ρ, fixed, state⟩
  refine ⟨halted, π * ρ, ?_, ?_⟩
  · intro a ha
    rw [FinPerm.mul_apply, fixed a ha, fixes a (sub ha)]
  · change π • q.1 = (π * ρ) • q₀
    rw [state, mul_smul]

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {bs : List (𝔸 × 𝔸)}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

/-- At a backward entry the empty list is always admissible. -/
example (h : BackStart M sem E own G Rs F D σ x) : PrAt [] x := by
  refine ⟨[], by simp [h.bound], ?_⟩
  constructor <;> simp [h.bound]

/-- Excluding reachable bottom forces a divergence witness to keep
taking steps. For any admissible list, construct a known target with
infinitely many marked moves in the ordinary system. -/
example (H : BackHyp M sem E fz own G) (h : BackStart M sem E own G Rs F D σ x)
    (equiv : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (marked : F x.env.env) (pr : PrAt bs x)
    (div : (sys M sem (Env.lazyOf M sem E G Rs F)).Div (D, σ, Sum.inl x))
    (ok : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).SReach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty ∧ SafeActs M v.2.1 ∧ ¬ v.2.1.AtBot) :
    let d := D ∪ (bs.map Prod.snd).toFinset
    ∃ τ o, LzBackT M sem E F fz bs ⟨∅⟩ D σ x.shown x d τ o ∧
      Known (SSA.SC.Pool.Env.liberal M sem E F) d τ o ∧
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Inf (d, τ, o) := by
  let L := Env.lazyOf M sem E G Rs F
  let q : L.Q := Sum.inl x
  obtain ⟨τ, o, rel, kn, _⟩ := h.target H equiv (ok _ .refl).1 pr
  refine ⟨τ, o, rel, kn, ?_⟩
  obtain ⟨I, init, next⟩ := div
  refine ⟨fun v => ∃ a p gh, I (a, p, q) ∧
    (sys M sem L).SReach (D, σ, q) (a, p, q) ∧ Known L a p q ∧
    BackInvAt M sem E own G Rs F ((a, p, q), gh) ∧
    LzBackT M sem E F fz bs gh a p x.shown x v.1 v.2.1 v.2.2,
    ⟨D, σ, ⟨∅⟩, init, .refl, h.known, BackStart.inv H h, rel⟩, ?_⟩
  rintro ⟨b, t, y⟩ ⟨a, p, gh, hi, path, known, inv, related⟩
  obtain ⟨out, safe, noBot⟩ := ok _ path
  obtain ⟨v, step, hv⟩ := (next _ hi).resolve_left noBot
  have path' := Relation.ReflTransGen.tail path step
  have known' := Known.step H.w1 known step
  have out' := (ok _ path').1
  cases step with
  | mk fit move fresh =>
    have bk := BkStep.mk (L := L) (gh := gh) fit move fresh
    have inv' := backInvOk H _ _ (.inl bk) known rfl rfl safe out out' inv
    obtain ⟨b', t', y', rel', mv⟩ :=
      backStepOk H a p q gh _ b t y related inv known rfl bk safe out out' pr inv'
    exact ⟨_, (b', t', y'), .refl _, mv true (fun _ => related.env_eq.symm ▸ marked),
      _, _, _, hv, path', known', inv', rel'⟩

end SSA.V710257e1.SC.Pool
