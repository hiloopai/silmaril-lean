module

public import Silmaril.SSA.HeapInterference.Equations
public import Silmaril.SSA.Krishnaswami.Ref.Replace.Thms

public section

namespace SSA.HeapInterference.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem noChoice (n : ℕ) :
    NoChoice (((cell 𝔸 (some n)).wk (A := .base SBase.loc)).wk (A := .unit)) := by
  constructor
  · intro δ _ _ _ _ h h'
    exact exact_cell n δ.1 h h'
  · intro δ _ _ _ _ _ _ _ _ _ _ _
    rfl

theorem fresh_post (n : ℕ) :
    let Q := ((cell 𝔸 (some n)).wk (A := .base SBase.loc)).wk (A := .unit)
    (Assn.ex ((Q.ren Ren.swap).and Assn.fresh₂)) = (cell 𝔸 (some n)).wk := by
  dsimp only
  apply Assn.ext
  intro γ
  ext h
  constructor
  · rintro ⟨y, hh, _⟩
    exact hh
  · intro hh
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) γ.1)
    exact ⟨y, hh, by change Disjoint (supp y) (supp γ.1); rw [supp_name]; simpa using hy⟩

theorem write_exact (μ : Mode) (m n : ℕ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ (target 𝔸 n) (write 𝔸 n) (liftA (thr 𝔸) (cell 𝔸 (some m)))
        (Fx.both Fx.detNb Fx.one)) := by
  exact CDer.conseq μ (write_typed μ n) (liftA_mono (pt_entails_ptAny _ _))

theorem specification_typed (m n : ℕ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (target 𝔸 n) (specification 𝔸 m n) (liftA (thr 𝔸) (cell 𝔸 (some m)))
        (Fx.both Fx.detNb (Fx.both Fx.detNb (Fx.both Fx.none Fx.one)))) := by
  unfold specification
  refine CDer.conseq .part (CDer.exhale (𝓔 := eff 𝔸) .part
    (F := .emp) (ε := Fx.both Fx.detNb (Fx.both Fx.none Fx.one)) .unit ?_ ?_) ?_
  · intro γ
    rw [family_eq]
    exact determinate _ _
  · refine CDer.conseq .part (CDer.new (𝓔 := eff 𝔸) .part
      (P := .emp) (ε := Fx.both Fx.none Fx.one) ?_) (and_entails_left _ _)
    refine CDer.conseq .part (CDer.inhale (𝓔 := eff 𝔸)
      (F := .emp) (ε := Fx.one) ?_) (and_entails_left _ _)
    rw [wk_emp, star_emp]
    exact CDer.exit .part (.var .z) (Fx.le_refl _) fun _ _ h => h
  · rw [star_emp]
    exact entails_refl _

theorem den_specification (γ : (model 𝔸).env ctx) (m n : ℕ) :
    (specification 𝔸 m n).den γ = Tree.thrF (giveUp γ.2 (some m)
      (Tree.bind (model 𝔸).new fun _ => takeBack γ.2 (some n) (Tree.ret .unit))) := by
  rw [specification, den_exhale, giveUp, Tree.thrF_bind, family_eq]
  congr 1
  funext a
  change (CTm.new (.inhale .unit (cell 𝔸 (some n)).wk.wk.wk (.app .stoup (.var .z))) :
    CTm (thr 𝔸) (.unit :: ctx) (.arr .unit) .reg).den (γ, a) = _
  rw [den_new, Tree.thrF_bind]
  congr 1
  funext y
  rw [den_inhale, takeBack, Tree.thrF_bind]
  have hq : ((((cell 𝔸 (some n)).wk (A := .unit)).wk (A := .base SBase.loc)).wk
      (A := .unit)).fam ((γ, a), (model 𝔸).ofName y) = family γ.2 (some n) :=
    family_eq γ (some n)
  rw [hq]
  congr 1
  funext b
  rw [Tree.thrF_ret]
  simp only [CTm.den, Model.val, Model.var]

theorem replace (m n : ℕ) :
    Counterexample (some m) n (write 𝔸 n) (specification 𝔸 m n) := by
  let l : 𝔸 := Classical.choice (inferInstance : Nonempty 𝔸)
  apply Counterexample.symm
  refine ⟨⟨_, specification_typed m n⟩, ⟨_, write_exact .part m n⟩, ?_⟩
  exact release_not_poolEq l (some m) (den_specification _ m n) (den_write _ n)
    (supports_bind' (supports_new _) (fun π hπ _ => takeBack_support l (some n) (done_support l) π hπ))
    (store_support l n) (store_excludes l n _ (mem_dom_single _ _) _)

end SSA.HeapInterference.Proofs
