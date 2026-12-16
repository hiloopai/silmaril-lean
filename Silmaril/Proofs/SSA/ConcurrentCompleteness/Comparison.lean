module

public import Silmaril.SSA.ConcurrentCompleteness.Defs
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Regions
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Ends

/-! Adequacy and its strictness for Krishnaswami's recursive tree contexts. -/

public section

namespace SSA.ConcurrentCompleteness.Proofs

open Nom SepAlg Ref Pool
open scoped ProdAlg

universe u

section

variable {𝔸 Fml W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {ty : HoleTy 𝔸 W Fml H}
  {s : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}

theorem treeCtxEq_of_equiv [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.Has M sem ty s r) (hr' : Fill.Has M sem ty s r')
    (he : Fill.Equiv M sem ty s r r') : TreeCtxEq M sem ty s r r' := by
  refine ⟨hr, hr', ?_⟩
  intro X A _ _ Φ J Q G D a h g w hG ht hj hh hg hw
  have lift : ∀ f, Fill.Has M sem ty s f → Fill.Has M sem ty G f := fun f hf =>
    ⟨fun k π hπ => hf.1 k π (fun a ha => hπ a (hG ha)),
      fun k γ B p hs => hf.2 k γ B p (hG.trans hs)⟩
  have ge : Fill.Equiv M sem ty G r r' := fun k γ B p hs => he k γ B p (hG.trans hs)
  exact (Pool.Equiv.out_closed hE hI hW
    (PoolTraces.plug_equiv hW hM hE hI hsem ht (lift _ hr) (lift _ hr') ge hj) hh hg hw).1

end

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

theorem poolEqAt_iff (n m : ℕ) :
    PoolEqAt (region 𝔸 n) (region 𝔸 m) (pre 𝔸) ↔ n = m := by
  constructor
  · intro he
    let γ : (Std.model 𝔸).env [] := PUnit.unit
    let q : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸) := (emp, .obs ⊤ ∅)
    have h := (he γ q ⟨rfl, rfl⟩ (supp γ ∪ supp q.1)
      Finset.subset_union_left Finset.subset_union_right).1
    rw [den_region, den_region] at h
    exact congrArg Std.Fml.lv (formula_of_showsLe (Std.precise (⟨.emp, n⟩ : Std.Fml 𝔸)) rfl h)
  · rintro rfl γ q hq D hγ hp
    exact ⟨ShowsLeS.refl .., ShowsLeS.refl ..⟩

end SSA.ConcurrentCompleteness.Proofs
