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

theorem region_returns (n : ℕ) (ℓ : 𝔸) :
    ∃ O, (Std.model 𝔸).Mt.withSched.out
      (run (St.init (Tree.forget ((region 𝔸 n).den PUnit.unit)))) emp = some O ∧
      some (Res.mk {ℓ} (ℓ, (emp : Heap 𝔸))) ∈ O := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({ℓ} : Finset 𝔸)
  have hℓ : ℓ ∉ ({t} : Finset 𝔸) := by simpa only [Finset.mem_singleton, eq_comm] using ht
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : (Std.model 𝔸).env []) ⊆ {t} :=
    supp_subset (fun _ _ => rfl)
  have hp : supp (𝔸 := 𝔸) (emp : Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸)) ⊆ {t} := by
    rw [NomSepAlg.supp_emp]
    exact Finset.empty_subset _
  have hw : supp (𝔸 := 𝔸) (emp : Heap 𝔸) ⊆ {t} := by
    rw [NomSepAlg.supp_emp]
    exact Finset.empty_subset _
  have hs := safeD_univ (valid 𝔸 (n := n) (m := n) (.inl rfl) PUnit.unit
    (emp, Obs.obs ⊤ ∅) ⟨rfl, rfl⟩ {t} hγ hp)
  have hE : (Std.model 𝔸).Mt.Equivariant := Model.mt_equivariant (Std.equivariant (𝔸 := 𝔸))
  have hf := safeD_not_faults hE Heap.w1 hs hw (join_emp emp)
  refine ⟨_, out_eq_some hf, Or.inl ⟨_, ?_, rfl⟩⟩
  rw [den_region] at hs ⊢
  have he := allocation_exits hE (Model.mt_noInvent Std.noInvent Heap.w1) hs
    (Std.precise (⟨.emp, n⟩ : Std.Fml 𝔸)) rfl (Finset.mem_singleton_self t) ℓ hℓ
  have hd : ({ℓ} : Finset 𝔸) \ {t} = {ℓ} :=
    Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr hℓ)
  rwa [supp_prod, supp_name, NomSepAlg.supp_emp, Finset.union_empty, hd] at he

variable {𝔸} {S : Sig} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 S W} {T : ThrModel I}
  {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {r r' : CTm T Γ l .reg}

theorem fill_equiv_iff_poolEqAt (hr : CValidReg L r P) (hr' : CValidReg L r' P) :
    Fill.Equiv I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') ↔ PoolEqAt r r' P := by
  refine ⟨?_, PoolEqAt.equiv hr hr'⟩
  intro he γ q hq D hγ hp
  have ho : supp (𝔸 := 𝔸) q.2 ⊆ D := supp_subset (fun _ _ => rfl)
  have ha : supp (𝔸 := 𝔸) (γ, q.2) ⊆ D := by rw [supp_prod]; exact Finset.union_subset hγ ho
  have h : Pool.Equiv I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
    he PUnit.unit (γ, q.2) D q.1 (Finset.empty_subset D) ha hp hq
  exact ⟨h.1.shows, h.2.shows⟩

end SSA.ConcurrentCompleteness.Proofs
