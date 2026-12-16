module

public import Silmaril.SSA.ParallelAudit.Tests.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
import Silmaril.SSA.ContextsComparison.Reindex.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `lab-assertions-threads.md` §10.5.
Dispatch a mixed call on an invisible test, then change the two
branches separately, retaining the full pinned grammar. -/

public section

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W Fml : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {S H : ActSig} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {ty : HoleTy 𝔸 W Fml H} {r t : Fill 𝔸 S Fml H}
  (P : Bool → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml))
  (test : (k : H.Kind) → H.Arg k → Tree (thrSigF 𝔸 Fml S).R Bool)

namespace ParallelProofs

private noncomputable def dispatch (i : Bool) (r t : Fill 𝔸 S Fml H) : Fill 𝔸 S Fml H :=
  fun k z => (test k z).bind (fun b => if b = i then r k z else t k z)

variable (hs : ∀ k, FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (test k))
  (ready : ∀ k z D p, supp z ⊆ D → supp p ⊆ D → p ∈ (ty.unionPre P).pre k z →
    ∃ b, p ∈ P b k z ∧ M.SafeD sem (fun _ => {(b, p)}) (fun _ => ∅) D (test k z) p ∧
      Equiv M sem D (test k z) (Tree.ret b) p)

omit [Infinite 𝔸] in
include hs in
private theorem supported (i : Bool) (ht : Fill.Supports ∅ t)
    (s : Finset 𝔸) (r : Fill 𝔸 S Fml H) (hr : Fill.Supports s r) :
    Fill.Supports s (dispatch test i r t) := by
  intro k π hπ z
  unfold dispatch
  rw [Tree.smul_bind, hs k π (by simp)]
  congr 1
  funext b
  change π • (if b = i then r k z else t k z) = _
  split <;> first | exact hr k π hπ z | exact ht k π (by simp) z

include ready in
private theorem call (i : Bool) (ht : Fill.Has M sem (ty.unionPre P) ∅ t)
    (k : H.Kind) (z : H.Arg k) (E : Finset 𝔸) (p : Part 𝔸 W Fml)
    (hz : supp z ⊆ E) (hp : supp p ⊆ E) (hm : p ∈ (ty.unionPre P).pre k z) :
    Holed M sem {ty with pre := P i} (fun r => dispatch test i r t k z)
      (ty.post k z) (fun _ => ∅) E p := by
  obtain ⟨b, hb, safe, _⟩ := ready k z E p hz hp hm
  refine Holed.bind (Φ := fun _ => test k z) (Ψ := fun b r => if b = i then r k z else t k z)
    (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) (Finset.Subset.refl _) ?_ (.tree safe) ?_
  · intro s r hr π fix a
    have e : π • z = z := smul_eq_of_fixes_supp fun x hx => fix x (Finset.mem_union_left _ (hz hx))
    change π • (if a = i then r k z else t k z) = if a = i then r k z else t k z
    split
    · rw [hr k π (fun x hx => fix x (Finset.mem_union_right _ hx)), e]
    · rw [ht.1 k π (by simp), e]
  · intro D b' p' hD _ he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    by_cases h : b' = i
    · subst i
      simp only [↓reduceIte]
      refine .hole (join_emp _) hb (hz.trans hD) (hp.trans hD) ?_
      rintro _ ⟨x, y⟩ ⟨u, hj, hu⟩
      have e : y = u := join_func hj (join_emp u)
      subst y
      exact hu
    · simp only [h, ↓reduceIte]
      exact .tree (ht.2 k z D p' (Finset.empty_subset _) (hz.trans hD) (hp.trans hD) hm)

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
include hs ready hW hM hE hI hsem

private theorem diagonal [Nonempty Fml] (i : Bool) (ht : Fill.Has M sem (ty.unionPre P) ∅ t) :
    Fill.CtxEq M sem (ty.unionPre P) ∅ (dispatch test i t t) t := by
  have ht' := (Fill.has_unionPre P).mp ht i
  have hd : Fill.Has M sem (ty.unionPre P) ∅ (dispatch test i t t) :=
    ⟨supported test hs i ht.1 _ _ ht.1, fun k z E p h0 hz hp hm =>
      (call P test ready i ht k z E p hz hp hm).safe ht' h0⟩
  refine Fill.ctxEq hW hM hE hI hsem hd ht ?_
  intro k z D p h0 hz hp hm
  obtain ⟨b, _, _, eq⟩ := ready k z D p hz hp hm
  have safe := hd.2 k z D p h0 hz hp hm
  let f := fun _ : Bool => t k z
  have hf : FunSupports (↑D : Set 𝔸) f := by
    intro π fix _
    unfold f
    rw [ht.1 k π (by simp), smul_eq_of_fixes_supp (fun x hx => fix x (hz hx))]
  simp only [dispatch, ite_self] at safe ⊢
  have safe' := ht.2 k z D p h0 hz hp hm
  have hf' : M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D ((Tree.ret b).bind f) p := by
    rw [Tree.ret_bind]
    exact safe'.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
  have h := Equiv.bind_left hW hM hE hI hsem hf (Finset.Subset.refl D) eq
    (safe.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)) hf'
  rw [Tree.ret_bind] at h
  exact h

theorem ctxEq_observed_union [Nonempty Fml]
    (he : ∀ i, Fill.CtxEq M sem {ty with pre := P i} ∅ r t) :
    Fill.CtxEq M sem (ty.unionPre P) ∅ r t := by
  have hr := (Fill.has_unionPre P).mpr fun i => (he i).1
  have ht := (Fill.has_unionPre P).mpr fun i => (he i).2.1
  refine ⟨hr, ht, ?_⟩
  intro X _ Φ Q D h g w hΦ h0 hh hg hj
  let out := fun v => M.withSched.out (run (St.init (Tree.forget (Φ v)))) w
  have one (i : Bool) (v : Fill 𝔸 S Fml H) (hv : Fill.Has M sem (ty.unionPre P) ∅ v) :
      out (dispatch test i r v) = out (dispatch test i t v) := by
    have hh' := ContextsComparison.Reindex.inline (ρ := fun x => dispatch test i x v)
      (supported test hs i hv.1) (call P test ready i hv) hΦ
    exact (he i).2.2 X _ Q D h g w hh' h0 hh hg hj
  have same (i : Bool) (v : Fill 𝔸 S Fml H) (hv : Fill.Has M sem (ty.unionPre P) ∅ v) :
      out (dispatch test i v v) = out v :=
    (diagonal P test hs ready hW hM hE hI hsem i hv).2.2 X Φ Q D h g w hΦ h0 hh hg hj
  have flip : dispatch test true t r = dispatch test false r t := by
    funext k z
    unfold dispatch
    congr 1
    funext b
    cases b <;> rfl
  exact (same true r hr).symm.trans
    ((one true r hr).trans ((congrArg out flip).trans ((one false t ht).trans (same false t ht))))

end ParallelProofs
end SSA.Pool
