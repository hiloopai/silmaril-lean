module

public import Silmaril.SSA.ParallelAudit.Witness.Defs
import Silmaril.SSA.ContextsComparison.Reindex.Thms

/-! New proof of the observable existential case of
**Neel Krishnaswami**'s `lab-assertions-threads.md` §10.5. -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W Fml A : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] [Nominal 𝔸 A]
  {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {ty : HoleTy 𝔸 W Fml H} {s : Finset 𝔸} {r t : Fill 𝔸 S Fml H}
  (P : A → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml))
  (test : (k : H.Kind) → H.Arg k → Tree (thrSigF 𝔸 Fml S).R A)

namespace ParallelProofs

private def consult (r : Fill 𝔸 S Fml (witnessHoles H A)) : Fill 𝔸 S Fml H :=
  fun k z => (test k z).bind fun a => r k (z, a)

variable (hs : ∀ k, FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (test k))
  (ready : ∀ k z D p, supp z ⊆ D → supp p ⊆ D → p ∈ (ty.unionPre P).pre k z →
    ∃ a, supp a ⊆ D ∧ p ∈ P a k z ∧ M.SafeD sem (fun _ => {(a, p)}) (fun _ => ∅) D (test k z) p ∧
      Equiv M sem D (test k z) (Tree.ret a) p)

omit [Infinite 𝔸] in
include hs in
private theorem supported (s : Finset 𝔸) (r : Fill 𝔸 S Fml (witnessHoles H A)) (hr : Fill.Supports s r) :
    Fill.Supports s (consult test r) := by
  intro k π hπ z
  unfold consult
  rw [Tree.smul_bind, hs k π (by simp)]
  congr 1
  funext a
  rw [hr k π hπ]
  change r k (π • z, π • π⁻¹ • a) = _
  rw [smul_inv_smul]

include ready in
private theorem call (k : H.Kind) (z : H.Arg k) (E : Finset 𝔸) (p : Part 𝔸 W Fml)
    (hz : supp z ⊆ E) (hp : supp p ⊆ E) (hm : p ∈ (ty.unionPre P).pre k z) :
    Holed M sem (ty.withWitness P) (fun r => consult test r k z)
      (ty.post k z) (fun _ => ∅) E p := by
  obtain ⟨a, ha, hb, safe, _⟩ := ready k z E p hz hp hm
  refine Holed.bind (H := witnessHoles H A) (Φ := fun _ => test k z) (Ψ := fun b r => r k (z, b))
    (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) (Finset.Subset.refl _) ?_ (.tree safe) ?_
  · intro s r hr π fix b
    have e : π • z = z := smul_eq_of_fixes_supp fun x hx => fix x (Finset.mem_union_left _ (hz hx))
    rw [hr k π (fun x hx => fix x (Finset.mem_union_right _ hx))]
    change r k (π • z, π • b) = _
    rw [e]
  · intro D b p' hD _ he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hab : supp (𝔸 := 𝔸) (z, b) ⊆ D := by
      rw [supp_prod]; exact (Finset.union_subset hz ha).trans hD
    refine .hole (join_emp _) hb hab (hp.trans hD) ?_
    rintro _ ⟨x, y⟩ ⟨u, hj, hu⟩
    have e : y = u := join_func hj (join_emp u)
    subst y
    exact hu

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
include hs ready hW hM hE hI hsem

private theorem diagonal [Nonempty Fml] [Nonempty A] (ht : Fill.Has M sem (ty.withWitness P) s t.ignoreWitness) :
    Fill.CtxEq M sem (ty.unionPre P) s (consult test t.ignoreWitness) t := by
  have h0 : Fill.Supports s t := by
    intro k π fix z
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ht.1 k π fix (z, a)
  have ht' : Fill.Has M sem (ty.unionPre P) s t := by
    refine ⟨h0, fun k z D p h hz hp hm => ?_⟩
    obtain ⟨a, ha, hpre, _⟩ := ready k z D p hz hp hm
    have e : supp (𝔸 := 𝔸) (z, a) ⊆ D := by rw [supp_prod]; exact Finset.union_subset hz ha
    exact ht.2 k (z, a) D p h e hp hpre
  have hd : Fill.Has M sem (ty.unionPre P) s (consult test t.ignoreWitness) :=
    ⟨supported test hs _ _ ht.1, fun k z D p h hz hp hm => (call P test ready k z D p hz hp hm).safe ht h⟩
  refine Fill.ctxEq hW hM hE hI hsem hd ht' ?_
  intro k z D p h hz hp hm
  obtain ⟨a, _, _, _, eq⟩ := ready k z D p hz hp hm
  let f := fun _ : A => t k z
  have hf : FunSupports (↑D : Set 𝔸) f := by
    intro π fix _
    unfold f
    rw [h0 k π (fun x hx => fix x (h hx)), smul_eq_of_fixes_supp (fun x hx => fix x (hz hx))]
  have safe := hd.2 k z D p h hz hp hm
  have safe' := ht'.2 k z D p h hz hp hm
  have hf' : M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D ((Tree.ret a).bind f) p := by
    rw [Tree.ret_bind]
    exact safe'.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
  have he := Equiv.bind_left hW hM hE hI hsem hf (Finset.Subset.refl D) eq
    (safe.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)) hf'
  rw [Tree.ret_bind] at he
  exact he

theorem ctxEq_observed_exists [Nonempty Fml] [Nonempty A]
    (he : Fill.CtxEq M sem (ty.withWitness P) s r.ignoreWitness t.ignoreWitness) :
    Fill.CtxEq M sem (ty.unionPre P) s r t := by
  have hr := diagonal P test hs ready hW hM hE hI hsem he.1
  have ht := diagonal P test hs ready hW hM hE hI hsem he.2.1
  refine ⟨hr.2.1, ht.2.1, ?_⟩
  intro X _ Φ Q D h g w hΦ h0 hh hg hj
  have hh' := ContextsComparison.Reindex.inline (ρ := consult test)
    (supported test hs) (call P test ready) hΦ
  have same := he.2.2 X _ Q D h g w hh' h0 hh hg hj
  exact (hr.2.2 X Φ Q D h g w hΦ h0 hh hg hj).symm.trans
    (same.trans (ht.2.2 X Φ Q D h g w hΦ h0 hh hg hj))

end ParallelProofs
end SSA.Pool
