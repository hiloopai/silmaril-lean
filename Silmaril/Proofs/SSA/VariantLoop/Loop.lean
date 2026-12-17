module

public import Silmaril.Proofs.SSA.VariantLoop.Bind
public import Silmaril.Proofs.SSA.VariantLoop.Trees

/-! # Uniform loop witnesses from decreasing ghost variants

Independent results for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` (O1) at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.Pool.VariantLoop.Proofs
open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {l k : S.LTy} {ι : Type}

variable (hW : NomSepAlg.W1 A W) (hE : I.mach.Equivariant)
  (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
  {s : Finset A} {K : PostL T l} {J : ι → PostL T k}
  {c : I.lab k → T.Tr (I.lab (.prod l k))} {p : Plan T l k ι}

include hW hE hI hL in
theorem bound (hs : p.Supported s) (hc : FunSupports (↑s : Set A) c)
    (hm : ∀ n, PostSupp s (post p.less K J n)) (cov : p.Covers J) (rd : p.Rounds s c K J) (n : ι)
    (x : I.lab k) (q : LPart A W T.Fml) (h : q ∈ J n x) (D : Finset A)
    (hd : s ⊆ D) (hx : supp x ⊆ D) (hq : supp q.1 ⊆ D) :
    LeRet I.Mt T.sem D (Tree.dagger c x) (p.tree n x) q.1 ∧ (scTot T).safe K D (p.tree n x) q := by
  induction n using p.wf.induction generalizing x q D with
  | h n rec =>
    obtain ⟨E, v, t⟩ := rd n x q h D hd hx hq
    have hdx : (↑(s ∪ supp x) : Set A) ⊆ D := Finset.coe_subset.mpr (Finset.union_subset hd hx)
    obtain ⟨le, tot⟩ := forget hW hE ((hm n).mono hd) hq
      ((hc.apply x).mono hdx) (((hs.body n).apply x).mono hdx) v t
    rw [Tree.dagger_fix, unfold_tree]
    refine bind hW hE hI hL (funSupports_elim_ret hc.dagger)
      (funSupports_elim_ret (supports_follow hs n)) (hm n) hd hq le tot ?_
    rintro (y | y) u B hDB hy hu out
    · have he : supp y ⊆ B := by rwa [supp_inl] at hy
      exact ⟨LeR.refl (ValidRuns.ret (Machine.supports_ret_of_supp he) (fun _ _ => trivial)), scTot_ret he hu out⟩
    · have he : supp y ⊆ B := by rwa [supp_inr] at hy
      obtain ⟨m, lower, hv⟩ := out
      obtain ⟨lt, hv⟩ := cov n m lower y u hv
      simp only [Sum.elim_inr, Plan.follow, ite_eq_left lt]
      exact rec _ lt y u hv B (hd.trans hDB) he hu

end SSA.Pool.VariantLoop.Proofs
