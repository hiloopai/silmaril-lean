module

public import Silmaril.SSA.SpawnLaws.Translation.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom SepAlg Machine
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X Fml : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

attribute [local instance] Machine.instNominalPUnit

private noncomputable def detach (a : 𝔸) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  _root_.SSA.Tree.node ⟨.inr .detach, a⟩ fun _ => r

omit [Infinite 𝔸] in
private theorem smul_detach (π : FinPerm 𝔸) (a : 𝔸) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    π • detach a r = detach (π a) (π • r) :=
  Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .detach) a (fun _ => r)

omit [Infinite 𝔸] [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem forget_detached (P Q : Fml) (c r : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree.forget (detached P Q c r) = Tree.spawn (Tree.forget c) (Tree.forget r) := by
  unfold detached Tree.spawn
  refine (Tree.forget_node (S := S) (Fml := Fml) (.inr .fork) (P, Q) _).trans ?_
  congr 1
  funext x
  cases x with
  | inr _ => rfl
  | inl a => exact Tree.forget_node (S := S) (.inr .detach) a (fun _ => r)

private theorem detached_sup {P Q : Fml} {c r : Tree (thrSigF 𝔸 Fml S).R X} {D : Finset 𝔸}
    (hp : supp P ⊆ D) (hq : supp Q ⊆ D)
    (hc : Supports (↑D : Set 𝔸) c) (hr : Supports (↑D : Set 𝔸) r) :
    Supports (↑D : Set 𝔸) (detached P Q c r) := by
  intro π hπ
  unfold detached
  refine (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .fork) (P, Q) _).trans ?_
  have eq : π • (P, Q) = (P, Q) :=
    Prod.ext (smul_eq_of_fixes_supp fun a ha => hπ a (hp ha))
      (smul_eq_of_fixes_supp fun a ha => hπ a (hq ha))
  erw [eq]
  congr 1
  funext x
  cases x with
  | inr _ => exact hc π hπ
  | inl a =>
    change π • detach (π⁻¹ a) r = detach a r
    rw [smul_detach, hr π hπ]
    exact congrArg (fun b => detach b r) (smul_inv_smul π a)

variable {D : Finset 𝔸} {h f w : W} {c : Tree S.R PUnit.{u+1}} {r : Tree S.R X}
  {Q : Finset 𝔸 → Set (X × W)}

theorem forkSpawn_safe (child : M.Safe {emp} D c h (thPost 𝔸 W))
    (main : M.Safe {emp} D r f Q) (mono : Monotone Q) (known : supp h ⊆ D)
    (split : Join h f w) (τ : Tok 𝔸 W) :
    M.SafeD exactPart (fun d => {p | p.2.2 = τ ∧ (p.1, p.2.1) ∈ Q d})
      (fun _ => ∅) D (forkSpawn h c r) (w, τ) := by
  let k := fun _ : PUnit.{u+1} => stopTree 𝔸 W S X
  have hk : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) k :=
    fun π hπ _ => stopTree_supports _ π hπ
  have sc := Tree.supports_bind (Tree.thrF_supports (Fml := W) child.unfold.1) hk
  rw [Finset.coe_empty, Set.union_empty] at sc
  have sr := Tree.thrF_supports (Fml := W) main.unfold.1
  have se : supp (𝔸 := 𝔸) (emp : W) ⊆ D := by rw [NomSepAlg.supp_emp]; exact Finset.empty_subset _
  refine safeD_fork (pc := (h, emp)) (pp := (f, τ)) (detached_sup known se sc sr)
    (fun _ _ _ a b _ _ => a.trans b.symm) rfl ⟨split, join_comm (join_emp τ)⟩ ?_
  intro a _
  have sub : D ⊆ insert a D := Finset.subset_insert _ _
  constructor
  · have edge := (child.mono monotone_const sub).safeD (sem := exactPart)
      (emp : Tok 𝔸 W) (fun _ => exactPart emp)
    refine SafeD.bind hk (Finset.empty_subset _) edge ?_
    rintro d _ ⟨v, t⟩ _ _ ⟨ht, hv⟩
    exact safeD_stop (stopTree_supports _) (Prod.ext hv ht)
  · intro pp' j
    have ht : Supports (↑(insert a D) : Set 𝔸) (detach a (Tree.thrF (Fml := W) r)) := by
      intro π hπ
      rw [smul_detach, hπ a (Finset.mem_insert_self ..),
        sr π (fun b hb => hπ b (sub hb))]
    exact safeD_detach ht j (fun _ hh => hh)
      ((main.mono mono sub).safeD τ (fun _ => ∅))

end Silmaril.SSA.SpawnLaws.Proofs
