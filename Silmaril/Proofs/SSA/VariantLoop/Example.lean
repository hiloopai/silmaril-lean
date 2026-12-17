module

public import Silmaril.SSA.VariantLoop.Example.Defs
public import Silmaril.SSA.VariantLoop.Rule.Thms
public import Silmaril.SSA.UniformTotal.Example.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

/-! Two ghost bounds and two obligation tokens on one physical lock. -/

public section
noncomputable section
namespace SSA.Pool.VariantLoop.Example.Proofs
open Designated Designated.Ref Designated.SC Designated.SC.Std Nom
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open TotalBounds.Example (T K R holding before after smul_holding)
open scoped Pointwise ProdAlg

variable (ℓ : ℕ)

theorem overlap :
    holding ℓ higher ∈ slice ℓ 1 beginPhase ∧ holding ℓ higher ∈ slice ℓ 2 beginPhase ∧
      holding ℓ before ∉ slice ℓ 1 beginPhase ∧ holding ℓ before ∈ slice ℓ 2 beginPhase ∧
      upper ℓ 1 beginPhase ≠ upper ℓ 2 beginPhase := by
  refine ⟨.inl ⟨by decide, rfl⟩, .inl ⟨by decide, rfl⟩, ?_, .inr ⟨by decide, rfl⟩, ?_⟩
  · rintro (⟨_, e⟩ | ⟨bad, _⟩)
    · have h : before = higher := congrArg Prod.snd e
      simp [before, higher] at h
    · omega
  · exact Tree.ret_ne_node _ _ _

theorem covered : (plan ℓ).Covers (slice ℓ) := by
  apply countdown_covers
  rintro i j h (_ | _) q mem
  · exact mem.imp (fun u => ⟨u.1.trans h, u.2⟩) (fun u => ⟨u.1.trans h, u.2⟩)
  · exact mem

theorem all_entries (x : (model ℕ).lab Phase) :
    {q | ∃ n, q ∈ slice ℓ n x} ⊆ slice ℓ 2 x := by
  rintro q ⟨n, h⟩
  cases x with
  | inl => exact h.imp (fun u => ⟨by decide, u.2⟩) (fun u => ⟨by decide, u.2⟩)
  | inr => exact h

theorem step_support : FunSupports (↑({ℓ} : Finset ℕ) : Set ℕ) step := by
  rintro π _ (_ | _) <;> change π • Tree.ret _ = Tree.ret _ <;> rw [Tree.smul_ret] <;> rfl

theorem supported : (plan ℓ).Supported {ℓ} := by
  refine ⟨?_, fun _ _ _ _ => rfl⟩
  rintro n π hp (_ | _)
  · have su : Supports (↑({ℓ} : Finset ℕ) : Set ℕ) (step beginPhase) := fun μ hμ => step_support ℓ μ hμ _
    have here : ℓ ∈ (↑({ℓ} : Finset ℕ) : Set ℕ) := Finset.mem_singleton_self _
    change π • upper ℓ n beginPhase = upper ℓ n beginPhase
    simp only [upper, beginPhase, Sum.elim_inl]
    split
    · exact supports_releaseN here (supports_acquireN here su) π hp
    · exact su π hp
  · exact step_support ℓ π hp endPhase

theorem supported_post (n : ℕ) : PostSupp {ℓ} (post (plan ℓ).less (goal ℓ) (slice ℓ) n) := by
  have hg : PostSupp {ℓ} (goal ℓ) := by
    rintro π hp _ q (rfl | rfl) <;> rw [smul_holding, hp ℓ (Finset.mem_singleton_self _)]
    · exact .inl rfl
    · exact .inr rfl
  apply post_supported _ hg _ n
  rintro m π hp (_ | _) q h
  · rcases h with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ <;> rw [smul_holding, hp ℓ (Finset.mem_singleton_self _)]
    · exact .inl ⟨hn, rfl⟩
    · exact .inr ⟨hn, rfl⟩
  · exact hg π hp () q h

open TotalBounds

/-- The same lock protocol that inserts level zero at ceiling one can
also preserve it at ceiling two. -/
private theorem higher_bound {D : Finset ℕ} {Post : PostL T (.prod K Phase)} (hℓ : ℓ ∈ D)
    (out : holding ℓ higher ∈ Post (.inr endPhase)) :
    Bounds Post D (step beginPhase) (releaseN ℓ (acquireN ℓ (step beginPhase))) (holding ℓ higher) := by
  have hs : Supports (↑D : Set ℕ) (step beginPhase) := by
    intro π _
    change π • Tree.ret _ = Tree.ret _
    rw [Tree.smul_ret]
    rfl
  have low : Below (T.lvl R) 2 (({0} : Finset ℕ).erase (T.lvl R)) := by
    change Below 0 2 (({0} : Finset ℕ).erase 0)
    simp [Below]
  have tot : SafePT Post D (releaseN ℓ (acquireN ℓ (step beginPhase))) (holding ℓ higher) 2 {0} := by
    refine restore_total (R := R) rfl rfl hℓ hs low ?_
    change holding ℓ (.obs 2 (insert 0 {0})) ∈ Post (.inr endPhase) ∧ _
    exact ⟨by simpa only [Finset.insert_eq_self.mpr (Finset.mem_singleton_self 0)] using out, fun e => nomatch e⟩
  have vr := (project tot).conseq (fun _ => Set.subset_univ _) (fun _ => Set.Subset.rfl)
  refine ⟨restore_le Heap.w1 mt_equivariant T.sem_smul (R := R) rfl rfl
    (ValidRuns.ret hs (fun _ _ => trivial)) vr, fun m O hx => ?_⟩
  obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp hx
  exact tot

theorem round {n : ℕ} {x : (model ℕ).lab Phase} {q : LPart ℕ (Heap ℕ) T.Fml} (h : q ∈ slice ℓ n x)
    {D : Finset ℕ} (hs : ℓ ∈ D) (hp : supp q.1 ⊆ D) :
    Bounds (post (plan ℓ).less (goal ℓ) (slice ℓ) n) D (step x) (upper ℓ n x) q := by
  have hx : Supports (↑D : Set ℕ) (step x) := by
    intro π _
    cases x <;> change π • Tree.ret _ = Tree.ret _ <;> rw [Tree.smul_ret] <;> rfl
  cases x with
  | inr y =>
    cases y
    exact bound_return (LeR.refl (ValidRuns.ret hx (fun _ _ => trivial))) h
  | inl y =>
    cases y
    simp only [upper, Sum.elim_inl]
    split
    · next htwo =>
      have hz : (plan ℓ).less 0 n := show 0 < n by omega
      rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact higher_bound ℓ hs ⟨0, hz, .inr rfl⟩
      · exact TotalBounds.Example.relock hx hp ⟨0, hz, .inl rfl⟩
    · next small =>
      rcases h with ⟨pos, rfl⟩ | ⟨bad, _⟩
      · exact bound_return (LeR.refl (ValidRuns.ret hx (fun _ _ => trivial))) ⟨0, pos, .inr rfl⟩
      · exact (small bad).elim

theorem rounds : (plan ℓ).Rounds {ℓ} step (goal ℓ) (slice ℓ) := by
  intro n x q h D hs _ hp
  refine ⟨∅, ?_⟩
  rw [Finset.union_empty]
  exact round ℓ h (hs (Finset.mem_singleton_self ℓ)) hp

theorem uniform (x : (model ℕ).lab Phase) :
    Uniform (goal ℓ) ({ℓ} ∪ supp x) (Tree.dagger step x) {q | ∃ n, q ∈ slice ℓ n x} :=
  Plan.uniform Heap.w1 equivariantD16 noInventD16 localActD16 (supported ℓ) (step_support ℓ)
    (supported_post ℓ) (covered ℓ) (rounds ℓ) x _ (fun _ => ⟨2, all_entries ℓ x⟩)

theorem lower : Tree.dagger step beginPhase = Tree.ret () := by
  rw [Tree.dagger_fix, show step beginPhase = Tree.ret (.inr endPhase) from rfl, Tree.ret_bind,
    Sum.elim_inr, Tree.dagger_fix, show step endPhase = Tree.ret (.inl ()) from rfl, Tree.ret_bind]
  rfl

theorem not_self (D : Finset ℕ) :
    ¬ Bounds (goal ℓ) D (Tree.dagger step beginPhase) (Tree.dagger step beginPhase) (holding ℓ before) := by
  rw [lower]
  intro b
  have v := (b.2 1 ∅ (Obs.allows_self _ _)).unfold.ret () rfl
  rcases v.1 with a | a <;> have eq := congrArg Prod.snd a <;> simp [before, after, higher, holding, Obs.set] at eq

end SSA.Pool.VariantLoop.Example.Proofs
