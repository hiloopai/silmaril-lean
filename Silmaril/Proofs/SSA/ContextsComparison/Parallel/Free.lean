module

public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Parallel.Safety

/-! # Havoc and free for Neel Krishnaswami’s parallel §6.1 -/

public section

namespace SSA.ContextsComparison.Parallel.Proofs

open Nom Heap GhostHeap InhalePar SepAlg Machine
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {l m : 𝔸} {D : Finset 𝔸}
variable {F : Type} [Nominal 𝔸 F] {sem : F → Set (Part 𝔸 (Heap 𝔸) F)} {k : 𝔸}

omit [Infinite 𝔸] in
private theorem shape (hne : k ≠ l) : (hStart k l).erase l = single k (.num 0) :=
  erase_set (by simpa using hne.symm) _

private theorem known (hk : k ∈ D) (hl : l ∈ D) : Supports (↑D : Set 𝔸) (havocFam k l) := by
  intro π h
  apply Fam.ext
  funext x
  change π • ({single k (.num 0), hTwo k l} : Set (Heap 𝔸)) = _
  rw [Set.smul_set_insert, Set.smul_set_singleton, hTwo, Heap.smul_set, smul_single,
    smul_single, h k hk, h l hl]
  rfl

/-- Both orders are safe. The expectation that the free leaves room for
only one of the alternatives is unnecessary for safety. -/
theorem orders_safe (hk : k ∈ D) (hl : l ∈ D) (hne : k ≠ l) :
    Pool.SafeRet (HM 𝔸) sem D ((freeT l).bind fun _ => havocT k l).thrF (hStart k l, emp) ∧
    Pool.SafeRet (HM 𝔸) sem D ((havocT k l).bind fun _ => freeT l).thrF (hStart k l, emp) := by
  have hr : Supports (↑D : Set 𝔸) (Tree.ret () : Tree (GS 𝔸).R Unit) := fun π _ => Tree.smul_ret π ()
  have hs := known hk hl
  have hfree := Tree.supports_node_const (supports_freeA hl) hr
  have hi := Tree.supports_node_const (supports_inhA hs) hr
  have mem : single k (.num 0) ∈ (havocFam k l).sat () := Or.inl rfl
  have here : l ∈ (hStart k l).dom := by simp [hStart]
  simp only [freeT, havocT, Tree.bind_node, Tree.ret_bind]
  constructor
  · apply safe_free hl here (Tree.supports_node_const (supports_exhA hs) hi)
    rw [shape hne]
    exact safe_exhale hs hi (havocFam_determinate hne) mem (join_comm (join_emp _))
      (safe_inhale hs hr (fun _ _ _ _ => safe_ret))
  · refine safe_exhale hs (Tree.supports_node_const (supports_inhA hs) hfree)
      (havocFam_determinate hne) mem (join_start hne) (safe_inhale hs hfree fun _ hp _ hj => ?_)
    rw [inhale_start hne hp hj]
    exact safe_free hl here hr safe_ret

private theorem first (hne : k ≠ l) {B : Finset 𝔸} {x : Unit} {w : Heap 𝔸}
    (e : (HM 𝔸).Exits ((havocT k l).bind fun _ => freeT l) (hStart k l) B x w) :
    w = single k (.num 0) := by
  simp only [havocT, Tree.bind_node, Tree.ret_bind] at e
  obtain ⟨_, _, _, _, s, e', _⟩ := exits_node e
  obtain ⟨rfl, rfl, _⟩ := step_exhA_det (havocFam_determinate hne) (Or.inl rfl) (join_start hne) s
  obtain ⟨_, _, _, _, s', e'', _⟩ := exits_node e'
  obtain ⟨_, hp, hj, rfl, _⟩ := step_inhA_inv s'
  rw [inhale_start hne hp hj] at e''
  exact (exits_freeT (by simp [hStart]) e'').trans (shape hne)

private theorem prepend {c c' : Tree (GS 𝔸).R Unit} {u v w : Heap 𝔸}
    (s : (HM 𝔸).Step c u ∅ c' v)
    (e : (HM 𝔸).AExits (Env.triv 𝔸 _) D c' v .unit ∅ ∅ () w .unit) :
    (HM 𝔸).AExits (Env.triv 𝔸 _) D c u .unit ∅ ∅ () w .unit := by
  simpa using AExits.step (E := Env.triv 𝔸 _) (D := D) (q := .unit) (join_emp u) s (join_emp v)
    (Finset.disjoint_empty_left _) (by simpa using e)

private theorem second (hne : k ≠ l) :
    (HM 𝔸).AExits (Env.triv 𝔸 _) D ((freeT l).bind fun _ => havocT k l)
      (hStart k l) .unit ∅ ∅ () (hTwo k l) .unit := by
  have hp : single k (.num 0) ∈ (havocFam k l).sat () := Or.inl rfl
  have hq : hTwo k l ∈ (havocFam k l).sat () := Or.inr rfl
  simp only [freeT, havocT, Tree.bind_node, Tree.ret_bind]
  refine prepend (step_freeA_fix (by simp [hStart]) (by fin_supp)) ?_
  rw [shape hne]
  refine prepend (step_exhA_fix (havocFam_determinate hne) hp (join_comm (join_emp _)) (by fin_supp)) ?_
  exact prepend (step_inhA_fix (havocFam_sub k l) hq (join_comm (join_emp _))) (.ret _ _ _ _)

/-- An independent free can enable a second alternative of a determinate
havoc. Open refinement from free-first to havoc-first fails on safe inputs. -/
theorem free_havoc (hk : k ∈ D) (hl : l ∈ D) (hne : k ≠ l)
    (eqv : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)) :
    ¬ Pool.Le (HM 𝔸) sem D ((freeT l).bind fun _ => havocT k l).thrF
      ((havocT k l).bind fun _ => freeT l).thrF (hStart k l, emp) := by
  intro h
  have hr : Supports (↑D : Set 𝔸) (Tree.ret () : Tree (GS 𝔸).R Unit) := fun π _ => Tree.smul_ret π ()
  have hs := known hk hl
  have ha := supports_exhA hs
  have hb := supports_inhA hs
  have hf : Supports (↑D : Set 𝔸) (freeA l) := supports_freeA hl
  have ref := Pool.Le.refNom Heap.w1 (withGhost_equivariant heap_equivariant)
    (withGhost_noInvent heap_noInvent Heap.w1) eqv (by
      simp only [freeT, havocT, Tree.bind_node, Tree.ret_bind]
      exact Tree.supports_node_const hf (Tree.supports_node_const ha (Tree.supports_node_const hb hr))) (by
      simp only [freeT, havocT, Tree.bind_node, Tree.ret_bind]
      exact Tree.supports_node_const ha (Tree.supports_node_const hb (Tree.supports_node_const hf hr))) (by
      rw [Heap.w1 _ _ _ (join_start hne)]
      simp [supp_single, Val.supp_num, Finset.insert_subset_iff, hk, hl]) h
  obtain ⟨_, _, _, ex, eq⟩ := ref.exits (Env.triv 𝔸 (Heap 𝔸)) D .unit (by rfl) (Env.triv_named D)
    (Env.triv_supports _ _) (Env.triv_fits _ _) ∅ .unit (Res.mk ∅ ((), hTwo k l))
    ⟨∅, (), hTwo k l, second hne, rfl⟩
  exact hTwo_ne hne ((congrArg Prod.snd (Res.mk_empty_eq eq)).symm.trans (first hne ex.exits_triv.1))

end SSA.ContextsComparison.Parallel.Proofs
