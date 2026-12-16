module

public import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ValidNotSafe.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_supports_readRet {s : Set 𝔸} {l : 𝔸} (hl : l ∈ s) : Supports s (readRet l) := by
  intro π hπ
  refine (Tree.smul_node_mk (S := thrSigF 𝔸 (Fml 𝔸) (modelD16 𝔸).sig) π (.inl (.inl SEOpD16.read)) l
    _).trans ?_
  exact Pool.node_congr (hπ l hl) fun _ => Tree.smul_ret π _

theorem proof_supports_n5 {s : Set 𝔸} {l : 𝔸} (hl : l ∈ s) : Supports s (n5 l) :=
  Pool.supports_fjThen (supports_ptAnyF hl) (proof_supports_readRet hl)

theorem proof_mt_read_iff {l : 𝔸} {v b : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} (e : w.val l = some v) :
    (modelD16 𝔸).Mt.ActStep ⟨.inl SEOpD16.read, l⟩ w B b w' ↔ B = ∅ ∧ b = v ∧ w' = w := by
  rw [show (modelD16 𝔸).Mt.ActStep ⟨.inl SEOpD16.read, l⟩ w B b w' ↔
      (machD16 𝔸).ActStep ⟨SEOpD16.read, l⟩ w B b w' from Machine.withGhostT_actStep_inl]
  constructor
  · rintro ⟨O, hstep, hmem, hsub, -⟩
    exact read_memD16 e hstep hmem hsub
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨_, (step_readD16 l w').trans (by rw [e]; rfl), Set.mem_singleton _,
      Finset.empty_subset _, Finset.disjoint_empty_left _⟩

theorem proof_readRet_safeD {l : 𝔸} {v : Val 𝔸} {D : Finset 𝔸} (hl : l ∈ D)
    {Q : Finset 𝔸 → Set (PUnit.{1} × Part 𝔸 (Heap 𝔸) (Fml 𝔸))}
    {Sp : Finset 𝔸 → Set (Part 𝔸 (Heap 𝔸) (Fml 𝔸))}
    (hQ : ∀ D', (PUnit.unit, statePart (Heap.single l v)) ∈ Q D') :
    (modelD16 𝔸).Mt.SafeDRev (thrD16 𝔸).sem Q Sp D (readRet l) (statePart (Heap.single l v)) := by
  refine Machine.safeD_baseRev (proof_supports_readRet (Finset.mem_coe.2 hl)) fun g w hj => ?_
  have e : w.val l = some v :=
    Heap.join_val (h := Heap.single l v) hj (single_val_self l v)
  refine ⟨fun h0 => ?_, fun B b w' hstep _ => ?_⟩
  · rw [show (modelD16 𝔸).Mt.step ⟨.inl SEOpD16.read, l⟩ w = (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w from
      Machine.withGhostT_step_inl _ _ _, step_readD16, e] at h0
    exact Option.some_ne_none _ h0
  · obtain ⟨rfl, rfl, rfl⟩ := (proof_mt_read_iff e).1 hstep
    exact ⟨Heap.single l b, hj, Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) (hQ _)⟩

theorem proof_readRet_not_safeD {l : 𝔸} {v : Val 𝔸} (hv : v ≠ Val.num 0) (D : Finset 𝔸)
    {Sp : Finset 𝔸 → Set (Part 𝔸 (Heap 𝔸) (Fml 𝔸))} :
    ¬ (modelD16 𝔸).Mt.SafeDRev (thrD16 𝔸).sem (n5Post l) Sp D (readRet l)
      (statePart (Heap.single l v)) := by
  intro hs
  have e := single_val_self l v
  obtain ⟨-, hst⟩ := hs.unfold.base (.inl SEOpD16.read) l _ rfl emp (Heap.single l v) (join_emp _)
  obtain ⟨h', hj, hr⟩ := hst ∅ v _ ((proof_mt_read_iff e).2 ⟨rfl, rfl, rfl⟩)
    (Finset.disjoint_empty_left _)
  obtain rfl : h' = Heap.single l v := join_func (join_emp h') hj
  have h2 : statePart (Heap.single l v) = statePart (Heap.single l (Val.num 0)) :=
    hr.unfold.ret PUnit.unit rfl
  have h3 : (Heap.single l v).val l = (Heap.single l (Val.num 0)).val l :=
    congrArg (fun p : Part 𝔸 (Heap 𝔸) (Fml 𝔸) => p.1.val l) h2
  rw [e, single_val_self] at h3
  exact hv (Option.some.inj h3)

theorem proof_n5_validRuns {l : 𝔸} {D : Finset 𝔸} (hl : l ∈ D) :
    Pool.ValidRuns (modelD16 𝔸).Mt (thrD16 𝔸).sem (n5Post l) (fun _ => ∅) D (n5 l)
      (statePart (Heap.single l (Val.num 0))) :=
  Pool.fjThen_validRuns Heap.w1 (ModelD16.mt_equivariant equivariantD16) (thrD16 𝔸).sem_smul
    (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ _ _ _ h => h) (thr_preciseD16 _)
    (Body.mem_sem_ptAny.2 ⟨_, rfl⟩) (proof_supports_n5 (Finset.mem_coe.2 hl))
    (fun D' hD p' hp' => by
      obtain ⟨v, rfl⟩ := Body.mem_sem_ptAny.1 hp'
      exact proof_readRet_safeD (hD hl) fun _ => trivial)
    (proof_readRet_safeD hl fun _ => rfl)

end

end Std

end SSA
