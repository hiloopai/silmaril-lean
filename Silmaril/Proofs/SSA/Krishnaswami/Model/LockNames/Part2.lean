module

public import Silmaril.SSA.Krishnaswami.Model.LockNames.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/LockNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.LockNames

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem proof_listFam_determinate (l : 𝔸) : (listFam l).Determinate := by
  intro w w₁ p₁ w₂ p₂ a₁ a₂ hj₁ hj₂ hp₁ hp₂
  obtain ⟨b₁, -, rfl⟩ := hp₁
  obtain ⟨b₂, -, rfl⟩ := hp₂
  have e₁ := join_val (join_comm hj₁) (cell2_val l b₁)
  have e₂ := join_val (join_comm hj₂) (cell2_val l b₂)
  obtain rfl : b₁ = b₂ := Val.name.inj (Option.some.inj (e₁.symm.trans e₂))
  exact ⟨rfl, join_cancel hj₁ hj₂⟩

theorem proof_step_relA_eq {l a : 𝔸} (ha : a ≠ l) {w₀ w : Heap 𝔸} (hj : Join w₀ (cell2 l a) w) :
    (HM 𝔸).step (relA l) w = some {Res.mk ∅ ((), w₀)} :=
  step_exhA_eq (proof_listFam_determinate l) ⟨a, ha, rfl⟩ hj

section Steps

variable {X : Type} [Nominal 𝔸 X] {l : 𝔸}

theorem proof_step_acq_inv {κ : (GS 𝔸).R (acqA l) → Tree (GS 𝔸).R X} {w w' : Heap 𝔸}
    {B : Finset 𝔸} {c' : Tree (GS 𝔸).R X}
    (h : (HM 𝔸).Step (Tree.node (acqA l) κ) w B c' w') :
    ∃ a, a ≠ l ∧ a ∈ B ∧ Join w (cell2 l a) w' ∧ c' = κ () ∧
      Avoids B (Tree.node (acqA l) κ) := by
  obtain ⟨p, ⟨a, ha, rfl⟩, hj, rfl, hB, hav⟩ := step_inhA_inv h
  refine ⟨a, ha, hB ?_, hj, rfl, hav⟩
  rw [Finset.mem_sdiff]
  exact ⟨mem_supp_cell2 l a, fun hin => ha (Finset.mem_singleton.1 (supp_listFam_subset l hin))⟩

theorem proof_step_rel_inv {κ : (GS 𝔸).R (relA l) → Tree (GS 𝔸).R X} {w₀ w w' : Heap 𝔸}
    {B : Finset 𝔸} {c' : Tree (GS 𝔸).R X} {a : 𝔸} (ha : a ≠ l) (hj : Join w₀ (cell2 l a) w)
    (h : (HM 𝔸).Step (Tree.node (relA l) κ) w B c' w') : c' = κ () ∧ w' = w₀ :=
  let ⟨h1, h2, _⟩ := step_exhA_det (proof_listFam_determinate l) ⟨a, ha, rfl⟩ hj h
  ⟨h1, h2⟩

end Steps

theorem proof_lockRest_step {l : 𝔸} {v : Val 𝔸} {w w₁ : Heap 𝔸} {B : Finset 𝔸}
    {c₁ : Tree (GS 𝔸).R PUnit} (h : (HM 𝔸).Step (lockRest l v) w B c₁ w₁) :
    ∃ a, a ≠ l ∧ Val.name a ≠ v ∧ Join w (cell2 l a) w₁ ∧
      c₁ = Tree.node (readA l) fun x' => Tree.node (relA l) fun _ =>
        Machine.twiceEnd faultA v x' := by
  obtain ⟨a, ha, haB, hj, rfl, s, hs, hds⟩ := proof_step_acq_inv h
  refine ⟨a, ha, ?_, hj, rfl⟩
  rintro rfl
  have has : a ∉ s := fun hin => Finset.disjoint_left.1 hds haB hin
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert a (insert l s))
  simp only [Finset.mem_insert, not_or] at hz
  have hπs : ∀ b ∈ (↑s : Set 𝔸), FinPerm.swap a z b = b := fun b hb =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => has (e ▸ hb)) (fun e => hz.2.2 (e ▸ hb))
  have hπl : FinPerm.swap a z l = l :=
    FinPerm.swap_apply_of_ne_of_ne (Ne.symm ha) (fun e => hz.2.1 e.symm)
  have h1 : FinPerm.swap a z • lockRest l (Val.name a) = lockRest l (Val.name a) := hs _ hπs
  have h2 : FinPerm.swap a z • lockRest l (Val.name a) = lockRest l (Val.name z) := by
    have hl : ∀ b ∈ ({l} : Set 𝔸), FinPerm.swap a z b = b := fun b hb => by
      rw [Set.mem_singleton_iff.1 hb, hπl]
    have := Machine.smul_twiceRest (FinPerm.swap a z)
      (supports_inhA (supports_listFam l (Set.mem_singleton l)) _ hl)
      (supports_exhA (supports_listFam l (Set.mem_singleton l)) _ hl)
      (supports_readA (Set.mem_singleton l) _ hl) (supports_faultA _ _ hl) (Val.name a)
    have e : FinPerm.swap a z • (Val.name a : Val 𝔸) = Val.name z := by
      rw [Val.smul_name, FinPerm.swap_apply_left]
    rw [lockRest, this]
    exact congrArg (Machine.twiceRest (acqA l) (relA l) (readA l) faultA) e
  have h3 : Val.name z = Val.name a :=
    Machine.twiceRest_injective (acq := acqA l) (rel := relA l) (rd := readA l) (flt := faultA)
      () () (h2.symm.trans h1)
  exact hz.1 (Val.name.inj h3)

theorem proof_not_faults_lockRest (l : 𝔸) (v : Val 𝔸) (w : Heap 𝔸) :
    ¬ (HM 𝔸).Faults (lockRest l v) w := by
  intro hf
  rcases Machine.faults_node hf with h0 | ⟨B, c₁, w₁, hs, hf₁⟩
  · exact Option.some_ne_none _ h0
  obtain ⟨a, ha, hne, hj, rfl⟩ := proof_lockRest_step hs
  have e := join_val (join_comm hj) (cell2_val l a)
  rcases Machine.faults_node hf₁ with h0 | ⟨B₂, c₂, w₂, hs₂, hf₂⟩
  · rw [step_readA, e] at h0
    exact Option.some_ne_none _ h0
  obtain ⟨rfl, rfl⟩ := step_readA_inv e hs₂
  rcases Machine.faults_node hf₂ with h0 | ⟨B₃, c₃, w₃, hs₃, hf₃⟩
  · rw [proof_step_relA_eq ha hj] at h0
    exact Option.some_ne_none _ h0
  obtain ⟨rfl, rfl⟩ := proof_step_rel_inv ha hj hs₃
  rw [Machine.twiceEnd_ne faultA (Ne.symm hne)] at hf₃
  exact Machine.not_faults_ret _ hf₃

theorem proof_exits_lockRest {l : 𝔸} {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {z : PUnit}
    (hex : (HM 𝔸).Exits (lockRest l v) w B z w') : w' = w := by
  obtain ⟨B₁, B₁', c₁, w₁, hs, hex₁, -⟩ := Machine.exits_node hex
  obtain ⟨a, ha, hne, hj, rfl⟩ := proof_lockRest_step hs
  have e := join_val (join_comm hj) (cell2_val l a)
  obtain ⟨B₂, B₂', c₂, w₂, hs₂, hex₂, -⟩ := Machine.exits_node hex₁
  obtain ⟨rfl, rfl⟩ := step_readA_inv e hs₂
  obtain ⟨B₃, B₃', c₃, w₃, hs₃, hex₃, -⟩ := Machine.exits_node hex₂
  obtain ⟨rfl, rfl⟩ := proof_step_rel_inv ha hj hs₃
  rw [Machine.twiceEnd_ne faultA (Ne.symm hne)] at hex₃
  exact ((HM 𝔸).exits_ret_iff.1 hex₃).2.2

theorem proof_not_faults_lockThread (l : 𝔸) (w : Heap 𝔸) : ¬ (HM 𝔸).Faults (lockThread l) w := by
  intro hf
  rcases Machine.faults_node hf with h0 | ⟨B, c₁, w₁, hs, hf₁⟩
  · exact Option.some_ne_none _ h0
  obtain ⟨a, ha, -, hj, rfl, -⟩ := proof_step_acq_inv hs
  have e := join_val (join_comm hj) (cell2_val l a)
  rcases Machine.faults_node hf₁ with h0 | ⟨B₂, c₂, w₂, hs₂, hf₂⟩
  · rw [step_readA, e] at h0
    exact Option.some_ne_none _ h0
  obtain ⟨rfl, rfl⟩ := step_readA_inv e hs₂
  rcases Machine.faults_node hf₂ with h0 | ⟨B₃, c₃, w₃, hs₃, hf₃⟩
  · rw [proof_step_relA_eq ha hj] at h0
    exact Option.some_ne_none _ h0
  obtain ⟨rfl, rfl⟩ := proof_step_rel_inv ha hj hs₃
  exact proof_not_faults_lockRest l _ _ hf₃

theorem proof_exits_lockThread {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {z : PUnit}
    (hex : (HM 𝔸).Exits (lockThread l) w B z w') : w' = w := by
  obtain ⟨B₁, B₁', c₁, w₁, hs, hex₁, -⟩ := Machine.exits_node hex
  obtain ⟨a, ha, -, hj, rfl, -⟩ := proof_step_acq_inv hs
  have e := join_val (join_comm hj) (cell2_val l a)
  obtain ⟨B₂, B₂', c₂, w₂, hs₂, hex₂, -⟩ := Machine.exits_node hex₁
  obtain ⟨rfl, rfl⟩ := step_readA_inv e hs₂
  obtain ⟨B₃, B₃', c₃, w₃, hs₃, hex₃, -⟩ := Machine.exits_node hex₂
  obtain ⟨rfl, rfl⟩ := proof_step_rel_inv ha hj hs₃
  exact proof_exits_lockRest hex₃

theorem proof_lockThread_triple (l : 𝔸) :
    (HM 𝔸).Triple (lockThread l) {emp} {q | q.2 = emp} := by
  refine Machine.Triple.intro (Machine.withGhost_equivariant heap_equivariant) (sQ := ∅)
    (supports_set fun π _ q hq => ?_) ∅ ?_
  · show π • q.2 = emp
    rw [show q.2 = emp from hq]
    exact NomSepAlg.smul_emp π
  · rintro h rfl g w hj
    obtain rfl : g = w := join_func (join_comm (join_emp g)) hj
    refine ⟨proof_not_faults_lockThread l g, fun B z w' hex _ => ⟨emp, ?_, rfl⟩⟩
    rw [proof_exits_lockThread hex]
    exact join_comm (join_emp g)

theorem proof_lockThread_faults {M' : Machine 𝔸 (GS 𝔸) (Heap 𝔸)} (ℒ : M'.Locks Unit) {l : 𝔸}
    (hopA : ℒ.op (acqA l) = some (.acq ())) (hopR : ℒ.op (relA l) = some (.rel ()))
    (hokA : ℒ.ok (acqA l) ()) (hokR : ℒ.ok (relA l) ()) (hopD : ℒ.op (readA l) = none)
    (hopF : ℒ.op faultA = none)
    (hD : ∀ w, M'.step (readA l) w = (HM 𝔸).step (readA l) w)
    (hF : ∀ w, M'.step faultA w = none) (a : 𝔸) :
    (Machine.lockMachine ℒ).Faults (lockThread l) (cell2 l a, (Free.some {()} : Free Unit)) :=
  ℒ.twice_faults (supports_lockThread l) hopA hopR hokA hokR hopD hopF
    (v := Val.name a) (OD := {Res.mk ∅ (Val.name a, cell2 l a)})
    (by rw [hD, step_readA, cell2_val]; rfl) (Set.mem_singleton _) (hF _)
    (Finset.mem_singleton_self ())

theorem proof_not_locks_inhale (ℒ : (HM 𝔸).Locks Unit) {l : 𝔸} {i : Unit}
    (hop : ℒ.op (acqA l) = some (.acq i)) (hok : ℒ.ok (acqA l) ()) (a : 𝔸) :
    cell2 l a ∉ ℒ.R i := by
  intro hr
  obtain ⟨O, hstep, hmem⟩ := ℒ.hacq (acqA l) i hop () hok emp (cell2 l a) (cell2 l a) hr
    (join_comm (join_emp _))
  obtain rfl : inhaleSet (A := Unit) (listFam l) emp = O := Option.some.inj hstep
  obtain ⟨a₀, p₀, wp, hp, hjp, -, heq⟩ := hmem
  obtain ⟨b, hb, rfl⟩ := hp
  obtain rfl := join_func hjp (join_comm (join_emp _))
  obtain ⟨-, hdis⟩ := Res.eq_of_mk_eq_mk_empty heq.symm
  have hb1 : b ∈ supp (𝔸 := 𝔸) (a₀, cell2 l b) := by
    rw [supp_prod]
    exact Finset.mem_union_right _ (mem_supp_cell2 l b)
  refine Finset.disjoint_left.1 hdis ?_ hb1
  rw [Finset.mem_sdiff]
  exact ⟨hb1, fun hin => hb (Finset.mem_singleton.1 (supp_listFam_subset l hin))⟩

omit [Infinite 𝔸] in
theorem proof_supports_takeThread (l : 𝔸) :
    Supports (↑({l} : Finset 𝔸) : Set 𝔸) (takeThread l) :=
  Machine.supports_twice
    (fun π hπ => ActSig.Act.ext rfl (heq_of_eq (supports_listFam l (by simp) π hπ)))
    (fun π hπ => ActSig.Act.ext rfl (heq_of_eq (supports_listFam l (by simp) π hπ)))
    (fun _ hπ => ActSig.Act.ext rfl (heq_of_eq (hπ l (by simp))))
    (fun π _ => ActSig.Act.ext rfl (heq_of_eq (smul_botFam π)))

theorem proof_takeThread_faults (l : 𝔸) : (MT 𝔸).Faults (takeThread l) emp := by
  obtain ⟨a, ha⟩ : ∃ a : 𝔸, a ≠ l := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({l} : Finset 𝔸)
    exact ⟨a, fun e => ha (by simp [e])⟩
  exact Machine.twice_faults (proof_supports_takeThread l) (w := emp) (w₁ := cell2 l a) (bA := ())
    (bR := ()) (v := Val.name a) (OA := takeSet (A := Unit) (listFam l) emp)
    (OD := {Res.mk ∅ (Val.name a, cell2 l a)}) (OR := {Res.mk ∅ ((), emp)}) rfl
    ⟨(), cell2 l a, cell2 l a, ⟨a, ha, rfl⟩, join_comm (join_emp _), rfl⟩
    (step_readT l a) (Set.mem_singleton _)
    (proof_step_relA_eq ha (join_comm (join_emp _))) (Set.mem_singleton _) (step_faultA _)

end SSA.LockNames
