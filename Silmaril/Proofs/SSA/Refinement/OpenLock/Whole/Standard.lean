module

public import Silmaril.SSA.Refinement.OpenLock.Whole.Thms
public import Silmaril.SSA.Refinement.OpenLock.Standard.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

/-! Discharge the domain premises for Krishnaswami's unit exits and heap invariants. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

open Nom SepAlg Pool Ref SSA.Std OpenLock.Standard
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {ℓ m : A} {D : Finset A}
  {Sp : Finset A → Set (Part A (Heap A) (Fml A))}
  {p a b : Part A (Heap A) (Fml A)} {cl cm : LCell (Fml A)}

private theorem ret_support :
    Supports (↑D : Set A) (Tree.ret PUnit.unit : Tree (thrSigF A (Fml A) (modelD16 A).sig).R PUnit) := by
  intro π _
  rw [Tree.smul_ret]

private theorem pair_safe (hl : ℓ ∈ D) (hm : m ∈ D) (cap : AcqThen (thrD16 A).sem ℓ m p) :
    (modelD16 A).Mt.SafeDRev (thrD16 A).sem (fun _ => Set.univ) Sp D
      (pair ℓ m (Tree.ret PUnit.unit)) p := by
  obtain ⟨_, _, l, jl, keep⟩ := cap
  have mid := supports_acquireN hm (ret_support (D := D))
  apply Machine.safeD_acquireRev (supports_acquireN hl mid) l jl
  intro v hv y z hy hz
  obtain ⟨_, _, k, jm⟩ := keep v hv y z hy hz
  apply Machine.safeD_acquireRev (mid.mono (by simp)) k jm
  exact fun _ _ _ _ _ _ => Machine.safeD_retRev ret_support (Set.mem_univ _)

theorem two_four (ne : ℓ ≠ m) (hl : ℓ ∈ D) (hm : m ∈ D)
    (l : cl.held = false) (jl : Join a (cell (Heap A) ℓ cl) p)
    (k : cm.held = false) (jm : Join b (cell (Heap A) m cm) p) :
    EquivSRev (modelD16 A).Mt (thrD16 A).sem Sp D
      (forward.den (locks ℓ m)) (backward.den (locks ℓ m)) p := by
  rw [forward_den, backward_den]
  exact EquivSRev.acquire_acquire (pair_safe hl hm (acqThen ne l jl k jm))
    (pair_safe hm hl (acqThen ne.symm k jm l jl))

theorem two_full (ne : ℓ ≠ m) (hl : ℓ ∈ D) (hm : m ∈ D)
    (l : cl.held = false) (jl : Join a (cell (Heap A) ℓ cl) p)
    (k : cm.held = false) (jm : Join b (cell (Heap A) m cm) p)
    (one : cl.q = 1 ∨ cm.q = 1) :
    NoFault.EquivS (modelD16 A).Mt (thrD16 A).sem Sp D
      (forward.den (locks ℓ m)) (backward.den (locks ℓ m)) p := by
  have old := two_four (Sp := Sp) ne hl hm l jl k jm
  rw [forward_den, backward_den] at old ⊢
  have u := NoFault.Domain.of_safe old.1.safe
  have v := NoFault.Domain.of_safe old.1.safe'
  rcases one with q | q
  · have eq : cl = LCell.full false cl.fml := LCell.ext q l rfl
    rw [eq] at jl
    exact acquire_acquire Heap.w1 (ModelD16.mt_equivariant equivariantD16) (thrD16 A).sem_smul
      ne (.inl jl) u v
  · have eq : cm = LCell.full false cm.fml := LCell.ext q k rfl
    rw [eq] at jm
    exact acquire_acquire Heap.w1 (ModelD16.mt_equivariant equivariantD16) (thrD16 A).sem_smul
      ne (.inr jm) u v

theorem n1_full (γ : Inputs A) (h : γ.2 ∈ D) {R : Fml A}
    (full : Join a (cell (Heap A) γ.2 (LCell.full false R)) p) :
    NoFault.EquivS (modelD16 A).Mt (thrD16 A).sem Sp D (n1L.den γ) (n1R.den γ) p := by
  rw [n1L_den, n1R_den]
  exact acquire_release Heap.w1 (ModelD16.mt_equivariant equivariantD16) (thrD16 A).sem_smul full
    (NoFault.Domain.of_safe (safeD_acquire_release_ret (thr_preciseD16 _) full h ret_support))
    (NoFault.Domain.of_safe (Machine.safeD_retRev ret_support (Set.mem_univ _)))

theorem two_iff (ne : ℓ ≠ m) (hl : ℓ ∈ D) (hm : m ∈ D)
    (l : cl.held = false) (k : cm.held = false) (ok : emp ∈ (thrD16 A).sem cl.fml) :
    let x := forward.den (locks ℓ m)
    let y := backward.den (locks ℓ m)
    let p := cell2 (Heap A) ℓ cl m cm
    (ShowsStuckS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D x y p ↔ cl.q = 1 ∨ cm.q = 1) ∧
    (NoFault.EquivS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D x y p ↔ cl.q = 1 ∨ cm.q = 1) := by
  intro x y p
  have j := join_cell_cell2 (W := Heap A) ne cl cm
  have full := two_full (Sp := fun _ => ∅) ne hl hm l j k (join_comm j)
  have only : ShowsStuckS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D x y p →
      cl.q = 1 ∨ cm.q = 1 := by
    intro h
    by_contra none
    obtain ⟨a, b⟩ := not_or.mp none
    simp only [x, y, forward_den, backward_den] at h
    exact proper_pair ne (thr_preciseD16 _) (thr_preciseD16 _) ok l k
      (lt_of_le_of_ne cl.le a) (lt_of_le_of_ne cm.le b) h
  exact ⟨⟨only, fun h => (Correspondence.on_iff.mp (full h).1).2.2.2⟩,
    ⟨fun h => only (Correspondence.on_iff.mp h.1).2.2.2, full⟩⟩

theorem n1_four (γ : Inputs A) (h : γ.2 ∈ D)
    (l : cl.held = false) (j : Join a (cell (Heap A) γ.2 cl) p) :
    LeSRev (modelD16 A).Mt (thrD16 A).sem Sp D (n1L.den γ) (n1R.den γ) p := by
  rw [n1L_den, n1R_den]
  apply LeSRev.acquire_release _ (Machine.safeD_retRev ret_support (Set.mem_univ _))
  have mid := supports_releaseN h (ret_support (D := D))
  apply Machine.safeD_acquireRev (supports_acquireN h mid) l j
  intro v hv _ _ held jv
  obtain ⟨_, rest, total⟩ := join_assoc (join_comm held) jv
  exact Machine.safeD_releaseRev (mid.mono (by simp)) (cl := cl.setHeld true) rfl
    (thr_preciseD16 _) (join_comm total) hv (join_comm rest)
    (fun _ _ => Machine.safeD_retRev ret_support (Set.mem_univ _))

theorem n1_iff (γ : Inputs A) (h : γ.2 ∈ D) (l : cl.held = false) :
    let x := n1L.den γ
    let y := n1R.den γ
    let p := cell (Heap A) γ.2 cl
    (ShowsStuckS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D x y p ↔ cl.q = 1) ∧
    (NoFault.EquivS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D x y p ↔ cl.q = 1) := by
  intro x y p
  have full : cl.q = 1 → NoFault.EquivS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D x y p := by
    intro q
    have eq : cl = LCell.full false cl.fml := LCell.ext q l rfl
    dsimp only [p]
    rw [eq]
    exact n1_full γ h (join_comm (join_emp _))
  have only : ShowsStuckS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D x y p → cl.q = 1 := by
    intro hs
    by_contra none
    simp only [x, y, n1L_den, n1R_den] at hs
    exact proper_one (thr_preciseD16 _) l (lt_of_le_of_ne cl.le none) hs
  exact ⟨⟨only, fun q => (Correspondence.on_iff.mp (full q).1).2.2.2⟩,
    ⟨fun hs => only (Correspondence.on_iff.mp hs.1).2.2.2, full⟩⟩

end SSA.Refinement.OpenLock.Whole.Proofs
