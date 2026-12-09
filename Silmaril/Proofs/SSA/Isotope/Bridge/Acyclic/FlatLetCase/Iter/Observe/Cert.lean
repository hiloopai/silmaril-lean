module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Cert.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Transport
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Certs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Split
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Thms

/-! # Proofs: certified graphs normalize to one-request graphs -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "PB" => packedExitType (List.ofFn D)

namespace CertGraph

theorem pending_permute (C : CertGraph α Φ D) (π : Equiv.Perm (Fin (C.n + 1))) :
    (C.permute π).pending = C.pending := by
  simp only [pending, permute, RowChain.mids_relabel]
  exact Equiv.sum_comp π (fun j => (C.chain j).mids.length)

theorem permute_equiv' (C : CertGraph α Φ D) (π : Equiv.Perm (Fin (C.n + 1))) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm C.g C.R)
      (graphTm (C.permute π).g (C.permute π).R) PB :=
  permute_equiv π C.w C.hentry (Fin.isLt C.entryRow) C.da

section StepFacts

variable (C : CertGraph α Φ D) {M : Ty α} {s : Flat Φ (1 + exits) 1}
  (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (C.R 0)) s) (rest : RowChain Φ C.R D M)

theorem stepChain_last : (uninlineChain C.chain ws rest (Fin.last (C.n + 1))).mids = rest.mids :=
  uninlineChain_last C.chain ws rest

theorem stepChain_zero : (uninlineChain C.chain ws rest (Fin.castSucc 0)).mids = [] :=
  uninlineChain_zero C.chain ws rest

theorem stepChain_succ (i : Fin C.n) :
    (uninlineChain C.chain ws rest i.succ.castSucc).mids = (C.chain i.succ).mids :=
  uninlineChain_succ C.chain ws rest i

/-- **Progress consumes exactly one pending split.** -/
theorem pending_step (hc : C.chain 0 = .cons M ws rest) : (C.step ws rest hc).pending + 1 = C.pending := by
  have L : ∑ j : Fin (C.n + 1 + 1), (uninlineChain C.chain ws rest j).mids.length =
      ∑ i : Fin C.n, (C.chain i.succ).mids.length + rest.mids.length := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, stepChain_last, stepChain_zero]
    simp only [stepChain_succ, List.length_nil, zero_add]
  have Rr : ∑ j : Fin (C.n + 1), (C.chain j).mids.length =
      rest.mids.length + 1 + ∑ i : Fin C.n, (C.chain i.succ).mids.length := by
    rw [Fin.sum_univ_succ, hc]
    simp [RowChain.mids]
  show ∑ j : Fin (C.n + 1 + 1), (uninlineChain C.chain ws rest j).mids.length + 1 = ∑ j : Fin (C.n + 1), (C.chain j).mids.length
  rw [L, Rr]
  omega

/-- **The progress step is a derivable equivalence.** -/
theorem step_equiv (hc : C.chain 0 = .cons M ws rest) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm C.g C.R)
      (graphTm (C.step ws rest hc).g (C.step ws rest hc).R) PB := by
  have hrow : C.g.block 0 = Flat.inlineAt rest.code s := by
    rw [C.block 0, hc]
    rfl
  exact uninline0_equiv' C.w ws rest.codeW hrow (uninlineRows C.R M) (uninlineRows_castSucc C.R M) (uninlineRows_last C.R M)
    C.hentry (Fin.isLt C.entryRow) C.da

end StepFacts

/-- **Progress**: a certified graph with a pending split is natively equivalent
to one with exactly one fewer. -/
theorem progress (C : CertGraph α Φ D) (h : 0 < C.pending) :
    ∃ C' : CertGraph α Φ D, C'.pending + 1 = C.pending ∧
      LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm C.g C.R)
        (graphTm C'.g C'.R) PB := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun j => (C.chain j).mids.length) (by unfold pending at h; omega)
  replace hj : 0 < (C.chain j).mids.length := Nat.pos_of_ne_zero hj
  let C₁ := C.permute (Equiv.swap 0 j)
  have h₁ : 0 < (C₁.chain 0).mids.length := by
    show 0 < ((C.chain (Equiv.swap 0 j 0)).relabel (Equiv.swap 0 j)).mids.length
    rw [RowChain.mids_relabel, Equiv.swap_apply_left]
    exact hj
  have hp₁ : C₁.pending = C.pending := pending_permute C _
  have E₁ := permute_equiv' (pe := pe) C (Equiv.swap 0 j)
  generalize hc : C₁.chain 0 = c₀ at h₁
  cases c₀ with
  | last w => simp [RowChain.mids] at h₁
  | cons M ws rest =>
    refine ⟨C₁.step ws rest hc, ?_, E₁.trans (step_equiv C₁ ws rest hc)⟩
    rw [pending_step C₁ ws rest hc, hp₁]

/-- **Normalization**: by induction on the pending splits, a certified graph is
natively equivalent to one with none pending. -/
theorem normalize : ∀ (k : Nat) (C : CertGraph α Φ D), C.pending = k →
    ∃ C' : CertGraph α Φ D, C'.pending = 0 ∧
      LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm C.g C.R)
        (graphTm C'.g C'.R) PB
  | 0, C, hk => ⟨C, hk, .refl C.w.graphD.toHasType⟩
  | k + 1, C, hk => by
    obtain ⟨C₁, hp, E₁⟩ := progress (pe := pe) C (by omega)
    obtain ⟨C', h', E'⟩ := normalize k C₁ (by omega)
    exact ⟨C', h', E₁.trans E'⟩

theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RowChain.code_of_mids_nil {b : Nat}
    {R : Fin b → Ty α} : ∀ {A : Ty α} (c : RowChain Φ R D A), c.mids = [] → c.code = c.lastSeg
  | _, .last _, _ => rfl
  | _, .cons _ _ _, h => by simp [RowChain.mids] at h

/-- **No pending split: every row is a one-request block.** -/
theorem oneRequest_of_pending_zero (C : CertGraph α Φ D) (h : C.pending = 0) (j : Fin (C.n + 1)) :
    oneRequestBlock (C.g.block j) = true := by
  have hj : (C.chain j).mids.length = 0 :=
    (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ _)
  rw [C.block j, RowChain.code_of_mids_nil _ (List.length_eq_zero_iff.mp hj)]
  exact (C.one j).2

end CertGraph

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
