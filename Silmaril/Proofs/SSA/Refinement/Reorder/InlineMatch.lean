module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms
public import Silmaril.Proofs.SSA.Refinement.Reorder.InlineState
import Silmaril.Proofs.SSA.Refinement.Reorder.InlineStep

/-! Adapted from Neel Krishnaswami’s SC `PoolLawForkJoin`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs.Inline

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {Z : Type u} {t a : 𝔸} {Q : Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ →
    Tree (thrSigF 𝔸 Fml S).R X}
  {σ τ : Cfg 𝔸 S W Fml X} {pp pp' px ps : Part 𝔸 W Fml}

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {q : E.Q}
  {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

local notation "Pair" => Aligned M sem E t Q κs Z r
local notation "SysE" => sys M sem E

/-- From the serial body to the scheduled child. Its reachable head, which is available
without a typing of all its continuations, suffices for removing the frame. -/
theorem serial (hw : NomSepAlg.W1 𝔸 W) :
    (SysE).Until (SysE) (Pair False) (Pair True) where
  step _ _ _ rel run := by
    cases rel with
    | @mk D σ τ q a pp pp' px ps x id h children left right fit nr =>
      have l := left.reach hw (Sys.Reach.step run)
      cases run with
      | @mk _ _ σ₁ _ s B N z hF st hd =>
        obtain ⟨w, hf⟩ := fit
        obtain ⟨_, serialFit, same, _⟩ := h.fits_down hf
        obtain rfl := hF.prod.func serialFit.prod
        have fresh : a ∉ B := fun ha => Finset.disjoint_left.mp hd ha (Finset.mem_union_left _ id)
        have id' := Finset.mem_union_left (supp z.1) (Finset.mem_union_left N id)
        have dis : Disjoint B (D ∪ supp w.1) := by rwa [← same]
        by_cases owns : s = t
        · rw [owns] at st
          have head : M.SafeDFRev sem (fun _ _ _ _ _ => True) (fun _ => Set.univ) (fun _ => Set.univ)
              D (x.bind fun _ => stopN κs) px := by
            refine safeDF_of_not_thrFault (o := τ.tok.val a) hf h.thr_a ?_ (Cfg.supports_thr right.known.pool h.thr_a).2.1
              (fun _ _ => trivial) (fun _ _ => trivial)
            exact fun bad => free_iff_no_lFault.mp right.free _ (.refl _) ⟨a, _, px, h.thr_a, bad⟩
          obtain ⟨τ₁, _, κ, b, _, _, eq, st', h'⟩ := step_body h children
            (fun y e => nr.mpr ⟨y, e⟩) (no_stop h left) hf st fresh head (hd.mono_right Finset.subset_union_left)
          have e := EStep.mk (D := D) hf st' dis
          rw [← same] at e
          exact ⟨_, e, split_return id' h' ((eq ▸ children).sub b) l (right.reach hw (.step e))
            (st'.fits ⟨w, hf⟩)⟩
        · obtain ⟨τ₁, st', h'⟩ := h.step_other_up hf st owns fresh
          have e := EStep.mk (D := D) hf st' dis
          rw [← same] at e
          exact ⟨_, e, .inl (.mk id' h' children l (right.reach hw (.step e)) (st'.fits ⟨w, hf⟩) nr)⟩
  move _ _ acc _ rel run := by
    cases rel with
    | @mk D σ τ q a pp pp' px ps x id h children left right fit nr =>
      have l := left.reach hw (Sys.Reach.move run)
      cases run with
      | @mk _ _ σ₁ _ q' B N label z hF mv step fits hd =>
        obtain ⟨w, hf⟩ := fit
        obtain ⟨_, serialFit, same, _, fresh⟩ := h.fits_down hf
        obtain rfl := hF.prod.func serialFit.prod
        have made : a ∉ label.made := fun ha => Finset.disjoint_left.mp hd
          (left.known.env.fresh _ _ _ _ _ _ mv ha) (Finset.mem_union_left _ id)
        obtain ⟨τ₁, step', h'⟩ := h.move_up hf step made
        obtain ⟨_, hf'⟩ := fits
        obtain ⟨w', fit', _⟩ := h'.fits_up hf' (step.no_run hF hf'.prod fresh made)
        have e : (SysE).move (D, τ, q) acc (D ∪ N ∪ supp w.1, τ₁, q') :=
          EMove.mk hf mv step' ⟨w', fit'⟩ (by rwa [← same])
        rw [← same] at e
        exact ⟨acc, _, e, fun m => m, .inl (.mk (Finset.mem_union_left _ (Finset.mem_union_left _ id))
          h' children l (right.reach hw (.move e)) ⟨w', fit'⟩ nr)⟩
  bot _ _ rel := (atBot rel).mp

/-- From the scheduled child to the serial body. The joining parent
cannot step while the child is running. -/
theorem parallel (hw : NomSepAlg.W1 𝔸 W) :
    (SysE).Until (SysE) (fun v u => Pair False u v) (fun v u => Pair True u v) where
  step _ _ _ rel run := by
    cases rel with
    | @mk D σ τ q a pp pp' px ps x id h children left right fit nr =>
      have v := right.reach hw (Sys.Reach.step run)
      cases run with
      | @mk _ _ τ₁ _ s B N z hF st hd =>
        have fresh : a ∉ B := fun ha => Finset.disjoint_left.mp hd ha (Finset.mem_union_left _ id)
        have id' := Finset.mem_union_left (supp z.1) (Finset.mem_union_left N id)
        have fit' := st.fits fit
        by_cases child : s = a
        · rw [child] at st
          obtain ⟨σ₁, _, κ, b, _, _, w, eq, hf, same, st', h'⟩ := h.step_child children
            (fun y e => nr.mpr ⟨y, e⟩) (no_stop h left) hF st fresh
          have e := EStep.mk (D := D) hf st' (by rwa [same])
          rw [same] at e
          exact ⟨_, e, split_return id' h' ((eq ▸ children).sub b) (left.reach hw (.step e)) v fit'⟩
        by_cases parent : s = t
        · rw [parent] at st
          obtain ⟨_, _, _, _, _, act, _⟩ := st.join_inv h.thr_t
          obtain ⟨_, _, _, ent, _⟩ := act.join_inv
          rw [h.fj.th_a] at ent
          cases (Prod.mk.inj (Option.some.inj ent)).2
        obtain ⟨σ₁, w, hf, same, st', h'⟩ := h.step_other_down hF st parent child fresh
        have e := EStep.mk (D := D) hf st' (by rwa [same])
        rw [same] at e
        exact ⟨_, e, .inl (.mk id' h' children (left.reach hw (.step e)) v fit' nr)⟩
  move _ _ acc _ rel run := by
    cases rel with
    | @mk D σ τ q a pp pp' px ps x id h children left right fit nr =>
      have v := right.reach hw (Sys.Reach.move run)
      cases run with
      | @mk _ _ τ₁ _ q' B N label z hF mv step fits hd =>
        obtain ⟨w, hf, same, _⟩ := h.fits_down hF
        obtain ⟨σ₁, step', h'⟩ := h.move_down hF step
        obtain ⟨_, hf'⟩ := fits
        obtain ⟨w', fit', _⟩ := h'.fits_down hf'
        have e : (SysE).move (D, σ, q) acc (D ∪ N ∪ supp w.1, σ₁, q') :=
          EMove.mk hf mv step' ⟨w', fit'⟩ (by rwa [same])
        rw [same] at e
        exact ⟨acc, _, e, fun m => m, .inl (.mk (Finset.mem_union_left _ (Finset.mem_union_left _ id))
          h' children (left.reach hw (.move e)) v ⟨_, hf'⟩ nr)⟩
  bot _ _ rel := (atBot rel).mpr

end SSA.Refinement.Reorder.Proofs.Inline
