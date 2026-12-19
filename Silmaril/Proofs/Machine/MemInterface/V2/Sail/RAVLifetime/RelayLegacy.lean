module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.RelayContracts

/-! Induction generalizing Neel Krishnaswami's legacy child1_der and
prog1_der to a variable location and a list of payloads. -/

public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs.Old
open Silmaril.X86.MemoryModel.Tso (Byte)
open _root_.SSA Ref Std SepAlg
open scoped Pointwise ProdAlg
variable {Γ : Ctx sig} (μ : Mode) (x : Var Γ (.base .loc)) (b d : Byte)

private theorem worker :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect (.reg μ
      (.arr .unit ((Ref.obsA (thr Nat) _ 0 ∅).star (cellF x d.toNat).wk.assn) Fx.one)
      (.op SEOp.write (.pair (.var x) (numT d.toNat)) (.app .stoup .unit))
      ((Ref.obsA (thr Nat) _ 0 ∅).star (cellF x b.toNat).assn) eff1c) := by
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.write) _ .unit
    (F := Ref.obsA (thr Nat) _ 0 ∅) ?_)
    (entails_frame (liftA _ (pt (.var x) (numT b.toNat))) (Ref.obsA _ _ 0 ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]; exact star_comm _ _)
      (by rw [write_preAt]))
  refine CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ?_, @join_comm _ (NomSepAlg.toSepAlg Nat) _ _ _ hj⟩
  rw [write_postAt] at h₁
  show p₁ ∈ (cellF x d.toNat).assn.sat γ.1
  rw [cellF_assn]
  exact h₁

private theorem post_wk {A : sig.Ty} (v : Byte) :
    (LTyR.arr (I := (thr Nat).parts) (Ty.base SBase.val) (Legacy.post (Γ := Γ) v) Fx.one).wk (A := A) =
      LTyR.arr (I := (thr Nat).parts) (Ty.base SBase.val) (Legacy.post (Γ := A :: Γ) v) Fx.one := by
  dsimp only [LTyR.wk, LTyR.map]
  congr 1
  apply Assn.ext
  intro γ
  have num : (isNum (.var .z) v.toNat : Assn (model Nat) (Ty.base SBase.val :: Γ)).sat (γ.1.1, γ.2) =
      (isNum (.var .z) v.toNat : Assn (model Nat) (Ty.base SBase.val :: A :: Γ)).sat γ := by
    ext h
    erw [mem_isNum, mem_isNum, Std.val_var_z, Std.val_var_z]
  dsimp only [Legacy.post, Assn.map, Assn.star, liftA]
  erw [num]
  rfl

private theorem loop (ds : List Byte) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect (.reg μ
      (.arr (Ty.base SBase.val) (Legacy.post (result b ds)) Fx.one)
      (Legacy.body ds Γ x b) ((cellF x b.toNat).assn.star (Ref.obsA (thr Nat) _ ⊤ ∅))
      (bodyEffect ds)) := by
  induction ds generalizing Γ b with
  | nil =>
    refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.read) (.var x)
      (numT b.toNat) (F := Ref.obsA (thr Nat) _ ⊤ ∅) ?_)
      (entails_of_eq (by rw [cellF_assn, read_preAt]))
    refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.free) (.var (.s x)) .unit
      (F := (liftA (thr Nat) (isNum (.var .z) b.toNat)).star (Ref.obsA (thr Nat) _ ⊤ ∅)) ?_)
      (entails_frame (liftA (thr Nat) (pt (.var (.s x)) (numT b.toNat))) _
        (liftA_mono (pt_entails_ptAny _ _))
        (by rw [read_postAt_num, liftA_star, pt_wk_num, obsA_wk, star_assoc]; exact star_left_comm _ _ _)
        (by rw [free_preAt]))
    refine CDerOn.conseq (by decide) μ
      (P := (Ref.obsA (thr Nat) _ ⊤ ∅).star (liftA (thr Nat) (isNum (.var (.s .z)) b.toNat)))
      (CDerOn.exit (fun _ h => h) μ (.var (.s .z)) (Fx.le_refl _) fun γ q hq => ?_)
      (entails_of_eq (by
        rw [free_postAt, liftA_emp, emp_star, wk_star, liftA_wk, isNum_wk, obsA_wk]
        exact star_comm _ _))
    obtain ⟨p₁, p₂, h₁, ⟨hn, h₃, h₄⟩, hj⟩ := hq
    refine ⟨p₁, p₂, h₁, ⟨?_, h₃, h₄⟩, hj⟩
    rw [mem_isNum] at hn ⊢
    rw [Std.val_var_z]
    exact hn
  | cons d ds ih =>
    refine CDerOn.forkObs (fun _ h => h) μ (P := cellF x b.toNat) (Q := cellF x d.toNat)
      (F := Ref.obsA (thr Nat) _ ⊤ ∅) (fun _ => thr_precise _) (fun _ => thr_noHeld _)
      (worker μ x b d) ?_
    refine CDerOn.conseq (by decide) μ (CDerOn.joinObs (fun _ h => h) μ (Q := (cellF x d.toNat).wk)
      (F := Assn.emp) (m := ⊤) (O := ∅)
      ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
      (entails_of_eq (by rw [star_emp, obsA_wk]; exact star_comm _ _))
    rw [post_wk]
    refine CDerOn.conseq (by decide) μ (ih (.s x) d) (entails_of_eq ?_)
    rw [star_emp, assn_wk, cellF_assn, liftA_wk, pt_wk_num, cellF_assn]
    exact star_comm _ _

theorem derived (ds : List Byte) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect (Legacy.judgment μ b ds) := by
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.alloc) (numT b.toNat)
    .unit (F := Ref.obsA (thr Nat) [] ⊤ ∅) ?_) (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  rw [post_wk]
  refine CDerOn.conseq (by decide) μ (loop μ .z b ds) (entails_of_eq ?_)
  rw [alloc_postAt_num, cellF_assn, obsA_wk]

theorem certified (ds : List Byte) (g : Heap Nat) : RAModelBridge.Certified 0 (Legacy.source b ds g) := by
  let s : Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Start Nat :=
    ⟨0, RAModelBridge.Memory.initial g, g⟩
  exact RangeOwnership.typed_region (s := s) (h := emp) (derived .part b ds).toCDer ⟨rfl, rfl⟩
    ⟨by rw [Std.supp_punit]; exact Finset.empty_subset _, RAModelBridge.initial_wf _,
      join_comm (join_emp _), RAModelBridge.initial_visible⟩
end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs.Old
