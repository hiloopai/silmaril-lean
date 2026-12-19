module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.RelayContracts

/-! Induction generalizing Neel Krishnaswami's designated child1_der and
prog1_der to a variable location and a list of payloads. -/

public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs.Current
open Silmaril.X86.MemoryModel.Tso (Byte)
open _root_.SSA Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (SEOpD16 numTD16 SBase sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg
variable {Γ : Ctx sigD16} {ξ : Comp Γ} (μ : Mode) (x : Var ξ.ctx (.base .loc)) (b d : Byte)

private theorem worker :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr Nat) _ 0 ∅).star (cellF (ξ.incl x) d.toNat).wk.assn) Fx.one)
      (.op (ξ := ξ) SEOpD16.write (.pair (.var x) (numTD16 d.toNat)) (.app .stoup .unit))
      ((Designated.Ref.obsA (thr Nat) _ 0 ∅).star (cellF (ξ.incl x) b.toNat).assn) SSA.Std.eff1c9BA) := by
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.write) _ .unit
    (F := Designated.Ref.obsA (thr Nat) _ 0 ∅) ?_)
    (entails_frame (liftA _ (pt (.var (ξ.incl x)) (numTD16 b.toNat))) (Designated.Ref.obsA _ _ 0 ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]; exact star_comm _ _)
      (by
        dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift]
        rw [write_preAt]))
  refine CDerOn.exit (fun _ h => h.1.1) μ .unit (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ?_, @join_comm _ (NomSepAlg.toSepAlg Nat) _ _ _ hj⟩
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren] at h₁
  rw [write_postAt] at h₁
  show p₁ ∈ (cellF (ξ.incl x) d.toNat).assn.sat γ.1
  rw [cellF_assn]
  exact h₁

private theorem post_wk {A : sigD16.Ty} (v : Byte) :
    (LTyR.arr (I := (thr Nat).parts) (Ty.base SBase.val) (Relay.post (Γ := Γ) v) Fx.one).wk (A := A) =
      LTyR.arr (I := (thr Nat).parts) (Ty.base SBase.val) (Relay.post (Γ := A :: Γ) v) Fx.one := by
  dsimp only [LTyR.wk, LTyR.map]
  congr 1
  apply Assn.ext
  intro γ
  have num : (isNum (.var .z) v.toNat : Assn (model Nat).toInterpretation
      (Ty.base SBase.val :: Γ)).sat (γ.1.1, γ.2) =
      (isNum (.var .z) v.toNat : Assn (model Nat).toInterpretation (Ty.base SBase.val :: A :: Γ)).sat γ := by
    ext h
    erw [mem_isNum, mem_isNum, Designated.SC.Std.val_var_z, Designated.SC.Std.val_var_z]
  dsimp only [Relay.post, Assn.map, Assn.star, liftA]
  erw [num]
  rfl

private theorem loop (ds : List Byte) :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (.reg μ
      (.arr (Ty.base SBase.val) (Relay.post (result b ds)) Fx.one)
      (Relay.body ds Γ ξ x b) ((cellF (ξ.incl x) b.toNat).assn.star (Designated.Ref.obsA (thr Nat) _ ⊤ ∅))
      (bodyEffect ds)) := by
  induction ds generalizing Γ ξ b with
  | nil =>
    refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.read) _
      (numTD16 b.toNat) (F := Designated.Ref.obsA (thr Nat) _ ⊤ ∅) ?_)
      (entails_of_eq (by
        dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift]
        rw [cellF_assn, read_preAt]))
    refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.free) _ .unit
      (F := (liftA (thr Nat) (isNum (.var .z) b.toNat)).star (Designated.Ref.obsA (thr Nat) _ ⊤ ∅)) ?_)
      (entails_frame (liftA (thr Nat) (pt (.var (.s (ξ.incl x))) (numTD16 b.toNat))) _
        (liftA_mono (pt_entails_ptAny _ _))
        (by
          dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift]
          rw [read_postAt_num, liftA_star, pt_wk_num, obsA_wk, star_assoc]
          exact star_left_comm _ _ _)
        (by
          dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift]
          rw [free_preAt]
          rfl))
    refine CDerOn.conseq (by decide) μ
      (P := (Designated.Ref.obsA (thr Nat) _ ⊤ ∅).star (liftA (thr Nat) (isNum (.var (.s .z)) b.toNat)))
      (CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun γ q hq => ?_)
      (entails_of_eq (by
        dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift]
        rw [free_postAt, liftA_emp, emp_star, wk_star, liftA_wk, isNum_wk, obsA_wk]
        exact star_comm _ _))
    obtain ⟨p₁, p₂, h₁, ⟨hn, h₃, h₄⟩, hj⟩ := hq
    refine ⟨p₁, p₂, h₁, ⟨?_, h₃, h₄⟩, hj⟩
    rw [mem_isNum] at hn ⊢
    dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift]
    rw [Designated.SC.Std.val_var_z]
    exact hn
  | cons d ds ih =>
    refine CDerOn.forkObs (fun _ h => h.1.1) μ (P := cellF (ξ.incl x) b.toNat) (Q := cellF (ξ.incl x) d.toNat)
      (F := Designated.Ref.obsA (thr Nat) _ ⊤ ∅) (Φ := Assn.top)
      Assn.isPure_top (fun _ _ _ => trivial) (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
      (CDerOn.conseq (by decide) μ (worker μ x b d) (fun _ _ hw => hw.1)) ?_
    refine CDerOn.conseq (by decide) μ (CDerOn.joinObs (fun _ h => h.1.1) μ
      (Q := (cellF (ξ.incl x) d.toNat).wk) (F := Assn.emp) (m := ⊤) (O := ∅)
      ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
      (entails_of_eq (by rw [star_emp, obsA_wk]; exact star_comm _ _))
    rw [post_wk]
    refine CDerOn.conseq (by decide) μ
      (ih (Γ := Ty.base (thr Nat).tid :: Γ) (ξ := ξ.c) (.s x) d) (entails_of_eq ?_)
    rw [star_emp, assn_wk, cellF_assn, liftA_wk, pt_wk_num, cellF_assn]
    exact star_comm _ _

theorem derived (ds : List Byte) :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (Relay.judgment μ b ds) := by
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.alloc) _
    .unit (F := Designated.Ref.obsA (thr Nat) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  rw [post_wk]
  refine CDerOn.conseq (by decide) μ
    (loop (Γ := [Ty.base SBase.loc]) (ξ := Comp.nil.c) μ .z b ds) (entails_of_eq ?_)
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift]
  rw [alloc_postAt_num, cellF_assn, obsA_wk]
  rfl

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs.Current
