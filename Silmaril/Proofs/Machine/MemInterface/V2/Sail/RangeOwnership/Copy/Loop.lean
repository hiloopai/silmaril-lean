module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Byte

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg
noncomputable section

variable {Γ : Ctx sig} {l : Vars Γ} {j : Job} {n : Nat}

private theorem nil (l : Vars Γ) (j : Job) (v : Nat → Byte) :
    (ranges l j v 0).assn = Assn.emp := by
  rw [ranges, Bytes.body, Bytes.body, fml_star_assn _ _ 0 0 0, fml_emp_assn, emp_star]

private theorem pop (l : Vars Γ) (j : Job) (v : Nat → Byte) (n : Nat) :
    (ranges l j v (n + 1)).assn =
      (cellF (l (j.src + n)) (j.before (j.src + n)).toNat).assn.star
        ((cellF (l (j.dst + n)) (v (j.dst + n)).toNat).assn.star (ranges l j v n).assn) := by
  unfold ranges
  rw [fml_star_assn _ _ 0 0 0, fml_star_assn _ _ 0 0 0, Bytes.split, Bytes.split,
    Bytes.singleton, Bytes.singleton]
  unfold cellF terms
  ac_rfl

theorem wk_cell (x : Var Γ (.base SBase.loc)) (v : Nat) (A : sig.Ty) :
    (cellF (𝔸 := Nat) x v).assn.wk (A := A) = (cellF x.s v).assn := by
  rw [cellF_assn, liftA_wk, pt_wk_num, cellF_assn]

private theorem shifted (l : Vars Γ) (j : Job) (v : Nat → Byte) (n : Nat) :
    (ranges (lift l) j v n).assn = (ranges l j v n).assn.wk.wk := by
  induction n with
  | zero => rw [nil, nil, wk_emp, wk_emp]
  | succ n ih =>
    rw [pop, pop, ih]
    simp only [wk_star, lift]
    rw [wk_cell, wk_cell, wk_cell, wk_cell]

-- Generalize the frame and exit assertion so every recursive invocation
-- can frame the already copied suffix and both result binders.
theorem loop_der (μ : Mode) (l : Vars Γ) (j : Job) (n : Nat)
    (F : CAssn (thr Nat) Γ) (Q : CAssn (thr Nat) (.unit :: Γ))
    (ret : ∀ γ, ((ranges l j (copied j) n).assn.star F).sat γ ⊆ Q.sat (γ, .unit)) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect
      (.reg μ (.arr .unit Q Fx.one) (loop l j.src j.dst n)
        ((ranges l j j.before n).assn.star F) (loopEffect n)) := by
  induction n generalizing Γ with
  | zero =>
    rw [loop, loopEffect, nil]
    rw [nil] at ret
    exact CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) ret
  | succ n ih =>
    rw [loop, loopEffect, pop, star_assoc, star_assoc]
    apply byte_rule
    let x := l (j.src + n)
    let y := l (j.dst + n)
    let u := (j.before (j.src + n)).toNat
    let G : CAssn (thr Nat) Γ := (cellF x u).assn.star ((cellF y u).assn.star F)
    have eq (v : Nat → Byte) :
        (ranges (lift l) j v n).assn.star G.wk.wk =
          ((cellF x u).assn.star ((cellF y u).assn.star ((ranges l j v n).assn.star F))).wk.wk := by
      rw [shifted, ← wk_star, ← wk_star]
      unfold G
      rw [star_left_comm, star_left_comm (ranges l j v n).assn]
    rw [← eq]
    apply ih
    rw [eq]
    intro γ
    have out := ret γ.1.1
    rw [pop, star_assoc, star_assoc, show copied j (j.dst + n) = j.before (j.src + n) by simp [copied]] at out
    exact out

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
