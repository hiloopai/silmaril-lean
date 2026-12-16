module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Invariant

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
open Vex

def good : AutoVP.Inst → Prop
  | .literal w v => BoolOK w v
  | _ => True

def legal (c : AutoVP.Code) := ∀ i ∈ c, good i
def valid (k : Code) := ∀ i ∈ k, i.elim good (fun _ => True)

@[simp] theorem legalCons (i : AutoVP.Inst) (c : AutoVP.Code) :
    legal (i::c) ↔ good i ∧ legal c := by simp [legal]
@[simp] theorem legalNil : legal [] := by simp [legal]

mutual
theorem legalExpr (e : Raw.Expr) (c : AutoVP.Code) (h : legal c) :
    legal (AutoVP.expr e c) := by
  cases e <;> simp only [AutoVP.expr]
  case const w v =>
    split <;> (try split) <;> simp_all [good,BoolOK]
    intro hw; subst w; assumption
  case op => apply legalArgs; simp [good,h]
  case ccall => apply legalArgs; simp [good,h]
  case load => simp only [legalCons, good, true_and]; apply legalExpr; simp [good,h]
  case ite =>
    apply legalExpr
    simp only [legalCons, good, true_and]
    apply legalExpr; apply legalExpr; simp [good,h]
  all_goals simp [good,h]
termination_by sizeOf e
decreasing_by all_goals subst_vars; simp_wf; omega

theorem legalArgs (es : List Raw.Expr) (c : AutoVP.Code) (h : legal c) :
    legal (AutoVP.args es c) := by
  cases es <;> simp only [AutoVP.args]
  · simp [good,h]
  · apply legalExpr; apply legalArgs; simp [good,h]
termination_by sizeOf es
decreasing_by all_goals subst_vars; simp_wf; omega
end

theorem legalBody (a : Raw.Stmt) : legal (AutoVP.body [a] []) := by
  cases a <;> simp only [AutoVP.body]
  all_goals repeat' first | apply legalExpr | simp [good] | split

@[simp] theorem validCons (i : Sum AutoVP.Inst Extra) (k : Code) :
    valid (i::k) ↔ i.elim good (fun _ => True) ∧ valid k := by simp [valid]
@[simp] theorem validNil : valid [] := by simp [valid]
theorem validLift (c : AutoVP.Code) (k : Code) (hc : legal c) (hk : valid k) :
    valid (lift c k) := by
  induction c with
  | nil => exact hk
  | cons i c ih => exact (validCons _ _).mpr ⟨(legalCons _ _).mp hc |>.1, ih ((legalCons _ _).mp hc).2⟩

theorem codeValid (b : Calls.Block) : valid (code b) := by
  have he (e k) (hk : valid k) : valid (expression e k) :=
    validLift _ _ (legalExpr _ _ legalNil) hk
  unfold code
  induction b.raw.statements with
  | nil =>
    simp only [List.foldr_nil,terminal]
    split <;> simp [he]
  | cons s ss ih =>
    simp only [List.foldr_cons,statement]
    split <;> (try split) <;> simp [validLift,legalBody,good,he,ih]

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
