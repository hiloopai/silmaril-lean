module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.RelayDefs

/-! Evaluate both typed programs. Only the four heap operations differ
between the legacy and designated action signatures. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
open _root_.SSA (ActSig Tree Val)
open Silmaril.X86.MemoryModel.Tso (Byte)
open SchedulerRA (value)

abbrev T (S : ActSig) := Tree (SSA.thrSig Nat S).R (Val Nat)
variable {S : ActSig}

def stop : T S := SSA.Tree.node ⟨.inr .stop, .unit⟩ PEmpty.elim
def wait (r : T S) (i : Nat) : T S := SSA.Tree.node ⟨.inr .join, i⟩ fun _ => r
def fork (r w : T S) : T S := SSA.Tree.node ⟨.inr .fork, .unit⟩ (Sum.elim (wait r) fun _ => w)

namespace Current
open _root_.SSA Designated Designated.SC.Std
open Designated.Ref (CTm)

def write (a : Nat) (d : Byte) : T RAVLifetime.Sig :=
  SSA.Tree.node ⟨.inl .write, (a, value d)⟩ fun _ => stop
def retire (a : Nat) (v : Val Nat) : T RAVLifetime.Sig := SSA.Tree.node ⟨.inl .free, a⟩ fun _ => .ret v
def run (ds : List Byte) (a : Nat) : T RAVLifetime.Sig :=
  ds.foldr (fun d r => fork r (write a d)) (SSA.Tree.node ⟨.inl .read, a⟩ (retire a))

private theorem stop_eq : (SSA.Tree.stop₀ : T RAVLifetime.Sig) = stop := by
  unfold SSA.Tree.stop₀ stop
  erw [SSA.Tree.thrOp₀_bind]

private theorem shape (ds : List Byte) (Γ : Ctx SSA.Std.sigD16) (ξ : Comp Γ)
    (x : Var ξ.ctx (.base .loc)) (b : Byte) (γ : (model Nat).env ξ.ctx) :
    (body ds Γ ξ x b).erased.den₀ (thr Nat) γ = run ds ((model Nat).val (.var x) γ) := by
  induction ds generalizing Γ ξ b with
  | nil =>
    dsimp only [body, run, List.foldr, CTm.erased, ETm.den₀]
    refine congrArg (SSA.Tree.node _) ?_
    funext v
    unfold retire
    erw [val_var_s]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    erw [val_var_s, val_var_z]
  | cons d ds ih =>
    dsimp only [body, run, List.foldr, CTm.erased, ETm.den₀]
    erw [SSA.Tree.thrOp₀_bind]
    refine congrArg (SSA.Tree.node _) ?_
    funext x'
    cases x' with
    | inl j =>
      dsimp only [Sum.elim_inl, wait]
      erw [SSA.Tree.thrOp₀_bind, val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext u
      have e := ih (SSA.Ty.base (thr Nat).tid :: Γ) ξ.c (.s x) d (γ, j)
      erw [val_var_s] at e
      exact e
    | inr _ =>
      dsimp only [Sum.elim_inr, write]
      simp only [SSA.Tree.bind_node, SSA.Tree.ret_bind]
      erw [val_pair, val_numT, stop_eq]
      rfl

theorem start (b : Byte) (ds : List Byte) :
    (program b ds).erased.den₀ (thr Nat) PUnit.unit =
      SSA.Tree.node ⟨.inl .alloc, value b⟩ (run ds) := by
  dsimp only [program, CTm.erased, ETm.den₀]
  erw [val_numT]
  refine congrArg (SSA.Tree.node _) ?_
  funext a
  have e := shape ds [Ty.base SSA.Std.SBase.loc] Comp.nil.c .z b (PUnit.unit, a)
  erw [val_var_z] at e
  exact e
end Current

namespace Old
open _root_.SSA Ref Std
abbrev OldSig := RAModelBridge.Sig Nat

def write (a : Nat) (d : Byte) : T OldSig :=
  SSA.Tree.node ⟨.inl (.inl .write), (a, value d)⟩ fun _ => stop
def retire (a : Nat) (v : Val Nat) : T OldSig :=
  SSA.Tree.node ⟨.inl (.inl .free), a⟩ fun _ => .ret v
def run (ds : List Byte) (a : Nat) : T OldSig :=
  ds.foldr (fun d r => fork r (write a d)) (SSA.Tree.node ⟨.inl (.inl .read), a⟩ (retire a))

private theorem shape (ds : List Byte) (Γ : Ctx sig)
    (x : Var Γ (.base .loc)) (b : Byte) (γ : (model Nat).env Γ) :
    SSA.Tree.forget ((Legacy.body ds Γ x b).den γ) = run ds ((model Nat).val (.var x) γ) := by
  induction ds generalizing Γ b with
  | nil =>
    simp only [Legacy.body, List.foldr_nil, run, InfiniteScheduler.den_op]
    erw [SSA.Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext v
    unfold retire
    erw [SSA.Tree.forget_node, val_var_s]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    dsimp only [CTm.den]
    erw [SSA.Tree.forget_ret, Std.val_var_s, Std.val_var_z]
  | cons d ds ih =>
    simp only [Legacy.body, run, List.foldr_cons, InfiniteScheduler.den_op, CTm.den_fork, CTm.den_join,
      SSA.Tree.bind_node]
    erw [SSA.Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext y
    cases y with
    | inl j =>
      dsimp only [Sum.elim_inl, wait]
      erw [SSA.Tree.forget_node, Std.val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext u
      have e := ih (Ty.base (thr Nat).tid :: Γ) (.s x) d (γ, j)
      erw [val_var_s] at e
      exact e
    | inr _ =>
      dsimp only [Sum.elim_inr, write]
      erw [SSA.Tree.forget_node, val_pair, val_numT]
      refine congrArg (SSA.Tree.node _) ?_
      funext u
      dsimp only [CTm.den, SSA.Tree.stopT, stop]
      erw [SSA.Tree.ret_bind, SSA.Tree.thrOp_bind, SSA.Tree.forget_node]
      refine congrArg (SSA.Tree.node _) ?_
      funext e
      exact PEmpty.elim e

theorem start (b : Byte) (ds : List Byte) :
    SSA.Tree.forget ((Legacy.program b ds).den PUnit.unit) =
      SSA.Tree.node ⟨.inl (.inl .alloc), value b⟩ (run ds) := by
  simp only [Legacy.program, InfiniteScheduler.den_op]
  erw [val_numT, SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext a
  have e := shape ds [Ty.base SBase.loc] .z b (PUnit.unit, a)
  erw [Std.val_var_z] at e
  exact e
end Old

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
