module

public import Silmaril.SSA.TypedHoare.Thms
public import Silmaril.SSA.Krishnaswami.Std.Example.Thms

/-! # Typed clients for Neel Krishnaswami's SSA and CSL -/

@[expose] public section

namespace Silmaril.SSA.TypedHoare.Examples

open _root_.SSA SSA.Ref SSA.Nom SSA.SepAlg Silmaril.Logic.Hoare.Typed
open scoped ProdAlg Pointwise

noncomputable section

section Lookup

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
    {I : Ref.Model A S W} (T : ThrModel I)

-- Keep the concrete frontend in both arguments. Testing an abstract F
-- alone would miss failures when Lean reduces the program projection.
example : logicFor (Concurrent.refined T).program (Concurrent.refined T) =
    logicFor (Program.of (Concurrent.Region T)) (Concurrent.model (Concurrent.refined T)) := rfl

example : logicFor (Concurrent.lexical T).program (Concurrent.lexical T) =
    logicFor (Program.of (Rgn S)) (Concurrent.model (Concurrent.lexical T)) := rfl

example : logicFor (Sequential.lexical I).program (Sequential.lexical I) =
    logicFor (Program.of (Rgn S)) (Sequential.model (Sequential.lexical I)) := rfl

end Lookup

variable (A : Type) [DecidableEq A] [Infinite A]

def pass (a : Std.sig.Ty) : Rgn Std.sig [a] [a] := .br .z (.var .z)

abbrev sequential :=
  logicFor (Program.of (Rgn Std.sig)) (Sequential.model (Sequential.lexical (Std.model A)))

/-- The unique exit in a one-label stoup is the right injection. -/
theorem pass_wp (a : Std.sig.Ty) (γ : (Std.model A).env [a]) (h : Heap A)
    (Q : (Std.model A).env [a] → Set ((Std.model A).lab (lty [a]) × Heap A))
    {D : Finset A} (hq : Supports (↑D : Set A) (Q γ)) :
    h ∈ slice (wp (sequential A) (pass a) Q) γ ↔ (Sum.inr γ.2, h) ∈ Q γ :=
  Sequential.mem_wp_ret (Sequential.lexical (Std.model A)) (by
    change Tree.ret (Sum.inr ((Std.model A).val (.var .z) γ)) = _
    rw [Std.val_var_z]) hq

abbrev threads := Concurrent.refined (Std.thr A)

abbrev scheduler := logicFor (threads A).program (threads A)
abbrev ra := logicFor (threads A).program (ReleaseAcquire.model (threads A))

/-- The root owns no heap on entry. -/
def start := Concurrent.entry (obsA (Std.thr A) [] ⊤ ∅)

/-- All obligations discharged, return value 1, owned heap empty. -/
abbrev result : LTyR (Std.thr A).parts [] (.arr (Ty.base Std.SBase.val)) :=
  LTyR.arr (I := (Std.thr A).parts) (Γ := []) (Ty.base Std.SBase.val)
    ((obsA (Std.thr A) [Ty.base Std.SBase.val] ⊤ ∅).star Std.post1) Fx.one

theorem can_start : (PUnit.unit, emp) ∈ start A := ⟨rfl, rfl⟩

/-- Choose the empty relation of additional program equations. -/
def noEquations : CAx (Std.thr A) := fun _ _ _ _ => False

/-- The child owns the allocated cell until join. The parent reads the
new value, frees the cell and returns it. Use Krishnaswami's derivation. -/
theorem fork_join_deriv :
    (Concurrent.proofs (threads A) (Std.specs A) (Std.eff A) (noEquations A)).totalDeriv
      (start A) Std.prog1 (Concurrent.exit (result A)) :=
  ⟨_, _, _, le_rfl, rfl, fun _ => Concurrent.Discharged.arr Std.post1 _, Std.prog1_der .tot⟩

theorem fork_join :
    TotalCorrectness (scheduler A) (start A) Std.prog1 (Concurrent.exit (result A)) :=
  Sound.total_sound (fork_join_deriv A)

example : TotalCorrectness
    (logicFor (Concurrent.refined (Std.thr ℕ)).program (Concurrent.refined (Std.thr ℕ)))
    (start ℕ) Std.prog1 (Concurrent.exit (result ℕ)) := fork_join ℕ

theorem fork_join_ra :
    start A ≤ wp (ra A) Std.prog1 (Concurrent.exit (result A)) :=
  ProofSystem.le_wp (D := ReleaseAcquire.proofs (threads A) (Std.eff A) (noEquations A))
    (fork_join_deriv A)

end
end Silmaril.SSA.TypedHoare.Examples
