module

public import Silmaril.Machine.MemInterface.Supported.Defs
import Silmaril.Proofs.Machine.MemInterface.Supported.Execution

/-!
# Signature inclusion and conditional execution preservation

The structural laws require only predicate inclusion. Comparing independently
chosen handlers additionally requires a commuting step map, as in `run_translate`.
-/

public section

namespace Silmaril.Machine.MemInterface

open CategoryTheory

namespace Interface

variable (I : Interface) {P Q R : I.Cmd → Prop}

theorem inclusion_injective (P : I.Cmd → Prop) : Function.Injective (I.inclusion P).cmdMap :=
  Subtype.val_injective

theorem widen_injective (h : ∀ c, P c → Q c) : Function.Injective (I.widen h).cmdMap :=
  fun _ _ e => Subtype.ext (congrArg (fun c : {c // Q c} => c.val) e)

@[simp] theorem widen_id : I.widen (fun _ (p : P _) => p) = 𝟙 (I.select P) := rfl

theorem widen_comp (h : ∀ c, P c → Q c) (k : ∀ c, Q c → R c) :
    I.widen h ≫ I.widen k = I.widen (fun c p => k c (h c p)) := rfl

@[simp] theorem widen_inclusion (h : ∀ c, P c → Q c) :
    I.widen h ≫ I.inclusion Q = I.inclusion P := rfl

end Interface

namespace Supported

open V2.Free V2.StepCat

variable {I J : Interface} {A : Type} (f : Interface.Hom I J)

@[simp] theorem translate_ret (a : A) : translate f (.ret a) = .ret a := rfl

@[simp] theorem translate_request (c : I.Cmd) (k : I.Reply c → FreeI I A) :
    translate f (.request c k) =
      .request (f.cmdMap c) (fun r => translate f (k (f.replyMap c r))) := rfl

@[simp] theorem translate_id (p : FreeI I A) : translate (𝟙 I) p = p := by
  induction p with
  | ret => rfl
  | request c k ih => exact congrArg (FreeI.request c) (funext ih)

theorem translate_comp {K : Interface} (f : I ⟶ J) (g : J ⟶ K) (p : FreeI I A) :
    translate (f ≫ g) p = translate g (translate f p) := by
  induction p with
  | ret => rfl
  | request c k ih =>
    exact congrArg (FreeI.request ((f ≫ g).cmdMap c)) (funext fun r => ih ((f ≫ g).replyMap c r))

/-- A step map from the restricted target to the source preserves adapted replies
and projects successors. This suffices for equality of the return value and projected
final state even when later commands depend on earlier replies. -/
theorem run_translate {M : StepModel I} {N : StepModel J} (π : StepHom (restrict f N) M)
    (p : FreeI I A) (s : N.State) :
    run M p (π.fn s) = Prod.map id π.fn (run N (translate f p) s) :=
  Proofs.Machine.MemInterface.Supported.run_translate f π p s

/-- If the source uses the pulled-back handler itself, the state map is identity. -/
theorem run_restrict (N : StepModel J) (p : FreeI I A) (s : N.State) :
    run (restrict f N) p s = run N (translate f p) s :=
  run_translate f (𝟙 (restrict f N)) p s

end Supported
end Silmaril.Machine.MemInterface
