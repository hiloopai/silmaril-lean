module

public import Silmaril.SSA.ContextsComparison.Defs
public import Silmaril.SSA.OuterSoundness.Sound
import Silmaril.Proofs.SSA.ContextsComparison.Soundness
import Silmaril.Proofs.SSA.ContextsComparison.Separation

/-!
# The boundary of (P4)/(T3) in Neel Krishnaswami's concurrent calculus

These new proofs use the unchanged standard model and both existing
context grammars. See `docs/ssa/ssa-v2/comparisons/contexts.md`.
-/

public section

namespace SSA.ContextsComparison

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

/-- The context typing uses inhale, consequence, exit narrowing and frame. -/
theorem typed : CCtxDer (specs ℤ) (eff ℤ) (ax ℤ) (fun _ => True) (L Δ) pre
    (.reg (L Γ) context initial) :=
  Proofs.typed

/-- The initial heap is empty and the address is supplied as an argument. -/
theorem entry : (emp, Obs.obs ⊤ ∅) ∈ initial.sat arg := ⟨rfl, rfl⟩

/-- The return and the silent loop are legitimate substitutions at the same type. -/
theorem typed_finish : CDer (specs ℤ) (eff ℤ) (ax ℤ) (.reg .part (L Δ) finish pre Fx.one) :=
  Std.CDer.exit .part .unit (Fx.le_refl _) (fun _ _ _ => trivial)

theorem typed_repeat : CDer (specs ℤ) (eff ℤ) (ax ℤ) (.reg .part (L Δ) repeatForever pre Fx.one) :=
  Proofs.typed_repeat

/-- Semantic programs on equivariant token-independent fillings cover this context at every entry. -/
theorem covered : ContextHoles.Covers (L Δ) pre id (.reg (L Γ) context initial) :=
  Std.covers_std typed

/-- Even at this single entry, no program in the pinned grammar agrees with
plugging on both typed substitutions. The result permits *any* known names
and return and stop postconditions. Equality here is equality of trees. -/
theorem no_representation {D : Finset ℤ} {Φ : Fill → T.Tr Unit}
    {Q : Finset ℤ → Set (Unit × Part ℤ (Heap ℤ) T.Fml)} {Sp : Finset ℤ → Set (Part ℤ (Heap ℤ) T.Fml)}
    (hc : Pool.Holed (model ℤ).Mt T.sem (regTy (L Δ) pre) Φ Q Sp D emp)
    (hf : Φ (regFill finish) = (context.plug finish).den arg) :
    Φ (regFill repeatForever) ≠ (context.plug repeatForever).den arg :=
  Proofs.no_representation hc hf

/-- Refutation even if representation is required only on partially typed terms of unit effect. -/
theorem not_holed (D : Finset ℤ) :
    ¬ ∃ Φ : Fill → T.Tr Unit, Pool.Holed (model ℤ).Mt T.sem (regTy (L Δ) pre) Φ
      (fun _ => postD (L Γ) arg (Obs.obs ⊤ ∅)) (fun _ => ∅) D emp ∧
      ∀ r, CDer (specs ℤ) (eff ℤ) (ax ℤ) (.reg .part (L Δ) r pre Fx.one) →
        Φ (regFill r) = (context.plug r).den arg := by
  rintro ⟨_, hc, h⟩
  exact no_representation hc (h _ typed_finish) (h _ typed_repeat)

section Soundness

variable {A : Type} [DecidableEq A] [Infinite A] {G G' : Ctx sig} {l l' : sig.LTy}
  {K : LTyR (thr A).parts G l} {K' : LTyR (thr A).parts G' l'} {P : CAssn (thr A) G}
  {P' : CAssn (thr A) G'} {r r' : CTm (thr A) G l .reg} {b : Bool}

/-- T3 for the original grammar, including outer laws and inner effect transfer. -/
theorem pinned_ctxEq (h : CDer (specs A) (eff A) (ax A) (.eqReg b K r r' P)) :
    Pool.Fill.CtxEq (model A).Mt (thr A).sem (regTy K P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq equivariant noInvent Heap.w1 localAct (OuterSoundness.standard h)

/-- T3 from pool equality with validity. Context coverage and the
hole equation can come from different sound extensions. -/
theorem out_of_covers (h : CEqReg (poolEq A) K r r' P)
    {C : CCtx (thr A) G l G' l' .reg} (hc : ContextHoles.Covers K P id (.reg K' C P'))
    (γ : (model A).env G') {u g w : Heap A} {o : Obs}
    (hp : (((u, emp), o) : LPart A (Heap A) (thr A).Fml) ∈ P'.sat γ) (hj : Join u g w) :
    (model A).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model A).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model A).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (model A).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  Proofs.out_of_covers h hc γ hp hj

/-- T3 for typed contexts independently of representation in the original grammar.
Equality includes divergence. No restriction on the equation flag or context rule set. -/
theorem typed_out (h : CDer (specs A) (eff A) (ax A) (.eqReg b K r r' P))
    {C : CCtx (thr A) G l G' l' .reg} {R : CRule → Prop}
    (hc : CCtxDer (specs A) (eff A) (ax A) R K P (.reg K' C P'))
    (γ : (model A).env G') {u g w : Heap A} {o : Obs}
    (hp : (((u, emp), o) : LPart A (Heap A) (thr A).Fml) ∈ P'.sat γ) (hj : Join u g w) :
    (model A).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model A).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model A).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (model A).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  out_of_covers (OuterSoundness.standard h) (covers_std hc) γ hp hj

end Soundness

end SSA.ContextsComparison
