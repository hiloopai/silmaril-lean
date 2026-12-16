module

public import Silmaril.SSA.ContextsComparison.Observed.Defs
import Silmaril.Proofs.SSA.ContextsComparison.Observed.Choice
import Silmaril.Proofs.SSA.ContextsComparison.Observed.Transfer

/-!
# Representing typed contexts by Neel Krishnaswami's safe programs modulo scheduler outcomes

A sufficient condition and a positive answer for the context of
`SSA.ContextsComparison.not_holed`. See the concurrent context comparison.
-/

public section

namespace SSA.ContextsComparison.Observed

open Nom Ref SepAlg
open scoped ProdAlg

section Transfer

variable {A : Type} [DecidableEq A] [Infinite A]
  {S : Sig} {W : Type} [NomSepAlg A W] {I : Model A S W} {T : ThrModel I}
  {G H : Ctx S} {k l : S.LTy} {K : LTyR T.parts G k} {P : CAssn T G}
  {C : CCtx T G k H l .reg} {L : LTyR T.parts H l} {γ : I.env H} {o : Obs} {D : Finset A}
  {Φ : Pool.Fill A I.sig T.Fml (regHoles I G k) → T.Tr (I.lab l)}
  {h g w : W} {s t : CTm T G k .reg}

/-- Comparison with syntactic plugging at the original hole type. -/
theorem Represents.plug (rep : Represents K P C L γ o D h Φ)
    (hs : Pool.Fill.Has I.Mt T.sem (regTy K P) ∅ (regFill s)) (hg : supp g ⊆ D) (j : Join h g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (Φ (regFill s))))) w =
      I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug s).den γ)))) w :=
  Proofs.plug rep hs hg j

/-- Pinned closed contextual equality suffices in a represented context.
No open equivalence of the fillings is needed. -/
theorem Represents.transfer (rep : Represents K P C L γ o D h Φ)
    (eq : Pool.Fill.CtxEq I.Mt T.sem (regTy K P) ∅ (regFill s) (regFill t))
    (hh : supp h ⊆ D) (hg : supp g ⊆ D) (j : Join h g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug s).den γ)))) w =
      I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug t).den γ)))) w :=
  Proofs.transfer rep eq hh hg j

end Transfer

open SSA.Std

section Dispatch

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "T" => thr A
local notation "M" => Model.Mt (model A)

variable {a : A} {v : Val A} {D : Finset A} {p : Part A (Heap A) (thr A).Fml}

/-- An owned read is open-equivalent to returning the current value. -/
theorem read_eq (ha : a ∈ D) (hp : supp p ⊆ D) (hv : p.1.val a = some v) :
    Pool.Equiv M (T).sem D (Tree.thrF ((model A).act SEOp.read a)) (Tree.ret v) p :=
  Proofs.read_eq ha hp hv

variable {G : Ctx sig} {k : sig.LTy} {γ : (model A).env G} {tag : Val A → Obs}
  {K : LTyR (thr A).parts G k} {P : CAssn (thr A) G}
  {Q : Set ((model A).lab k × Part A (Heap A) (thr A).Fml)}
  {r : RegionFill A G k} {s : Finset A}

/-- Type-check the dispatch with the pinned, token-dependent contract. -/
theorem read_holed (ha : a ∈ D) (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) tag)
    (ready : Ready K P a γ tag Q D p) :
    Pool.Holed M (T).sem (regTy K P) (readCall a γ tag) (fun _ => Q) (fun _ => ∅) D p :=
  Proofs.read_holed ha hg ht ready

/-- For possibly token-dependent fillings, dispatch agrees with a call
at the actual value. A finite known support of the filling suffices. -/
theorem read_equiv (ha : a ∈ D) (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) tag)
    (hp : supp p ⊆ D) (hv : p.1.val a = some v) (pre : (p, tag v) ∈ P.sat γ)
    (hr : Pool.Fill.Has M (T).sem (regTy K P) s r) (hs : s ⊆ D) :
    Pool.Equiv M (T).sem D (readCall a γ tag r) (invoke γ (tag v) r) p :=
  Proofs.read_equiv ha hg ht hp hv pre hr hs

variable {Z : Type} [Nominal A Z] {c : (thr A).Tr Z}

variable (ha : a ∈ D) (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) tag)
  (hc : (model A).Mt.SafeD (thr A).sem (fun E => {q | Ready K P a γ tag Q E q.2})
    (fun _ => ∅) D c p)
include ha hg ht hc

/-- Lift the original safety certificate through a prefix satisfying `Ready`. -/
theorem dispatch_holed :
    Pool.Holed M (T).sem (regTy K P) (dispatch c a γ tag) (fun _ => Q) (fun _ => ∅) D p :=
  Proofs.dispatch_holed ha hg ht hc

/-- For semantic region fillings the extra read is invisible even to
the original open-pool observer. No termination premise on the prefix. -/
theorem dispatch_equiv (r : ContextHoles.Filling T G k)
    (hr : Pool.Fill.Has M (T).sem (regTy K P) ∅ r.toFill) :
    Pool.Equiv M (T).sem D (dispatch c a γ tag r.toFill) (Tree.bind c fun _ => r.run γ) p :=
  Proofs.dispatch_equiv ha hg ht hc r hr

end Dispatch

section Choice

local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

variable {γ : (model ℤ).env Γ} {D : Finset ℤ}

/-- At every initial environment, even the open comparisons agree. -/
theorem representative_equiv (hd : supp γ ⊆ D) (r : ContextHoles.Filling T Δ (.arr .unit))
    (hr : Pool.Fill.Has (model ℤ).Mt T.sem (regTy (L Δ) pre) ∅ r.toFill) :
    Pool.Equiv (model ℤ).Mt T.sem D (representative γ r.toFill) (ContextHoles.eval r.run context γ) emp :=
  Proofs.representative_equiv hd r hr

/-- One representative, uniform over valid fillings, known names and frames. -/
theorem represents (hd : supp γ ⊆ D) :
    Represents (L Δ) pre context (L Γ) γ (Obs.obs ⊤ ∅) D emp (representative γ) :=
  Proofs.represents hd

/-- Agreement with plugging and absence of faults on any starting heap. -/
theorem representative_out (γ : (model ℤ).env Γ) (r : CTm T Δ (.arr .unit) .reg)
    (hr : CValidReg (L Δ) r pre) (w : Heap ℤ) :
    (model ℤ).Mt.withSched.out (run (St.init (Tree.forget (representative γ (regFill r))))) w =
        (model ℤ).Mt.withSched.out (run (St.init (Tree.forget ((context.plug r).den γ)))) w ∧
      ¬ (model ℤ).Mt.withSched.Faults (run (St.init (Tree.forget (representative γ (regFill r))))) w ∧
      ¬ (model ℤ).Mt.withSched.Faults (run (St.init (Tree.forget ((context.plug r).den γ)))) w :=
  Proofs.representative_out γ r hr w

end Choice

end SSA.ContextsComparison.Observed
