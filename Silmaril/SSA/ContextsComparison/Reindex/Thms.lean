module

public import Silmaril.SSA.ContextsComparison.Reindex.Defs
import Silmaril.Proofs.SSA.ContextsComparison.Reindex.Inline
import Silmaril.Proofs.SSA.ContextsComparison.Reindex.Cells
import Silmaril.Proofs.SSA.ContextsComparison.Reindex.Test
import Silmaril.Proofs.SSA.ContextsComparison.Reindex.Tail

/-!
# Translating safe contexts at the original SSA hole types

New results for Neel Krishnaswami's P4, P6 and T3.
See the concurrent context comparison for examples and limitations.
-/

public section

namespace SSA.ContextsComparison.Reindex

open Nom SepAlg
open scoped ProdAlg

section Inlining

open Pool Machine

universe u

variable {A F W : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] {S H : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ j, Nominal A (H.Arg j)] [∀ j, Nominal A (H.Ret j)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {X : Type u} [Nominal A X] {Φ : Pool.Fill A S F H → Tree (thrSigF A F S).R X}
  {Q : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {D : Finset A} {p f : Part A W F}

/-- Frame both kinds of exit in the original grammar. At a fork, the parent retains the frame. -/
theorem frame (h : Holed M sem ty Φ Q Sp D p) :
    ∀ {pf}, Join p f pf → Holed M sem ty Φ (framePostD Q f) (frameStopD Sp f) D pf :=
  Proofs.frame h

variable {H' : ActSig.{u}} [∀ j, Nominal A (H'.Arg j)] [∀ j, Nominal A (H'.Ret j)]
  {ty' : HoleTy A W F H'} {ρ : Pool.Fill A S F H' → Pool.Fill A S F H}

/-- Inline programs at all holes, also under fork and iteration. It suffices to check
individual unframed calls, and that substitution introduces no support. -/
theorem inline (hs : ∀ s r, Pool.Fill.Supports s r → Pool.Fill.Supports s (ρ r))
    (hc : ∀ k z E v, supp z ⊆ E → supp v ⊆ E → v ∈ ty.pre k z →
      Holed M sem ty' (fun r => ρ r k z) (ty.post k z) (fun _ => ∅) E v)
    (h : Holed M sem ty Φ Q Sp D p) :
    Holed M sem ty' (fun r => Φ (ρ r)) Q Sp D p :=
  Proofs.inline hs hc h

end Inlining

open Ref SSA.Std Observed

section Contracts

variable {A : Type} [DecidableEq A] [Infinite A] {G : Ctx sig} {k : sig.LTy}
  {b : Selector A G} {K L : LTyR (thr A).parts G k} {P U : CAssn (thr A) G}

local notation "M" => Model.Mt (model A)
local notation "T" => thr A

variable {D : Finset A}
variable (hb : Accepts b K P L U)
include hb

variable {X : Type} [Nominal A X] {Φ : RegionFill A G k → (thr A).Tr X}
  {Q : Finset A → Set (X × Part A (Heap A) (thr A).Fml)}
  {Sp : Finset A → Set (Part A (Heap A) (thr A).Fml)} {p : Part A (Heap A) (thr A).Fml}

/-- Adapt a safe program while keeping its part, support bound and both postconditions. -/
theorem Accepts.holed (h : Pool.Holed M (T).sem (regTy L U) Φ Q Sp D p) :
    Pool.Holed M (T).sem (regTy K P) (fun r => Φ (adapt b r)) Q Sp D p :=
  Proofs.holed hb h

/-- Adapt a possibly token-dependent filling with arbitrary finite support. -/
theorem Accepts.has {s : Finset A} {r : RegionFill A G k}
    (hr : Pool.Fill.Has M (T).sem (regTy K P) s r) :
    Pool.Fill.Has M (T).sem (regTy L U) s (adapt b r) :=
  Proofs.has hb hr

variable {r t : ContextHoles.Filling (thr A) G k}

/-- Obligation-independent fillings are already valid for the caller. -/
theorem Accepts.valid (hr : Pool.Fill.Has M (T).sem (regTy K P) ∅ r.toFill) :
    Pool.Fill.Has M (T).sem (regTy L U) ∅ r.toFill :=
  Proofs.valid hb hr

/-- After any valid semantic substitution the original and adapted programs
are equivalent in the open order, including at nonempty stop postconditions. -/
theorem Accepts.equiv (hr : Pool.Fill.Has M (T).sem (regTy K P) ∅ r.toFill)
    (h : Pool.Holed M (T).sem (regTy L U) Φ Q Sp D p) :
    Pool.EquivS M (T).sem Sp D (Φ (adapt b r.toFill)) (Φ r.toFill) p :=
  Proofs.equiv hb hr h

variable {u g w : Heap A}

/-- Agreement in each original scheduler test. -/
theorem Accepts.out (hr : Pool.Fill.Has M (T).sem (regTy K P) ∅ r.toFill)
    (h : Pool.Holed M (T).sem (regTy L U) Φ Q (fun _ => ∅) D (u, emp))
    (hu : supp u ⊆ D) (hg : supp g ⊆ D) (hj : Join u g w) :
    (M).withSched.out (run (St.init (Tree.forget (Φ (adapt b r.toFill))))) w =
      (M).withSched.out (run (St.init (Tree.forget (Φ r.toFill)))) w :=
  Proofs.out hb hr h hu hg hj

/-- Transfer closed contextual equality, including the two validity premises. -/
theorem Accepts.ctxEq (eq : Pool.Fill.CtxEq M (T).sem (regTy K P) ∅ r.toFill t.toFill) :
    Pool.Fill.CtxEq M (T).sem (regTy L U) ∅ r.toFill t.toFill :=
  Proofs.ctxEq hb eq

/-- Convert one observational representative for a typed context into another. -/
theorem Accepts.represents {H : Ctx sig} {l : sig.LTy} {δ : (model A).env H} {o : Obs}
    {C : CCtx T G k H l .reg} {J : LTyR (thr A).parts H l}
    {Ψ : RegionFill A G k → (thr A).Tr ((model A).lab l)}
    (rep : Represents L U C J δ o D u Ψ) (hu : supp u ⊆ D) :
    Represents K P C J δ o D u (fun r => Ψ (adapt b r)) :=
  Proofs.represents hb rep hu

end Contracts

section Prefix

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Model A S W} {T : ThrModel I} {G : Ctx S} {B : S.Ty} {l : S.LTy}
  {K : LTyR T.parts (B :: G) l} {P : CAssn T (B :: G)} {J : LTyR T.parts G (.arr B)}
  {L : LTyR T.parts G l} {γ : I.env G} {o : Obs} {token : I.ty B → Obs}
  {D : Finset A} {c : CTm T G (.arr B) .reg}

/-- Certificate for a typed prefix followed by a single framed call. -/
theorem tail_holed (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 A W)
    (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) token) (pre : TailPre K P J L γ o token)
    {p : Part A W T.Fml} (hp : supp p ⊆ D) (hc : SafeAt J γ D (c.den γ) (p, o)) :
    Pool.Holed I.Mt T.sem (regTy K P) (tail c γ token) (fun _ => postD L γ o) (fun _ => ∅) D p :=
  Proofs.tail_holed hE hW hg ht pre hp hc

/-- A typed prefix and a token determined by its result suffice for stoup binding. -/
theorem tail_represents (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 A W)
    (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) token) (pre : TailPre K P J L γ o token)
    {F : CAssn T G} {u : W} (hu : supp u ⊆ D) (hm : ((u, emp), o) ∈ F.sat γ)
    (hc : CValidReg J c F) :
    Represents K P (.sletL (.lam .hole) c) L γ o D u (tail c γ token) :=
  Proofs.tail_represents hE hW hg ht pre hu hm hc

end Prefix

local instance tailPart : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

/-- The original context is also typed at the contract allowing either cell without an obligation. -/
theorem typed_cells : CCtxDer (specs ℤ) (eff ℤ) (ax ℤ) (fun _ => True) (L Δ) cells
    (.reg (L Γ) context initial) :=
  Proofs.typed_cells

/-- At the second contract one safe program agrees even as a tree, for all region fillings. -/
theorem exact_cells (γ : (model ℤ).env Γ) {D : Finset ℤ} (hg : supp γ ⊆ D) :
    ∃ Φ : Fill → T.Tr Unit, Pool.Holed (model ℤ).Mt T.sem (regTy (L Δ) cells) Φ
      (fun _ => postD (L Γ) γ (Obs.obs ⊤ ∅)) (fun _ => ∅) D emp ∧
      ∀ r : ContextHoles.Filling T Δ (.arr .unit), Φ r.toFill = ContextHoles.eval r.run context γ :=
  Proofs.exact_cells γ hg

/-- Recover the obligation of the original hole. -/
theorem can_recover : Accepts recover (L Δ) pre (L Δ) cells :=
  Proofs.can_recover

/-- Retain the obligation outside the call on either heap. -/
theorem can_retain : Accepts retain (L Δ) cells (L Δ) pre :=
  Proofs.can_retain

/-- All pinned tests at the two contracts induce exactly the same equivalence
on semantic regions, even in programs that call the hole repeatedly. -/
theorem ctxEq_iff (r t : ContextHoles.Filling T Δ (.arr .unit)) :
    Pool.Fill.CtxEq (model ℤ).Mt T.sem (regTy (L Δ) pre) ∅ r.toFill t.toFill ↔
      Pool.Fill.CtxEq (model ℤ).Mt T.sem (regTy (L Δ) cells) ∅ r.toFill t.toFill :=
  Proofs.ctxEq_iff r t

/-- Entry-wise existence of a single representative agrees for every syntactic context.
The representatives themselves may have different trees. -/
theorem represents_iff {H : Ctx sig} {l : sig.LTy} (C : CCtx T Δ (.arr .unit) H l .reg)
    (J : LTyR T.parts H l) (δ : (model ℤ).env H) (o : Obs) {D : Finset ℤ} {u : Heap ℤ}
    (hu : supp u ⊆ D) :
    (∃ Φ, Represents (L Δ) pre C J δ o D u Φ) ↔
      (∃ Ψ, Represents (L Δ) cells C J δ o D u Ψ) :=
  Proofs.represents_iff C J δ o hu

/-- The two substitutions from the exact-tree test have different scheduler outcomes. -/
theorem observations (γ : (model ℤ).env Δ) (w : Heap ℤ) :
    (model ℤ).Mt.withSched.out (run (St.init (Tree.forget (finish.den γ)))) w =
        some {some (Res.mk ∅ ((), w))} ∧
      ∃ O, (model ℤ).Mt.withSched.out (run (St.init (Tree.forget (repeatForever.den γ)))) w = some O ∧ none ∈ O :=
  Proofs.observations γ w

/-- With a zero cell, a safe bare hole distinguishes the two typed substitutions. -/
theorem distinguishes :
    ¬ Pool.Fill.CtxEq (model ℤ).Mt T.sem (regTy (L Δ) pre) ∅ (regFill finish) (regFill repeatForever) :=
  Proofs.distinguishes

end SSA.ContextsComparison.Reindex
