module

public import Silmaril.SSA.ContextsComparison.Defs
public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms

/-!
# Observational representation in Neel Krishnaswami’s concurrent SSA

New comparisons of (P4) and (T3) using the original (P6) tests.
See `NOTICES/KrishnaswamiSSA` for the source revision and attribution.
-/

@[expose] public section

namespace SSA.ContextsComparison.Observed

open Nom Ref SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- At one admissible entry, the same non-stopping pinned program must
work for every valid equivariant, obligation-independent filling and
every compatible frame known there. Its safety derivation is for the
original hole type, including token-dependent fillings. -/
def Represents {S : Sig} {W : Type} [NomSepAlg A W] {I : Model A S W} {T : ThrModel I}
    {G H : Ctx S} {k l : S.LTy} (K : LTyR T.parts G k) (P : CAssn T G)
    (C : CCtx T G k H l .reg) (L : LTyR T.parts H l) (γ : I.env H) (o : Obs) (D : Finset A) (h : W)
    (Φ : Pool.Fill A I.sig T.Fml (regHoles I G k) → T.Tr (I.lab l)) : Prop :=
  Pool.Holed I.Mt T.sem (regTy K P) Φ (fun _ => postD L γ o) (fun _ => ∅) D (h, emp) ∧
    ∀ r : ContextHoles.Filling T G k, Pool.Fill.Has I.Mt T.sem (regTy K P) ∅ r.toFill →
      ∀ g w, supp g ⊆ D → Join h g w →
        I.Mt.withSched.out (run (St.init (Tree.forget (Φ r.toFill)))) w =
          I.Mt.withSched.out (run (St.init (Tree.forget (ContextHoles.eval r.run C γ)))) w

open SSA.Std

variable {G : Ctx sig} {k : sig.LTy}

abbrev RegionFill (A : Type) [DecidableEq A] [Infinite A] (G : Ctx sig) (k : sig.LTy) :=
  Pool.Fill A (model A).sig (thr A).Fml (regHoles (model A) G k)

/-- Invoke the unique hole with its environment and obligation. -/
def invoke (γ : (model A).env G) (o : Obs)
    (r : RegionFill A G k) : (thr A).Tr ((model A).lab k) :=
  r .unit (γ, o)

/-- The same call site can require different obligations after different
executions of a prefix. Choose the argument of the pinned hole using
the contents of an owned cell. -/
noncomputable def readCall (a : A) (γ : (model A).env G) (tag : Val A → Obs)
    (r : RegionFill A G k) : (thr A).Tr ((model A).lab k) :=
  Tree.bind (Tree.thrF ((model A).act SEOp.read a)) fun v => invoke γ (tag v) r

/-- A check on the prefix's postcondition. The cell identifies an
admissible obligation. The hole's return contract implies the
requested return contract. No comparison of trees is assumed. -/
def Ready (K : LTyR (thr A).parts G k) (P : CAssn (thr A) G)
    (a : A) (γ : (model A).env G) (tag : Val A → Obs)
    (Q : Set ((model A).lab k × Part A (Heap A) (thr A).Fml))
    (D : Finset A) (p : Part A (Heap A) (thr A).Fml) : Prop :=
  supp p ⊆ D ∧ ∃ v, p.1.val a = some v ∧ (p, tag v) ∈ P.sat γ ∧ postD K γ (tag v) ⊆ Q

/-- The prefix may have hidden a choice of obligation behind a
single result. Recover the choice without changing the hole type. -/
noncomputable def dispatch {Z : Type} (c : (thr A).Tr Z)
    (a : A) (γ : (model A).env G) (tag : Val A → Obs) (r : RegionFill A G k) :
    (thr A).Tr ((model A).lab k) :=
  Tree.bind c fun _ => readCall a γ tag r

/-- The prefix of `ContextsComparison.context`, at any argument. -/
noncomputable def choose (γ : (model ℤ).env Γ) : T.Tr Unit :=
  Tree.thrF ((model ℤ).inhale .unit (((cell 0).or (cell 1)).fam γ))

/-- Cell 1 passes the obligation to the hole. Cell 0 retains it. -/
def obligation : Val ℤ → Obs
  | .num 1 => Obs.obs ⊤ ∅
  | _ => Obs.none

/-- One pinned program for the two possible heaps, independent of the
filling, frame and known names. -/
noncomputable def representative (γ : (model ℤ).env Γ) : Fill → T.Tr Unit :=
  dispatch (choose γ) γ.2 (γ, ()) obligation

end SSA.ContextsComparison.Observed
