module

public import Silmaril.SSA.LocalDivergence.Standard.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Outcomes
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Live
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Syntax
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Labels
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Derived
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Unbounded

/-! Standard instructions of Neel Krishnaswami's concurrent SSA calculus.
See NOTICES/KrishnaswamiSSA for the source and attribution. -/

public section
namespace SSA.LocalDivergence.Standard
open Nom Pool Ref SSA.Std
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Read, write, allocation and free have at most one nominal outcome.
The scheduler has two. -/
theorem heap_finite (a : (asig A).Act) (w : Heap A) {O}
    (h : (mach A).step a w = some O) : O.Finite :=
  Proofs.heap_finite a w h

/-- In the machine of typed threads, a nonfaulting instruction has finite
nominal outcomes exactly when it passes the inhale test. -/
theorem thread_finite_iff (a : (model A).sig.Act) (w : Heap A) {O}
    (h : (model A).Mt.step a w = some O) : O.Finite ↔ FiniteInhale w a :=
  Proofs.thread_finite_iff a w h

/-- A finite set of reply and resource pairs suffices at every heap. -/
theorem inhale_finite {X : Type} [Nominal A X] {f : Fam A X (Heap A)}
    (hf : {xp : X × Heap A | xp.2 ∈ f.sat xp.1}.Finite) (w : Heap A) :
    (inhaleSet f w).Finite :=
  Proofs.inhale_finite hf w

/-- Inhaling the empty heap at a finite reply type passes the test. -/
theorem inhale_emp_finite {Γ : Ctx sig} {B : sig.Ty} [Finite ((model A).ty B)]
    (γ : (model A).env Γ) (w : Heap A) :
    (inhaleSet ((Assn.emp (I := model A) (Γ := B :: Γ)).fam γ) w).Finite :=
  Proofs.inhale_emp_finite γ w

section Live

variable {X : Type} {t : A} {p : Part A (Heap A) (Fml A)}
  {E : Pool.Env A (Heap A) (Fml A) X}
variable [Nominal A X] [MulAction (FinPerm A) E.Q] {q q' : E.Q}
  {Y Z : Type} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A (Heap A) (Fml A))}
  {J' : Finset A → Set (Z × Part A (Heap A) (Fml A))}
  {sd D : Finset A} {c : Y → (thr A).Tr (X ⊕ Y)}
  {c' : Z → (thr A).Tr (X ⊕ Z)} {τ : Y → Z} {a : Y}
  {T : Tbl A (Heap A) (Fml A)} {o : Option (Fml A)}

/-- Forward divergence in the standard machine when the source tree and
each projected target loop use only allowed actions. Observer moves need
not have finitely many alternatives. -/
theorem transfer
    (H : UnifHyp (model A).Mt (thr A).sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D → Supports (↑D : Set A) (Tree.ret a : (thr A).Tr Y) →
      (a, p) ∈ J D → Le (model A).Mt (thr A).sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (hc : Machine.Acts Allowed (Tree.dagger c a))
    (hc' : ∀ b, Machine.Acts Allowed (Tree.dagger c' (τ b)))
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set A) (Tree.ret a : (thr A).Tr Y))
    (hj : (a, p) ∈ J D) (hs : Start E D T t p o q)
    (hf : Fits (thr A).sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hd : DivAt (model A).Mt (thr A).sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt (model A).Mt (thr A).sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q' :=
  Proofs.transfer H hle hc hc' hsd ha hj hs hf hd

end Live

open scoped ProdAlg

variable {Γ : Ctx sig}
  {l k m m' : sig.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'}
  {s : CTm (thr A) Γ l (.lab k)} {h : CTm (thr A) Γ m' (.lab m)}
  {t : CTm (thr A) Γ (.prod k m) (.lab m)} {t' : CTm (thr A) Γ (.prod k m') (.lab m')}
  {γ : (model A).env Γ} {e : (model A).lab m} {p : LPart A (Heap A) (Fml A)}
  {D : Finset A} {i : A} {T : Tbl A (Heap A) (Fml A)} {o : Option (Fml A)}

/-- In particular, every term with no inhale passes the test. -/
theorem of_noInhale {P : sig.CTy} {r : CTm (thr A) Γ l P} (hr : RefinedConcurrent.NoInhale r) :
    FiniteGhosts r :=
  Proofs.of_noInhale hr

/-- The annotation test covers every node of a label at every input. -/
theorem label {r : CTm (thr A) Γ l (.lab m)}
    (hr : FiniteGhosts r) (γ : (model A).env Γ) (e : (model A).lab m) :
    Machine.Acts Allowed (r.den γ e) :=
  Proofs.label hr γ e

/-- The same node bound holds for regions. -/
theorem region {r : CTm (thr A) Γ l .reg}
    (hr : FiniteGhosts r) (γ : (model A).env Γ) : Machine.Acts Allowed (r.den γ) :=
  Proofs.region hr γ

/-- Pinned partial derivability supplies semantic validity via typed thread equality.
No soundness assumption about arbitrary equations at pool equality is needed. -/
theorem valid (hs : CDer (specs A) (eff A) (ax A) (.lab .part L s K)) : CValidLab L s K :=
  Proofs.valid hs

variable {E : Pool.Env A (Heap A) (Fml A) ((model A).lab l)} [MulAction (FinPerm A) E.Q]
  {q q' : E.Q}

/-- The divergence clause of `fix-unif` for valid standard labels. Only
inhales in the two bodies or the common exit continuation need a finiteness
proof. The pure projection may forget names. -/
theorem fix_divAt (hp : h.Pure)
    (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
    (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (he : CEqLab (poolEq A) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)
    (fs : FiniteGhosts s) (ft : FiniteGhosts t) (ft' : FiniteGhosts t')
    (hm : p ∈ M.at γ e) (hD : supp γ ∪ supp e ⊆ D) (ha : Start E D T i p.1 o q)
    (hf : Fits (thr A).sem (Cfg.one T i ((CTm.fix s t).den γ e) p.1 o) (E.part q)) :
    DivAt (model A).Mt (thr A).sem E D (Cfg.one T i ((CTm.fix s t).den γ e) p.1 o) q q' ↔
    DivAt (model A).Mt (thr A).sem E D (Cfg.one T i ((h.ssubst (.fix s t')).den γ e) p.1 o) q q' :=
  Proofs.fix_divAt hp hs ht ht' hh he fs ft ft' hm hD ha hf

/-- Direct standard typings for all four labels and the semantic pool
equation between projected rounds suffice for the same observation. -/
theorem typed_fix_divAt (hp : h.Pure)
    (hs : CDer (specs A) (eff A) (ax A) (.lab .part L s K))
    (ht : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M) t M))
    (ht' : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M') t' M'))
    (hh : CDer (specs A) (eff A) (ax A) (.lab .part M' h M))
    (he : CEqLab (poolEq A) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)
    (fs : FiniteGhosts s) (ft : FiniteGhosts t) (ft' : FiniteGhosts t')
    (hm : p ∈ M.at γ e) (hD : supp γ ∪ supp e ⊆ D) (ha : Start E D T i p.1 o q)
    (hf : Fits (thr A).sem (Cfg.one T i ((CTm.fix s t).den γ e) p.1 o) (E.part q)) :
    DivAt (model A).Mt (thr A).sem E D (Cfg.one T i ((CTm.fix s t).den γ e) p.1 o) q q' ↔
    DivAt (model A).Mt (thr A).sem E D (Cfg.one T i ((h.ssubst (.fix s t')).den γ e) p.1 o) q q' :=
  fix_divAt hp (valid hs) (valid ht) (valid ht') (valid hh) he fs ft ft' hm hD ha hf

/-- An inner derivation of the square gives all pool observations, even
with unrestricted inhale. This stronger premise supplies thread equality. -/
theorem derived_fix (hp : h.Pure)
    (hs : CDer (specs A) (eff A) (ax A) (.lab .part L s K))
    (ht : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M) t M))
    (ht' : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M') t' M'))
    (hh : CDer (specs A) (eff A) (ax A) (.lab .part M' h M))
    (he : CDer (specs A) (eff A) (ax A) (.eqLab false (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Proofs.derived_fix hp hs ht ht' hh he

/-- Standard partial typing permits an inhale returning an arbitrary value. -/
theorem arbitraryValue_typed :
    CDer (specs A) (eff A) (ax A)
      (.lab .part (.arr (.base SBase.val) .top Fx.one) (arbitraryValue A)
        (.arr .unit .top (Fx.both Fx.none Fx.one))) :=
  Proofs.arbitraryValue_typed A

/-- The directly typed example fails the syntactic finiteness test. -/
theorem arbitraryValue_not_finiteGhosts : ¬ FiniteGhosts (arbitraryValue A) :=
  Proofs.arbitraryValue_not_finiteGhosts

/-- Infinite branching already occurs at the live instruction of the initial pool. -/
theorem arbitraryValue_choices (i : A) :
    ¬ FiniteChoices (model A).Mt (Cfg.one Tbl.nil i ((arbitraryValue A).den () ()) SepAlg.emp none) :=
  Proofs.arbitraryValue_choices i

/-- Even the successors of one good, supported standard pool have infinitely
many orbits. The counterexample returns a value and does not use feedback. -/
theorem not_finiteBranching :
    ¬ FiniteBranching (model A).Mt (thr A).sem ((model A).lab (.arr (.base SBase.val))) :=
  Proofs.not_finiteBranching

end SSA.LocalDivergence.Standard
