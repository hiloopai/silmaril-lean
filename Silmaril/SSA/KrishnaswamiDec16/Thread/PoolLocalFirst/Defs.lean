module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvanceRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLocalFirst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A local thread that always ends runs first: (A6) for a pool of any size (theorems.md (A6))

A thread `s` of a good pool is at `c ; k`, where the tree `c` has only actions of the model that do not
consult the frame (`Machine.LocalNode`, `Machine.Acts`) and is safe in the total mode with the part of
the thread (`Machine.SafeDTot`, with `tot`): it has no thread node, and it always ends.  Then **what the
pool shows beside an environment, it shows after steps of `s` alone by which `s` comes to the end
of `c`**, up to a renaming that fixes the names known.  What it shows is that a finite run comes to
a state in `Φ`, and diverges there if `d`, or that a run is infinite: these are the four
observations of a pool (`Ends`, `Covers`, `DivAt`, `Infs` of `Thread/PoolEnv.lean`).

The pool has any number of threads, and the environment is any environment with names.  The proof
is by induction on the safety of `c` in the total mode; each step is `advance_fin` and `advance_inf`
of `Thread/PoolAdvanceRun.lean`.

The renaming is needed: in a run in which `s` takes no step, the environment may make a name that the
step of `s` taken first would make; the run after the step has another name there.

* `Machine.LocalNode M Fml`: an action of a thread that is an action of the model which does not
  consult the frame.
* `SRun M sem E s`: steps of the thread `s` at actions of the model.  `SStep.inv`: one such step, at
  a node that is known.
* `TRun M sem E s k c u y u'`: the steps of `s` alone along the tree `c` to its leaf `y`, from `u` to `u'`.
* `RunsFirst M sem E s D σ q c k`: what the pool shows, it shows after steps of `s` along `c` to `k y`, for
  some `y`.
* `local_first`: **(A6) for a pool.**
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- An action of a thread that is an action of the model which does not consult the frame. -/
def LocalNode (M : Machine 𝔸 S W) (Fml : Type u) (a : (thrSigF 𝔸 Fml S).Act) : Prop :=
  ∃ (k : S.Kind) (v : S.Arg k), a = ⟨.inl k, v⟩ ∧ M.LocalAct ⟨k, v⟩

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X}

/-- Steps of the thread `s` at actions of the model, beside `E`. -/
abbrev SRun (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (s : 𝔸) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop :=
  Relation.ReflTransGen (SStep M sem E s)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- They are a run of the pool. -/
theorem SRun.reach {s : 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : SRun M sem E s u u') : (sys M sem E).Reach u u' :=
  Sys.rtg_mono (fun _ _ h => Or.inl h.step) h

/-- **The steps of the thread `s` alone along the tree `c`, to its leaf `y`**, when `s` is at `c ; k`: each
is a step at the action of the model at the root, with the result at which the run goes on. -/
inductive TRun (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (s : 𝔸)
    {Y : Type u} (k : Y → Tree (thrSigF 𝔸 Fml S).R X) :
    Tree (thrSigF 𝔸 Fml S).R Y → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Y →
      Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- at a leaf -/
  | ret (y : Y) (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : TRun M sem E s k (Tree.ret y) u y u
  /-- a step at an action of the model -/
  | step {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} {k₀ : S.Kind}
      {v₀ : S.Arg k₀} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
      {p e : Part 𝔸 W Fml} {B : Finset 𝔸} {b : S.Ret k₀} {w' h' : W} {y : Y}
      {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} :
      FitsAt sem σ (E.part q) z →
      σ.pool.val s = some ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k, p) →
      BigJoin (σ.part (E.part q)) (σ.slots.erase (.thr s)) e → Join p e z →
      M.ActStep ⟨k₀, v₀⟩ z.1 B b w' → Join h' e.1 w' → Disjoint B (D ∪ supp z.1) →
      TRun M sem E s k (κ b)
        (D ∪ (supp z.1 ∪ supp (b, w')) ∪ supp z.1, σ.setThr s ((κ b).bind k) (h', p.2), q) y u' →
      TRun M sem E s k (Tree.node ⟨.inl k₀, v₀⟩ κ) (D, σ, q) y u'

variable [MulAction (FinPerm 𝔸) E.Q]

/-- What the pool `σ` shows beside `E`, it shows after steps of the thread `s` alone along `c`, by which `s`
comes to `k y` for some `y`, up to a renaming that fixes the names known.  What a finite run shows: it comes to
a state in `Φ`, and diverges there if `d`; here `Φ` is of states with no thread, or of the states of
the environment only, and of these only if `d`.  And an infinite run. -/
def RunsFirst {Y : Type u} (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (s : 𝔸) (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml X) (q : E.Q) (c : Tree (thrSigF 𝔸 Fml S).R Y)
    (k : Y → Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  (∀ (Φ : Cfg 𝔸 S W Fml X × E.Q → Prop) (d : Bool),
    (∀ σ' q', Φ (σ', q') → σ'.pool.dom = ∅ ∨ ∀ σ'', Φ (σ'', q')) →
    (d = true → ∀ σ' σ'' q', Φ (σ', q') → Φ (σ'', q')) →
    (sys M sem E).Fin (fun w => Φ w.2) d (D, σ, q) →
    ∃ (D' : Finset 𝔸) (y : Y) (p' : Part 𝔸 W Fml),
      TRun M sem E s k c (D, σ, q) y (D', σ.setThr s (k y) p', q) ∧
      (sys M sem E).Fin (fun w => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • w.2)) d
        (D', σ.setThr s (k y) p', q)) ∧
  ((sys M sem E).Inf (D, σ, q) →
    ∃ (D' : Finset 𝔸) (y : Y) (p' : Part 𝔸 W Fml),
      TRun M sem E s k c (D, σ, q) y (D', σ.setThr s (k y) p', q) ∧
      (sys M sem E).Inf (D', σ.setThr s (k y) p', q))

end Pool

end SSA
