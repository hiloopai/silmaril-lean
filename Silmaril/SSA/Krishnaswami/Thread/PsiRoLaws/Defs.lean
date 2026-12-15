module

public import Silmaril.SSA.Krishnaswami.Thread.PsiRoEnd.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiRoLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The equations that hold by an effect (notes/concurrent/equations.md 4.10, proofs-laws.md (L3) (c), (d))

For trees of the model, with no thread node, as agreement along frames (`AgreeNom`).  `discard`,
`duplicate` and `commute-ro` are proved.  `det` is false as it was stated; the counterexample is
below, with what does hold.

## `discard`, `duplicate`, `commute-ro`: (L3) (c)

A read-only tree agrees along frames, at its part, with `⊥` or with one `ret` (`RoAt`, which `psiRo`
gives: `psiRo.roAt`), and `≈_∥` is a congruence for `;` (`AgreeNom.bind`).  So before a `;` such a tree
can be replaced by the `ret` or by `⊥` (`AgreeNom.bind_ret_left`, `AgreeNom.bind_bot_left`).

* `AgreeNom.discard`, `psiRo_discard`: `c ; d ≈_∥ d`, for `c` that agrees with a `ret`; for `c` read-only
  that does not diverge from the part alone.
* `RoAt.duplicate`, `psiRo_duplicate`: `c ; x. c ; y. r x y  ≈_∥  c ; x. r x x`.
* `RoAt.commute`, `psiRo_commute`: `c₁ ; x. c₂ ; y. r x y  ≈_∥  c₂ ; y. c₁ ; x. r x y`.
* `psiRo_discard_frame`, `psiRo_duplicate_frame`, `psiRo_commute_frame`: the same at `h · g`, for every
  frame `g`.

In `duplicate` and `commute-ro` the second run of a read-only tree starts at the part of the entry,
because the first is replaced by a `ret` before the second is looked at.  So `psiRo_end` is not
used, and the hypothesis that the actions keep the frame (`PersAct`) is not needed for these
three laws.

## `det`: (L3) (d)

The statement that was to be proved:

  if `c` refines `c'` along frames (`RefNom s c c' h`), `c` has `Ψ_nb` and `c'` has `Ψ_det`, then
  `c ≈_∥ c'` (`AgreeNom s c c' h`).

**It is false**, in a machine that has all that the theorems on `≈_∥` ask of a machine
(`DetCounter.det_false`).  The state is one token, absent or held.  `free` gives the token up, and
`take` takes it: it is blocked while the token is there, as an `inhale` is.  At the part that holds
the token, `c` is `ret ()` and `c'` is `free; take; ret ()`.

* `c'` has `Ψ_det`: the only frame is the empty one, and there its one outcome is the token.
* `c` has `Ψ_nb` (and `Ψ_ro`, and `Ψ_det`).
* `c` refines `c'` along frames: `c'` takes its two steps at once and then waits as `c` does.
* They do not agree: `c'` gives the token up and the environment takes it, or takes it and gives
  it back later, and `c'` then takes it and exits.  `c` holds the token throughout, so the
  environment cannot make these moves: `c'` covers states that `c` does not.  This is the "valley" of `exhale; inhale`
  (equations 4.13).

What goes wrong is not the form of the Lean `psiDet`, which is about one frame at a time.  With
actions that keep the frame it does give "at most one outcome at each sequence of frames":
`psiDet_along_unique` (Thread/PsiDet.lean), and so `c` too has only that outcome
(`RefNom.outcome_of_det`).  The along-frames `Ψ_det` of model 5.8 holds of `free; take` as well.
What goes wrong is the step "the left has one if it covers `ḡ`" of the proof by hand: nothing gives
that the left covers the sequences of frames that the right covers.  What does hold, by that
argument, is the equation at the ends that the left reaches: `RefNom.exits_iff_of_det`.

`free; take` does not have `Ψ_nb` (`DetCounter.not_psiNb_freeTake`).  But **the statement with
`Ψ_nb` of the right side added is false too**, by divergence: `⊥` refines `free; ⊥` along frames,
both have `Ψ_nb`, `free; ⊥` has `Ψ_det`, and `free; ⊥` gives the token up, which `⊥` never does
(`DetCounter.det_nb_false`, `Thread/DetCounterDiv.lean`).  `Ψ_nb` lets a tree diverge at a state
that it comes to, and a tree that diverges gives no part that bounds the frames that it passes.

What the argument by hand needs is that the right side has an *exit* at each state that it comes
to: `Ψ_det`, `Ψ_nb`, and that it does not diverge beside any environment.  Then the part of its
one outcome fits every frame that it passes, and the left side, which exits in the first frame
with that outcome, can wait through them.  **The statement with these hypotheses is proved**:
`RefNom.agreeNom_of_det_total` (`Thread/DetTotal.lean`), where the last hypothesis is that the
right side does not diverge from its part alone, which is what the total mode gives.

For the rule `det` of equations 4.10: by (F5) of syntax 1.5, `det` does not hold of `⟨inhale⟩`, and
`nb` holds of every other generator, and no thread generator has `det` (decision 31 of the plan);
so `det(ε')` gives `nb(ε')` of an effect made of the generators.  That does not make the rule
sound as it stands: the right side has to be total too.

* `RefNom.outcome_of_det`, `RefNom.exits_iff_of_det`: what holds with `Ψ_det` of the right only.
* `DetCounter.det_false`: the counterexample.
* `DetCounter.not_psiNb_freeTake`: its right side can be blocked.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-! ## Supports of the continuations -/

section Supp

variable {s : Finset 𝔸}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A continuation that does not use its argument. -/
theorem funSupports_const {d : Tree S.R Y} (hd : Supports (↑s : Set 𝔸) d) :
    FunSupports (↑s : Set 𝔸) (fun _ : X => d) := fun π hπ _ => hd π hπ

/-- A continuation of two arguments, at a first argument whose names are known. -/
theorem funSupports_left {r : X → Y → Tree S.R Z}
    (hr : FunSupports (↑s : Set 𝔸) (fun p : X × Y => r p.1 p.2)) {x : X} (hx : supp x ⊆ s) :
    FunSupports (↑s : Set 𝔸) (r x) := fun π hπ y => by
  have h1 : π • r x y = r (π • x) (π • y) := hr π hπ (x, y)
  rwa [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hx ha))] at h1

/-- A continuation of two arguments, at a second argument whose names are known. -/
theorem funSupports_right {r : X → Y → Tree S.R Z}
    (hr : FunSupports (↑s : Set 𝔸) (fun p : X × Y => r p.1 p.2)) {y : Y} (hy : supp y ⊆ s) :
    FunSupports (↑s : Set 𝔸) (fun x => r x y) := fun π hπ x => by
  have h1 : π • r x y = r (π • x) (π • y) := hr π hπ (x, y)
  rwa [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hy ha))] at h1

omit [Infinite 𝔸] in
/-- A continuation of two arguments, at one argument twice. -/
theorem funSupports_diag {r : X → X → Tree S.R Z}
    (hr : FunSupports (↑s : Set 𝔸) (fun p : X × X => r p.1 p.2)) :
    FunSupports (↑s : Set 𝔸) (fun x => r x x) := fun π hπ x => hr π hπ (x, x)

end Supp

variable (M) in
/-- `c` agrees along frames, at `h` knowing `s`, with `⊥` or with one `ret`: what `Ψ_ro` says of `c`
at the part `h`, with the frame `emp`. -/
def RoAt (s : Finset 𝔸) (c : Tree S.R X) (h : W) : Prop :=
  M.AgreeNom s c ⊥ h ∨ ∃ x : X, M.AgreeNom s c (Tree.ret x) h

/-! ## `det`: the statement with `Ψ_det` of the right side only is false -/

namespace DetCounter

/-- The states: one token, absent or held. -/
inductive Tok : Type u
  | absent
  | held

/-- The actions: give the token up, and take it. -/
inductive Kind : Type u
  | free
  | take

/-- The signature of the two actions. -/
abbrev sig : ActSig.{u} where
  Kind := Kind
  Arg _ := PUnit
  Ret _ := PUnit

/-- The parts: the token can be held once. -/
instance instSepAlg : SepAlg Tok.{u} where
  Join h g w := (h = Tok.absent ∧ w = g) ∨ (g = Tok.absent ∧ w = h)
  emp := Tok.absent
  join_comm := by
    rintro h g w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  join_assoc := by
    rintro a b c ab abc (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h₂
    · exact ⟨abc, h₂, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨c, Or.inl ⟨rfl, rfl⟩, h₂⟩
  join_emp _ := Or.inr ⟨rfl, rfl⟩
  join_func := by
    rintro h g w w' (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) (⟨h₃, h₄⟩ | ⟨h₃, h₄⟩) <;> subst_vars <;> rfl
  join_cancel := by
    rintro h h' g w (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) (⟨h₃, h₄⟩ | ⟨h₃, h₄⟩) <;> subst_vars <;> rfl

section Model

variable (𝔸)

/-- The parts have no names. -/
instance instTok : NomSepAlg 𝔸 Tok.{u} where
  toNominal := Nominal.discrete 𝔸 Tok
  toSepAlg := instSepAlg
  join_smul := @fun _ _ _ _ hj => hj

/-- The step of each kind of action. -/
def stepK : (k : Kind.{u}) → Tok.{u} → Option (Set (Res 𝔸 (sig.Ret k × Tok.{u})))
  | .free, .held => some {Res.mk ∅ (PUnit.unit, Tok.absent)}
  | .free, .absent => none
  | .take, .absent => some {Res.mk ∅ (PUnit.unit, Tok.held)}
  | .take, .held => some ∅

/-- The machine: `free` gives the token up and faults without it; `take` takes the token, and is
blocked while the token is there (it is an `inhale`). -/
def mach : Machine 𝔸 sig.{u} Tok.{u} where
  step a w := stepK 𝔸 a.kind w

/-- An environment: from a state with no token it takes the token. -/
def env : Env 𝔸 Tok.{u} where
  Q := Tok
  frame q := q
  move q N _ q' := q = Tok.absent ∧ N = ∅ ∧ q' = Tok.held

instance envAction : MulAction (FinPerm 𝔸) (env 𝔸).Q := (Nominal.discrete 𝔸 Tok).toMulAction

end Model

/-- `free` -/
def aFree : sig.{u}.Act := ⟨Kind.free, PUnit.unit⟩

/-- `take` -/
def aTake : sig.{u}.Act := ⟨Kind.take, PUnit.unit⟩

/-- `take; ret ()` -/
noncomputable def takeT : Tree sig.{u}.R PUnit.{u + 1} := Tree.node aTake fun _ => Tree.ret PUnit.unit

/-- `free; take; ret ()` -/
noncomputable def freeTake : Tree sig.{u}.R PUnit.{u + 1} := Tree.node aFree fun _ => takeT

/-- The configurations of `free; take` beside `env`: the tree, its part, and the state. -/
def Inv (c : Tree sig.{u}.R PUnit.{u + 1}) (h q : Tok.{u}) : Prop :=
  (c = freeTake ∧ h = Tok.held ∧ q = Tok.absent) ∨ (c = takeT ∧ h = Tok.absent) ∨
    (c = Tree.ret PUnit.unit ∧ h = Tok.held ∧ q = Tok.absent)

end DetCounter

end Machine

end SSA
