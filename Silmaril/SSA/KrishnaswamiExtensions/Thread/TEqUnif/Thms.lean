module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNomIter.Thms
import Silmaril.Proofs.SSA.KrishnaswamiExtensions.Thread.TEqUnif

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqUnif.lean
   Adapted from revision dc2923236a7349a66e9b3a9670d6590f23c112b5.
   See NOTICES/KrishnaswamiSSA for attribution. -/

/-!
# Equality at a type is closed under the rule of uniformity ((G5) of notes/concurrent/theorems.md)

The rule `fix-unif` of the equational theory (notes/concurrent/equations.md, 4.6): a loop at the
states `X` and a loop at the states `Z`, with a function `τ : X → Z` that runs no code.  If a round
of the first loop, with `τ` after the state that goes round, is equal at the type to a round of the
second loop from the image of the state, then the first loop is equal at the type to the second
loop from the image of the state.

* `TEq.unif`: `J` is an invariant of the loop `c` at `X`, and `J'` of the loop `c'` at `Z`: each
  body is safe from each part of its invariant, for the postcondition of the loop or the invariant
  again.  From each part of `J`, the round `c x ; [inl, inr ∘ τ]` is equal at the type to the round
  `c' (τ x)`, for the postcondition of the loop or `J'`.  Then `c† x` and `c'† (τ x)` are equal at
  the type, from each part of `J`.  Nothing is asked that relates `J` and `J'`.

Silmaril uses the safety judgment of revision `80df7eae`. Its release clause does not itself
guarantee lock precision. This adaptation adds the premise `hLP` to `TEq.unif` so the proof
can use `SafeDF.gives` at a thread node. The standard heap model supplies this premise via
`SSA.Ref.locksPrecise_of_precise` and `SSA.Std.thr_precise`. For the identity map, the existing
`TEq.dagger` in `Thread/TEqIter.lean` proves congruence without `hLP`.

The proof is the coinduction of the congruence for loops, with the states of the two loops related
by `τ` and not equal.  The relation `UnifRel` has the pairs `e ; [ret, c†]` and `e' ; [ret, c'†]`,
for `e` safe and `e ; [inl, inr ∘ τ]` equal to `e'` at the type: the rest of a round and then the
loop.  A pair is of the thread of the loop, or of a child that a round forks.

Two things are new.

* The two rests have results of two types.  Equality at the type relates the first segments of
  `e ; [inl, inr ∘ τ]` and of `e'`; the first of them is the first segment of `e` with a function
  of its ends after it (`unifEnd`).  So the first segments of `e` and `e'` agree, with ends that
  the function takes to related ends: `RelNom.of_map_ret`, with the names known at the two ends
  kept, which the relation at a thread node reads.
* A result of `e` that goes round is a state `x` with a part, and equality at the type gives the
  state `τ x` with the same part, in `J'`.  The premise is for the parts of `J` at `x`.  The safety
  of `e` gives it: safety follows the same run to its end (`SafeD.aexits`), and at a thread node it
  holds of every part that the clause of the node gives (`SafeDF.gives`).

The first segment of a loop is a loop of trees of the machine (`Tree.cut_dagger`), so the segments
agree by `RelNom.dagger` of `Par/RelNomIter.lean`, whose two loops have states of two types: the
invariant on the two states is that the second is `τ` of the first, in `J` with the part, with
their names known.

* `AExits.map_ret`, `AExits.of_map_ret`: the runs of `c ; ret ∘ φ` that exit are those of `c`,
  with the same names.
* `RelNom.of_map_ret`: if `c ; ret ∘ φ` and `c'` agree up to `ρ`, then `c` and `c'` agree up to
  `ρ` after `φ`, told the same names.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace Machine

/-! ## A function of the results of one tree -/

section MapRet

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y]
  {E : Env 𝔸 W} {φ : X → Y} {s : Finset 𝔸}

/-- A run of `c` to an exit is a run of `c ; ret ∘ φ` to the image of the exit, with the same
names. -/
theorem AExits.map_ret (hφ : FunSupports (↑s : Set 𝔸) fun x => (Tree.ret (φ x) : Tree S.R Y))
    {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} {x : X}
    (e : M.AExits E D c h q B N x h' q') (hs : s ⊆ D) :
    M.AExits E D (Tree.bind c fun x => Tree.ret (φ x)) h q B N (φ x) h' q' :=
  AExits.proof_map_ret hφ e hs

/-- A run of `c ; ret ∘ φ` to an exit is a run of `c` to an exit, whose image it is, with the same
names. -/
theorem AExits.of_map_ret [MulAction (FinPerm 𝔸) E.Q] (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {D : Finset 𝔸} {t : Tree S.R Y} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} {y : Y}
    (e : M.AExits E D t h q B N y h' q') :
    ∀ {c : Tree S.R X}, (t = Tree.bind c fun x => Tree.ret (φ x)) → AKnown E D c h q →
      ∃ x, y = φ x ∧ M.AExits E D c h q B N x h' q' :=
  @AExits.proof_of_map_ret 𝔸 _ _ S W _ _ _ M X Y _ _ E φ _ hI hW D t h h' q q' B N y e

variable {ρ : Finset 𝔸 → Y → X' → W → Prop} {c : Tree S.R X} {c' : Tree S.R X'} {h : W}

/-- If `c ; ret ∘ φ` and `c'` agree up to `ρ`, then `c` and `c'` agree up to `ρ` after `φ`.  The
relation is told the same names: a run of `c ; ret ∘ φ` is a run of `c` with the same names.
(`RelNom.of_bind_ret` has a function after each tree, and its relation is told other names.) -/
theorem RelNom.of_map_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hφ : FunSupports (↑s : Set 𝔸) fun x => (Tree.ret (φ x) : Tree S.R Y))
    (hr : M.RelNom ρ s (Tree.bind c fun x => Tree.ret (φ x)) c' h) :
    M.RelNom (fun G x x' h' => ρ G (φ x) x' h') s c c' h :=
  RelNom.proof_of_map_ret hE hI hW hc hc' hh hφ hr

end MapRet

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sc : Finset 𝔸}
  {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {c' : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)}
  {τ : X → Z}

/-! ## The rule of uniformity -/

/-- (G5), the rule of uniformity.  `J` is an invariant of the loop `c` at the states `X`, and `J'`
of the loop `c'` at the states `Z`: each body is safe from each part of its invariant, for the
postcondition of the loop or the invariant again.  From each part of `J`, a round of `c` with `τ`
after the state that goes round is equal at the type to a round of `c'` from the image of the
state, for the postcondition of the loop or `J'`.  Then the loop `c†` is equal at the type to the
loop `c'†` from the image of the state, from each part of `J`.  The postconditions and the
invariants are monotone in the names known. Silmaril adds `hLP` for the original release rule. -/
theorem TEq.unif (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hLP : ∀ p, LocksPrecise sem p)
    (hQ : Monotone Q) (hJ : Monotone J) (hJ' : Monotone J') (hSp : Monotone Sp)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (hτ : FunSupports (↑sc : Set 𝔸) τ)
    (hs : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.SafeD sem (fun D => sumPost (Q D) (J D)) Sp D (c x) p)
    (hs' : ∀ D z p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, p) ∈ J' D →
      M.SafeD sem (fun D => sumPost (Q D) (J' D)) Sp D (c' z) p)
    (h : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.TEq sem (fun D => sumPost (Q D) (J' D)) Sp D
        (Tree.bind (c x)
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun x' => Tree.ret (Sum.inr (τ x'))))
        (c' (τ x)) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.TEq sem Q Sp D (Tree.dagger c x) (Tree.dagger c' (τ x)) p :=
  TEq.proof_unif hE hI hW hLP hQ hJ hJ' hSp hc hc' hτ hs hs' h hsc hx hm

end Machine

end SSA
