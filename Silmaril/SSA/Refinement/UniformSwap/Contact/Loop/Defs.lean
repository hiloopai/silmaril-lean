module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Watch.Thms
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Checkpoint.Thms

/-!
# The public names of a batch and a necessary contact at feedback

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

/-- Record node receipts. A continuation label is deliberately
excluded so that projecting a result cannot change the register. -/
noncomputable def receipt : MvLbl 𝔸 W Fml Y → Finset 𝔸
  | .node l => l.given
  | _ => ∅

/-- Record the made names and receipts, even if the ordinary
observer forgets them. The set of extra reservations `N` is private. -/
def record (E : Env 𝔸 W Fml Y) : Env 𝔸 W Fml Y where
  Q := Finset 𝔸 × E.Q
  part s := E.part s.2
  move s B N l b s' := E.move s.2 B N l b s'.2 ∧ s'.1 = s.1 ∪ B ∪ receipt l

/-- Names needed by the source input but unavailable to the observer
of the projected round when it consumes that input. -/
noncomputable def privateNames (U : Finset 𝔸) (τ : A → A') (x : A) (r : Part 𝔸 W Fml) : Finset 𝔸 :=
  supp x \ (U ∪ supp (τ x) ∪ supp r)

/-- A marked feedback with live descendants and an infinitely marked
extension. Every such extension exposes at least one private atom
before either side forgets it. This test uses the original source
state and reservation, with no swapped inputs or extra names. -/
def Incident (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml) (o : Option Fml)
    (q : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (m : ℕ) : Prop :=
  let L := E.loop M sem c fun _ => False
  ∃ (v z : State S L) (U : Finset 𝔸) (b : Bool) (x : A) (r : Part 𝔸 W Fml),
    (sys M sem (record L)).Reach
      (D, Cfg.one T t (Tree.rounds c m a) p o, (D, (q, false)))
      (v.1, v.2.1, (U, v.2.2)) ∧
    v.2.2.2 = true ∧ v.2.1.pool.dom.Nonempty ∧ v.2.1.out.val t = some (.inr x, r) ∧
    (x, r) ∈ J ∧ (sys M sem L).move v b z ∧ z.2.1.out.val t = none ∧ (sys M sem L).Inf z ∧
    D ⊆ U ∧ supp x ⊆ z.1 ∧ Known L z.1 z.2.1 z.2.2 ∧
    z.2.2.1.1.pool.val t = some (Tree.dagger c x, r) ∧ supp (L.part z.2.2) ⊆ U ∪ supp r ∧
    ¬ (watch M sem L).Inf (z, ↑(privateNames U τ x r))

/-- From one fixed fitting start, every sufficiently long batch
admits an incident. No target term or order occurs in this test. -/
def Recurs (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Prop :=
  ∃ (E : Env 𝔸 W Fml Y) (_ : MulAction (FinPerm 𝔸) E.Q)
    (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml) (o : Option Fml)
    (q : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q),
    sd ∪ supp a ⊆ D ∧ (a, p) ∈ J ∧ Start (E.loop M sem c fun _ => False) D T t p o (q, false) ∧
    Fits sem (Cfg.one T t (c a) p o) q.2.1 ∧
    ∃ n, ∀ m ≥ n, Incident M sem J c τ E D T t a p o q m

/-- The forward premises of Krishnaswami’s uniformity rule on runs,
without the requirement that the projection preserve names. -/
structure RunSquare (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop
    extends UnifHypR M sem (Machine.namesPost J) J' sd c c' τ where
  stable : ∀ π : FinPerm 𝔸, (∀ i ∈ sd, π i = i) → ∀ x p, (x, p) ∈ J → (π • x, π • p) ∈ J
  round : ∀ D x p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) → (x, p) ∈ Machine.namesPost J D →
    LeRet M sem D (Tree.bind (c x) (Tree.rmap τ)) (c' (τ x)) p

end SSA.Pool.UniformSwap.Contact
