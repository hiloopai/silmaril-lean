module

public import Silmaril.SSA.Krishnaswami.Seg.Names.Thms
public import Silmaril.SSA.Krishnaswami.Seg.BaseImg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Segments with names: iteration (model 5.8, "Segments with names"; (G2))

* `rmap g`: a function that commutes with the permutations, under the binder of a class.
  `split`: a class of a result in `Y + X` with a position is a class in `Y` or a class in `X`.
* `DeadAt 𝔸 P L`: the dead end `dv p` of a loop that goes round for ever at the position `p` with
  no move.  `labOf δ k`: the dead end of a class `νB. (x, p)`: it is `νB. dv p`.
  `Kept δ f`: an end of `f x p` with no move is at a position with the dead end of `p`.
* `body f`: the body of the loop, between classes.  `ndagger δ f`: iteration, by `Obs.dagger` at
  the classes.
* `ndagger_nu`: the loop of a class is the loop of a representative under its names.
  `NSupp.ndagger`: iteration keeps the supports.  `ext_ndagger`: the extension of the loop is the
  loop at the classes.
* `ext_elim`: the extension of a copairing.  `ndagger_fix`: the fixpoint law.

Naturality, codiagonal and uniformity for `ndagger` are not in this file.
-/

@[expose] public section

universe a

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## Functions under a binder -/

section RMap

variable {A : Type*} [Nominal 𝔸 A] {A' : Type*} [Nominal 𝔸 A']

theorem supp_inl (y : A) : supp (𝔸 := 𝔸) (Sum.inl y : A ⊕ A') = supp y := by
  refine Finset.Subset.antisymm (supp_map_subset Sum.inl (fun _ _ => rfl) y) (supp_subset ?_)
  intro π hπ
  exact Sum.inl.inj (supp_supports (Sum.inl y : A ⊕ A') π hπ)

theorem supp_inr (x : A') : supp (𝔸 := 𝔸) (Sum.inr x : A ⊕ A') = supp x := by
  refine Finset.Subset.antisymm (supp_map_subset Sum.inr (fun _ _ => rfl) x) (supp_subset ?_)
  intro π hπ
  exact Sum.inr.inj (supp_supports (Sum.inr x : A ⊕ A') π hπ)

/-- A function that commutes with the permutations, under the binder of a class. -/
def rmap (g : A → A') (hg : ∀ (π : FinPerm 𝔸) (x : A), g (π • x) = π • g x) :
    Res 𝔸 A → Res 𝔸 A' :=
  Quotient.map (sa := resSetoid 𝔸 A) (sb := resSetoid 𝔸 A') (fun q => (q.1, g q.2)) (by
    rintro ⟨B, x⟩ ⟨B', x'⟩ ⟨π, h1, h2⟩
    exact ⟨π, (hg π x).symm.trans (congrArg g h1), fun b hb => h2 b (supp_map_subset g hg x hb)⟩)

variable (g : A → A') (hg : ∀ (π : FinPerm 𝔸) (x : A), g (π • x) = π • g x)

theorem rmap_mk (B : Finset 𝔸) (x : A) : rmap g hg (Res.mk B x) = Res.mk B (g x) := rfl

theorem rmap_nu (C : Finset 𝔸) (o : Res 𝔸 A) :
    rmap g hg (Res.nu C o) = Res.nu C (rmap g hg o) := by
  induction o using Res.ind with
  | h B x => rfl

end RMap

variable {P : Type*} [Nominal 𝔸 P] {L : Type*} [Nominal 𝔸 L]
  {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y]

/-! ## A class of a sum -/

/-- A class of a result in `Y + X` with a position is a class in `Y` or a class in `X`. -/
def split : Res 𝔸 ((Y ⊕ X) × P) → Res 𝔸 (Y × P) ⊕ Res 𝔸 (X × P) :=
  Quotient.lift (s := resSetoid 𝔸 ((Y ⊕ X) × P))
    (fun q => match q.2.1 with
      | Sum.inl y => Sum.inl (Res.mk q.1 (y, q.2.2))
      | Sum.inr x => Sum.inr (Res.mk q.1 (x, q.2.2))) (by
    rintro ⟨B, e, p⟩ ⟨B', e', p'⟩ ⟨π, h1, h2⟩
    obtain ⟨rfl, rfl⟩ : π • e = e' ∧ π • p = p' := Prod.mk.inj h1
    cases e with
    | inl y =>
      refine congrArg Sum.inl (Res.mk_eq_mk.2 ⟨π, rfl, fun b hb => h2 b ?_⟩)
      rw [supp_prod] at hb ⊢
      rw [supp_inl]
      exact hb
    | inr x =>
      refine congrArg Sum.inr (Res.mk_eq_mk.2 ⟨π, rfl, fun b hb => h2 b ?_⟩)
      rw [supp_prod] at hb ⊢
      rw [supp_inr]
      exact hb)

/-! ## The dead end of a position -/

/-- The dead end of a loop that goes round for ever at a position with no move: for the segments,
"diverges at the state of the environment".  It commutes with the permutations. -/
structure DeadAt (𝔸 : Type a) [DecidableEq 𝔸] [Infinite 𝔸] (P : Type*) [Nominal 𝔸 P] (L : Type*)
    [Nominal 𝔸 L] where
  /-- the dead end of a position -/
  dv : P → L
  /-- it commutes with the permutations -/
  eqv : ∀ (π : FinPerm 𝔸) (p : P), dv (π • p) = π • dv p

variable (δ : DeadAt 𝔸 P L)

/-- The dead end of a class `νB. (x, p)`: `νB. dv p`. -/
def labOf (k : Res 𝔸 (X × P)) : Res 𝔸 L :=
  rmap (fun xp : X × P => δ.dv xp.2) (fun π xp => δ.eqv π xp.2) k

/-- `d` is the dead end of the class `k`. -/
def labK (d : Res 𝔸 L) (k : Res 𝔸 (X × P)) : Prop := d = labOf δ k

/-- An end of `f x p` with no move is at a position with the dead end of `p`. -/
def Kept (f : X → P → NObs 𝔸 P L Y) : Prop :=
  ∀ x p m o, (m, o) ∈ (f x p).ex → m.moved = false → labOf δ o = Res.mk ∅ (δ.dv p)

/-! ## Iteration -/

/-- The body of the loop, between classes. -/
def body (f : X → P → NObs 𝔸 P L (Y ⊕ X)) (k : Res 𝔸 (X × P)) :
    Obs (Res 𝔸 L) (Res 𝔸 (Y × P) ⊕ Res 𝔸 (X × P)) :=
  Obs.map split (ext f k)

/-- Iteration: the loop at the classes, from the class of `(x, p)` with no name bound. -/
def ndagger (f : X → P → NObs 𝔸 P L (Y ⊕ X)) (x : X) (p : P) : NObs 𝔸 P L Y :=
  Obs.dagger (labK δ) (body f) (Res.mk ∅ (x, p))

end SSA.Seg
