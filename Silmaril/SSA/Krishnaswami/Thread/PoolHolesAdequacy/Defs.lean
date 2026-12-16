module

public import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolAdequacy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolHolesAdequacy.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality by programs with holes, and adequacy (notes/concurrent/model.md 5.12, (P6))

* `OutLe o o'`: neither `out` is a fault, and each outcome of `o` is one of `o'`.
* `Fill.CtxLe`: `r ≲ r'` by programs with holes: both have the types, and for every program `Φ` with
  holes that is safe at the types and does not stop its thread, from each state `h · g` with `h` a
  part of its precondition with no token, `out(run(Φ[r])) ⊆ out(run(Φ[r']))`.
* `Fill.CtxEq`: **`r ≅ r'`**: both have the types, and for every such `Φ` and state,
  `out(run(Φ[r])) = out(run(Φ[r']))`.
* `Fill.ctxLe`: **(P6), with `≤`.**  If `r` and `r'` have the types and `r ≤ r'` at each part of the
  preconditions, then `r ≲ r'`.
* `Fill.ctxEq`: **(P6).**  If `r` and `r'` have the types and `r ≃ r'` at each part of the
  preconditions, then `r ≅ r'`.

Both are (P4) (`Holed.le`) and then (D13) (b) (`Le.out_closed`).  The programs with holes are those of
`Thread/PoolHoles.lean`; `run` is the scheduler, on the tree with its formulas forgotten.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

/-- Neither `out` is a fault, and each outcome of the first is an outcome of the second. -/
def OutLe {α : Type u} (o o' : Option (Set α)) : Prop :=
  ∃ O O', o = some O ∧ o' = some O' ∧ O ⊆ O'

/-- `r ≲ r'` by programs with holes, at the types `ty`: both have the types, and for every program `Φ`
with holes that is safe at the types with a part `(h, ∅)`, and does not stop its thread, from each
state `h · g`: `out(run(Φ[r])) ⊆ out(run(Φ[r']))`.  The names of the fillings, of `h` and of `g` are
known. -/
def Fill.CtxLe (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.Has M sem ty s r ∧ Fill.Has M sem ty s r' ∧
    ∀ (X : Type u) [Nominal 𝔸 X] (Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X)
      (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (h g w : W),
      Holed M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml) → s ⊆ D → supp h ⊆ D →
      supp g ⊆ D → Join h g w →
      OutLe (M.withSched.out (run (St.init (Tree.forget (Φ r)))) w)
        (M.withSched.out (run (St.init (Tree.forget (Φ r')))) w)

/-- **`r ≅ r'`**, equality by programs with holes, at the types `ty`: both have the types, and for
every program `Φ` with holes that is safe at the types with a part `(h, ∅)`, and does not stop its
thread, from each state `h · g`: `out(run(Φ[r])) = out(run(Φ[r']))`. -/
def Fill.CtxEq (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.Has M sem ty s r ∧ Fill.Has M sem ty s r' ∧
    ∀ (X : Type u) [Nominal 𝔸 X] (Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X)
      (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (h g w : W),
      Holed M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml) → s ⊆ D → supp h ⊆ D →
      supp g ⊆ D → Join h g w →
      M.withSched.out (run (St.init (Tree.forget (Φ r)))) w =
        M.withSched.out (run (St.init (Tree.forget (Φ r')))) w

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}

/-- **(P6), with `≤`.**  If `r` and `r'` have the types of the holes and `r k γ ≤ r' k γ` at each part of
the precondition of each hole, then `r ≲ r'` by programs with holes. -/
theorem Fill.ctxLe [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.Has M sem ty sr r) (hr' : Fill.Has M sem ty sr r')
    (hle : Fill.Le M sem ty sr r r') : Fill.CtxLe M sem ty sr r r' :=
  ⟨hr, hr', fun _ _ _ _ _ _ _ _ hΦ hs hh hg hj =>
    Le.out_closed hE hI hW (Holed.le hW hM hE hI hsem hr hr' hle hΦ hs) hh hg hj⟩

/-- **(P6), adequacy.**  If `r` and `r'` have the types of the holes and `r k γ ≃ r' k γ` at each part of
the precondition of each hole, then `r ≅ r'`: no program with holes that is safe at the types tells
them apart. -/
theorem Fill.ctxEq [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.Has M sem ty sr r) (hr' : Fill.Has M sem ty sr r')
    (heq : Fill.Equiv M sem ty sr r r') : Fill.CtxEq M sem ty sr r r' :=
  ⟨hr, hr', fun _ _ _ _ _ _ _ _ hΦ hs hh hg hj =>
    (Equiv.out_closed hE hI hW (Holed.equiv hW hM hE hI hsem hr hr' heq hΦ hs) hh hg hj).1⟩

end Pool

end SSA
