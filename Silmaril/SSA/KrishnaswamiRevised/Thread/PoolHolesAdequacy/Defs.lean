module

public import Silmaril.SSA.Krishnaswami.Thread.PoolHolesAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolAdequacy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolHolesAdequacy.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

/-- `r ≲ r'` by programs with holes, at the types `ty`: both have the types, and for every program `Φ`
with holes that is safe at the types with a part `(h, ∅)`, and does not stop its thread, from each
state `h · g`: `out(run(Φ[r])) ⊆ out(run(Φ[r']))`.  The names of the fillings, of `h` and of `g` are
known. -/
def Fill.CtxLeRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.HasRev M sem ty s r ∧ Fill.HasRev M sem ty s r' ∧
    ∀ (X : Type u) [Nominal 𝔸 X] (Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X)
      (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (h g w : W),
      HoledRev M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml) → s ⊆ D → supp h ⊆ D →
      supp g ⊆ D → Join h g w →
      OutLe (M.withSched.out (run (St.init (Tree.forget (Φ r)))) w)
        (M.withSched.out (run (St.init (Tree.forget (Φ r')))) w)

/-- **`r ≅ r'`**, equality by programs with holes, at the types `ty`: both have the types, and for
every program `Φ` with holes that is safe at the types with a part `(h, ∅)`, and does not stop its
thread, from each state `h · g`: `out(run(Φ[r])) = out(run(Φ[r']))`. -/
def Fill.CtxEqRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.HasRev M sem ty s r ∧ Fill.HasRev M sem ty s r' ∧
    ∀ (X : Type u) [Nominal 𝔸 X] (Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X)
      (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (h g w : W),
      HoledRev M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml) → s ⊆ D → supp h ⊆ D →
      supp g ⊆ D → Join h g w →
      M.withSched.out (run (St.init (Tree.forget (Φ r)))) w =
        M.withSched.out (run (St.init (Tree.forget (Φ r')))) w

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}

/-- **(P6), with `≤`.**  If `r` and `r'` have the types of the holes and `r k γ ≤ r' k γ` at each part of
the precondition of each hole, then `r ≲ r'` by programs with holes. -/
theorem Fill.ctxLeRev [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (hle : Fill.LeRev M sem ty sr r r') : Fill.CtxLeRev M sem ty sr r r' :=
  ⟨hr, hr', fun _ _ _ _ _ _ _ _ hΦ hs hh hg hj =>
    LeRev.out_closed hE hI hW (HoledRev.le hW hM hE hI hsem hr hr' hle hΦ hs) hh hg hj⟩

/-- **(P6), adequacy.**  If `r` and `r'` have the types of the holes and `r k γ ≃ r' k γ` at each part of
the precondition of each hole, then `r ≅ r'`: no program with holes that is safe at the types tells
them apart. -/
theorem Fill.ctxEqRev [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (heq : Fill.EquivRev M sem ty sr r r') : Fill.CtxEqRev M sem ty sr r r' :=
  ⟨hr, hr', fun _ _ _ _ _ _ _ _ hΦ hs hh hg hj =>
    (EquivRev.out_closed hE hI hW (HoledRev.equiv hW hM hE hI hsem hr hr' heq hΦ hs) hh hg hj).1⟩

end Pool

end SSA
