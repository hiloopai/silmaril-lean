module

public import Silmaril.SSA.RunEffects.DetSeq.Defs
public import Silmaril.SSA.RunEffects.DetSeq.Bounds.Thms
public import Silmaril.SSA.RunEffects.Equivariance.Thms
import Silmaril.Proofs.SSA.RunEffects.DetSeq.Path

/-!
# Replay one terminating path at a time

Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2* effect clause
at `d3fc7e26a9140566dfc09284fab29b798806d60e`,
`notes/concurrent/invariant-safety.md` §§7.3 and 7.10.
See `docs/ssa/ssa-v2/deterministic-sequencing.md`.
-/

public section
namespace SSA.RunEffects.DetSeq

universe u
open Nom Pool Refinement
open scoped Pointwise ProdAlg

variable {A F W Z Y : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Z] [Nominal A Y]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A} {p : Part A W F}
  {c : Tree (thrSigF A F S).R Z} {b : Tree S.R Z}
  {d : Z → Tree (thrSigF A F S).R Y} {k : Z → Tree S.R Y}

variable (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hw hm he hi hs in
/-- One fresh exit suffices if its reply exposes the names of the final state and is rigid
outside the reservation. -/
theorem bind_one
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1})
    (hd : FunSupports (↑D : Set A) d) (hp : supp p ⊆ D)
    {B K : Finset A} {z : Z} {w : W} (exit : M.Exits b p.1 B z w) (fresh : Disjoint B D)
    (exposes : supp w ⊆ D ∪ supp z)
    (rigid : ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → π • z = z → ∀ a ∈ supp z, π a = a)
    (next : Pool.DetR M sem K (d z) (w, p.2)) :
    Pool.DetR M sem D (b.thrF.bind d) p :=
  Proofs.bind_one hw hm he hi hs hb det hd hp exit fresh exposes rigid next

include hw hm he hi hs in
/-- Deterministic sequencing with no replayability law when the post exposes fresh names in a
rigid reply. -/
theorem bind_exposed
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    {Mid : Finset A → Set (Z × Part A W F)}
    (hd : FunSupports (↑D : Set A) d) (hp : supp p ⊆ D)
    (hc : ValidRuns M sem Mid (fun _ => ∅) D c p) (hu : Pool.DetR M sem D c p)
    (next : ∀ K z r, D ⊆ K → supp z ⊆ K → supp r ⊆ K → (z, r) ∈ Mid K →
      Pool.DetR M sem K (d z) r)
    (exposes : ∀ K z w, D ⊆ K → (z, (w, p.2)) ∈ Mid K → supp w ⊆ D ∪ supp z)
    (rigid : ∀ K z w, D ⊆ K → (z, (w, p.2)) ∈ Mid K →
      ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → π • z = z → ∀ a ∈ supp z, π a = a)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p) :
    Pool.DetR M sem D (c.bind d) p :=
  Proofs.bind_exposed hw hm he hi hs h0 hd hp hc hu next exposes rigid hv

include hw hm he hi hs in
/-- Replay a chosen path with a deterministic base program, preserving the exact binders,
return and state. Its composite with the continuation is deterministic too. -/
theorem synthesize (replay : Replayable M)
    {J B K : Finset A} {t : Tree S.R Z} {z : Z} {w v : W} {τ : Tok A F}
    (run : M.ExitsAv J t w B z v) (small : D ⊆ J)
    (suppT : Supports (↑D : Set A) t) (hp : supp (w, τ) ⊆ D)
    (hd : FunSupports (↑D : Set A) d) (next : Pool.DetR M sem K (d z) (v, τ)) :
    ∃ u : Tree S.R Z, Supports (↑D : Set A) u ∧ M.Det u {w} ∧ M.Exits u w B z v ∧
      Pool.DetR M sem D (u.thrF.bind d) (w, τ) :=
  Proofs.synthesize hw hm he hi hs replay run small suppT hp hd next

end SSA.RunEffects.DetSeq
