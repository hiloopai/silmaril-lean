module

public import Silmaril.SSA.RunEffects.DetSeq.Path.Thms
public import Silmaril.SSA.RunEffects.CommonExit.Thms
import Silmaril.Proofs.SSA.RunEffects.DetSeq.Bind

/-!
# Determinacy of sequencing on replayable machines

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
/-- If the upper base tree terminates, determinacy at one fresh exit
suffices for the continuation. Its reservation may be arbitrary. -/
theorem bind_of_fresh_exit
    (h0 : ∀ a w, M.step a w ≠ some ∅) (replay : Replayable M)
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1}) (le : LeRet M sem D c b.thrF p)
    (hd : FunSupports (↑D : Set A) d) (hp : supp p ⊆ D)
    {B K : Finset A} {z : Z} {w : W}
    (ex : M.Exits b p.1 B z w) (sep : Disjoint B D)
    (next : Pool.DetR M sem K (d z) (w, p.2))
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p) :
    Pool.DetR M sem D (c.bind d) p :=
  Proofs.bind_of_fresh_exit hw hm he hi hs h0 replay hb det le hd hp ex sep next hv

include hw hm he hi hs in
/-- Deterministic sequencing for a replayable machine. The final reply need not retain private
names. -/
theorem bind_replayable
    (h0 : ∀ a w, M.step a w ≠ some ∅) (replay : Replayable M)
    {Mid : Finset A → Set (Z × Part A W F)}
    (hd : FunSupports (↑D : Set A) d) (hp : supp p ⊆ D)
    (hc : ValidRuns M sem Mid (fun _ => ∅) D c p) (hu : Pool.DetR M sem D c p)
    (next : ∀ K z r, D ⊆ K → supp z ⊆ K → supp r ⊆ K → (z, r) ∈ Mid K →
      Pool.DetR M sem K (d z) r)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p) :
    Pool.DetR M sem D (c.bind d) p :=
  Proofs.bind_replayable hw hm he hi hs h0 replay hd hp hc hu next hv

end SSA.RunEffects.DetSeq
