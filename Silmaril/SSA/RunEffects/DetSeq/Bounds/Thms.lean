module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolLeRCongRuns.Thms
public import Silmaril.SSA.RunEffects.Determinacy.Thms
public import Silmaril.SSA.RunInvariance.Segment.Thms

import Silmaril.Proofs.SSA.RunEffects.DetSeq.Bounds

/-!
# From pool bounds to concrete exits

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

include hw hm hs in
/-- The lift of the supported base witness is valid for unrestricted returns. -/
theorem valid_base (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1}) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF b) p :=
  Proofs.valid_base hw hm hs hb det

include hw hm he hi hs in
/-- Lower the prefix of a deterministic composite. Only the lower composite needs a separate
validity premise. -/
theorem bind_lower {u : Tree (thrSigF A F S).R Z}
    (le : LeRet M sem D c u p) (hd : FunSupports (↑D : Set A) d)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p)
    (hu : Pool.DetR M sem D (u.bind d) p) :
    Pool.DetR M sem D (c.bind d) p :=
  Proofs.bind_lower hw hm he hi hs le hd hv hu

include hw hm he hi hs in
/-- One supported family of base witnesses suffices at the segment exits of the prefix. -/
theorem bind_uniform
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1})
    (hd : FunSupports (↑D : Set A) d) (hk : FunSupports (↑D : Set A) k)
    (next : ∀ K z w, M.SegEnd D b p.1 K z w → M.Det (k z) {w} ∧
      LeRet M sem K (d z) (Tree.thrF (k z)) (w, p.2)) :
    Pool.DetR M sem D (b.thrF.bind d) p :=
  Proofs.bind_uniform hw hm he hi hs hb det hd hk next

include hw hm hi hs in
/-- With I0 and a fitting start, a terminating upper witness has a fresh exit in the lower
post. The post need not be monotone. -/
theorem admitted_exit
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    {Mid : Finset A → Set (Z × Part A W F)} (start : HasStart S Z sem D p)
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1}) (le : LeRet M sem D c (Tree.thrF b) p)
    (valid : ValidRuns M sem Mid (fun _ => ∅) D c p) (hex : ∃ B z w, M.Exits b p.1 B z w) :
    ∃ K B z w, D ⊆ K ∧ Disjoint B D ∧ M.Exits b p.1 B z w ∧
      (z, (w, p.2)) ∈ Mid K ∧ supp z ⊆ K ∧ supp (w, p.2) ⊆ K :=
  Proofs.admitted_exit hw hm hi hs h0 start hb det le valid hex

include hw hm in
omit [Nominal A F] in
/-- A segment end has a presentation whose private names avoid the initial reservation. -/
theorem fresh_exit {K : Finset A} {z : Z} {w : W} (hb : Supports (↑D : Set A) b)
    (safe : ¬ M.Faults b p.1) (e : M.SegEnd D b p.1 K z w) :
    ∃ B, Disjoint B D ∧ M.Exits b p.1 B z w :=
  Proofs.fresh_exit hw hm hb safe e

omit [Infinite A] [DecidableEq A] in
/-- Choose a supported family from one representative. Its stabilizer must fix the chosen
value. -/
theorem extend_orbit {P V : Type u} [MulAction (FinPerm A) P] [MulAction (FinPerm A) V]
    (z : P) (v fallback : V) (defaultFixed : Supports (↑D : Set A) fallback)
    (fixed : ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → π • z = z → π • v = v) :
    ∃ k : P → V, FunSupports (↑D : Set A) k ∧ k z = v :=
  Proofs.extend_orbit z v fallback defaultFixed fixed

include hw hm he hi hs in
/-- If the base witness has no exit, the continuation needs no determinacy premise. -/
theorem bind_no_exit
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1}) (le : LeRet M sem D c (Tree.thrF b) p)
    (hd : FunSupports (↑D : Set A) d) (none : ¬ ∃ B z w, M.Exits b p.1 B z w)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p) :
    Pool.DetR M sem D (c.bind d) p :=
  Proofs.bind_no_exit hw hm he hi hs hb det le hd none hv

end SSA.RunEffects.DetSeq
