module

public import Silmaril.SSA.LazyStopOrigin.Thms
public import Silmaril.SSA.KrishnaswamiTokNamed.Std.TokNamed.Thms
import Silmaril.Proofs.SSA.LazyStopOrigin.Standard

/- Independent Silmaril proof (2026-12-17) for the stop restriction in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15 at
   acc83fbe422fbbfd473dd95b4902e70a8811e6bc. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Pool.StopOrigin

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A part satisfying a standard SC formula has no run tokens. -/
theorem formula_runs {φ : Std.Fml 𝔸} {p : Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸)}
    (hp : p ∈ Std.Fml.sem φ) : p.2.2.2 = FMap.empty :=
  Proofs.formula_runs hp

variable {S : ActSig} [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type}
  {M : Machine 𝔸 S (Heap 𝔸)} {E : Env 𝔸 (Heap 𝔸) (Std.Fml 𝔸) X}
  {s s' : Finset 𝔸 × Cfg 𝔸 S (Heap 𝔸) (Std.Fml 𝔸) X × E.Q}

/-- Every finite run with standard formulas preserves the exact run-token map
of the rest slot, even if that slot was initially nonempty. -/
theorem rest_runs (h : (sys M Std.Fml.sem E).Reach s s') :
    s'.2.1.rest.2.2.2 = s.2.1.rest.2.2.2 :=
  Proofs.rest_runs h

/-- For a reachable pool with no pending result, live-ID separation from a
set of private names suffices for both run-token exclusions of the initial backward relation. -/
theorem entry_keys {D : Finset 𝔸} {T : Tbl 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 (Std.Fml 𝔸) S).R X} {p : Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸)}
    {o : Option (Std.Fml 𝔸)} {q : E.Q} {P : Finset 𝔸}
    (h : (sys M Std.Fml.sem E).Reach (D, Cfg.one T t c p o, q) s')
    (out : s'.2.1.out = FMap.empty) (apart : Disjoint s'.2.1.pool.dom P) :
    Disjoint s'.2.1.tok.dom P ∧ Disjoint s'.2.1.rest.2.2.2.dom P :=
  Proofs.entry_keys h out apart

end SSA.Pool.StopOrigin
