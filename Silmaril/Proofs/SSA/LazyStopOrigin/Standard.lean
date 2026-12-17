module

public import Silmaril.SSA.LazyStopOrigin.Defs
public import Silmaril.SSA.KrishnaswamiTokNamed.Std.TokNamed.Thms
import Silmaril.Proofs.SSA.LazyStopOrigin.Slots

/- Independent Silmaril proof (2026-12-17) for the stop restriction in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15 at
   acc83fbe422fbbfd473dd95b4902e70a8811e6bc. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Pool.StopOrigin

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Proofs

private theorem body_runs (φ : Std.Body 𝔸) {p : Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸)}
    (hp : p ∈ φ.sem) : p.2.2.2 = FMap.empty := by
  induction φ generalizing p with
  | emp | pt | hdl | lock =>
    obtain rfl := Set.mem_singleton_iff.mp hp
    rfl
  | ptAny => obtain ⟨_, rfl⟩ := hp; rfl
  | star _ _ ih ih' =>
    obtain ⟨l, r, hl, hr, j⟩ := hp
    have k := (part_join_iff.mp j).2.2.2
    rw [ih hl, ih' hr] at k
    exact join_func k (join_emp _)

theorem formula_runs {φ : Std.Fml 𝔸} {p : Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸)}
    (hp : p ∈ Std.Fml.sem φ) : p.2.2.2 = FMap.empty := by
  exact body_runs φ.body hp

variable {S : ActSig} [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type}
  {M : Machine 𝔸 S (Heap 𝔸)} {E : Env 𝔸 (Heap 𝔸) (Std.Fml 𝔸) X}
  {s s' : Finset 𝔸 × Cfg 𝔸 S (Heap 𝔸) (Std.Fml 𝔸) X × E.Q}

theorem rest_runs (h : (sys M Std.Fml.sem E).Reach s s') :
    s'.2.1.rest.2.2.2 = s.2.1.rest.2.2.2 := by
  induction h with
  | refl => rfl
  | tail _ tr ih =>
    rcases tr with st | ⟨_, mv⟩
    · cases st with
      | mk _ m _ =>
        cases m with
        | stopRest _ _ hp _ j =>
          have k := (part_join_iff.mp j).2.2.2
          rw [formula_runs hp] at k
          exact (join_func k (join_comm (join_emp _))).trans ih
        | base | fork | stop | ret | join | detach | newlock | acquire | release | destroy => exact ih
    · cases mv with | mk _ _ m _ _ => cases m <;> exact ih

theorem entry_keys {D : Finset 𝔸} {T : Tbl 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 (Std.Fml 𝔸) S).R X} {p : Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸)}
    {o : Option (Std.Fml 𝔸)} {q : E.Q} {P : Finset 𝔸}
    (h : (sys M Std.Fml.sem E).Reach (D, Cfg.one T t c p o, q) s')
    (out : s'.2.1.out = FMap.empty) (apart : Disjoint s'.2.1.pool.dom P) :
    Disjoint s'.2.1.tok.dom P ∧ Disjoint s'.2.1.rest.2.2.2.dom P := by
  have ids := token_ids h (by cases o <;> simp [Cfg.one, tokOne])
  rw [out] at ids
  refine ⟨apart.mono_left (by simpa using ids), ?_⟩
  rw [rest_runs h]
  exact Finset.disjoint_empty_left _

end Proofs

end SSA.Pool.StopOrigin
