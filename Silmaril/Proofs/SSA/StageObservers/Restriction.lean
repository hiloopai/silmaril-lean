module

public import Silmaril.SSA.StageObservers.Defs
import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms

/-! Filtering result collection on marked runs of Neel Krishnaswami's pools. -/

public section

universe u

namespace SSA.Pool.StageObservers
open Nom SepAlg
open scoped Pointwise ProdAlg
open StageForward (Full Active)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} {t : 𝔸} {s : Full S E}

namespace Proofs

variable [MulAction (FinPerm 𝔸) E.Q]
  {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- Removing all collections commutes with permutations fixing the reserved names. -/
theorem named_withoutCollection {G : Finset 𝔸} (h : E.Named G) : (withoutCollection E).Named G := by
  refine ⟨h.part, ?_, (fun _ _ _ _ _ _ act => h.known _ _ _ _ _ _ act.1),
    (fun _ _ _ _ _ _ _ sub hs act => h.made _ _ _ _ _ _ _ sub hs act.1),
    (fun _ _ _ _ _ _ act => h.fresh _ _ _ _ _ _ act.1)⟩
  rintro π fix q B N l b q' ⟨act, nc⟩
  refine ⟨h.move π fix _ _ _ _ _ _ act, ?_⟩
  cases l with
  | quiet => exact fun _ _ _ _ w => nomatch w
  | node l => exact fun _ _ _ _ w => nomatch w
  | cont => exact (nc _ _ _ _ rfl).elim

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- On an infinite marked suffix, a valid active principal rules out any pending result. -/
theorem inf_withoutCollection
    (valid : Valid M sem E Q Sp t s) (inf : (sys M sem E).Inf s) (active : Active M sem E t s) :
    (sys M sem (withoutCollection E)).Inf s := by
  let V := sys M sem E
  let U := sys M sem (withoutCollection E)
  let P := fun (r : Full S E) => V.Reach s r ∧ t ∈ r.2.1.pool.dom
  have path : (V.into P).Inf s := inf.into_of (fun v h tail => ⟨h, active v h tail⟩)
  have sim : Sys.Sim (V.into P) U (fun u v => P u ∧ u = v) := by
    refine ⟨fun _ _ _ h hs => ⟨_, h.2 ▸ hs.1, hs.2, rfl⟩, ?_, fun _ _ h bot => h.2 ▸ bot⟩
    rintro u _ b u' ⟨⟨prior, ht⟩, rfl⟩ ⟨edge, later⟩
    have ok := (valid.reach prior).here
    cases edge with
    | mk fits act mv after fresh =>
      refine ⟨b, _, ?_, id, later, rfl⟩
      refine EMove.mk fits ⟨act, ?_⟩ mv after fresh
      rintro i y p tk rfl
      have hit := mv.cont_out
      have eq := (ok.2.out i _ _ hit).1
      subst i
      exact Finset.disjoint_left.mp fits.out ht (FMap.mem_dom_iff.mpr ⟨_, hit⟩)
  exact sim.inf ⟨⟨.refl _, active _ (.refl _) inf⟩, rfl⟩ path

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- Restore the original observer without changing any state of the restricted system. -/
theorem sim_withoutCollection :
    Sys.Sim (sys M sem (withoutCollection E)) (sys M sem E) Eq := by
  refine ⟨fun _ _ _ h hs => ⟨_, h ▸ hs, rfl⟩, ?_, fun _ _ h bot => h ▸ bot⟩
  rintro _ _ b _ rfl hm
  cases hm with
  | mk fits act mv after fresh => exact ⟨b, _, EMove.mk fits act.1 mv after fresh, id, rfl⟩

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- Restore the principal's steps. Observer moves, including their marks, are unchanged. -/
theorem sim_peers : Sys.Sim (peers M sem E t) (sys M sem E) Eq := by
  refine ⟨?_, fun _ _ _ _ e m => ⟨_, _, e ▸ m, id, rfl⟩, fun _ _ e h => e ▸ h⟩
  rintro _ _ _ rfl h
  cases h with
  | mk _ fit step fresh => exact ⟨_, EStep.mk fit step fresh, rfl⟩

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- As long as the ID is reserved, an absent principal cannot reappear.
Pending results are allowed. -/
theorem peers_of_absent (res : t ∈ s.1) (absent : t ∉ s.2.1.pool.dom) (inf : (sys M sem E).Inf s) :
    (peers M sem E t).Inf s := by
  let R := fun (r v : Full S E) => r = v ∧ t ∈ r.1 ∧ t ∉ r.2.1.pool.dom
  have sim : (sys M sem E).Sim (peers M sem E t) R := by
    refine ⟨?_, ?_, fun _ _ h hh => h.1 ▸ hh⟩
    · rintro _ _ _ ⟨rfl, ht, no⟩ edge
      cases edge with
      | mk fit step fresh =>
        refine ⟨_, .mk (fun h => no (h ▸ step.mem_pool)) fit step fresh, rfl,
          Finset.mem_union_left _ (Finset.mem_union_left _ ht), ?_⟩
        intro hit
        rcases Finset.mem_union.mp (step.pool_dom hit) with old | made
        · exact no old
        · exact Finset.disjoint_left.mp fresh made (Finset.mem_union_left _ ht)
    · rintro _ _ _ _ ⟨rfl, ht, no⟩ edge
      refine ⟨_, _, edge, id, rfl, ?_⟩
      cases edge with
      | mk _ _ mv _ _ =>
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ht), mv.pool_eq.symm ▸ no⟩
  exact sim.inf ⟨rfl, res, absent⟩ inf

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- A reserved principal needed on every marked suffix must remain active there. -/
theorem active_of_needed (res : t ∈ s.1) (needed : NeedsPrincipal M sem E t s) :
    Active M sem E t s := by
  intro v path tail
  by_contra absent
  exact needed v path (peers_of_absent (reach_names path res) absent tail)

end Proofs
end SSA.Pool.StageObservers
