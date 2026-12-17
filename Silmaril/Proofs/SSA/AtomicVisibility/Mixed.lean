module

public import Silmaril.SSA.AtomicVisibility.Mixed.Defs
public import Silmaril.SSA.MixedSafety.Stage.Thms
public import Silmaril.Proofs.SSA.AtomicVisibility.Runs

/-! Adapt the mixed scheduler case of the visibility proof to a restriction
of Neel Krishnaswami's extra clauses. The joins are taken from the stronger
safety proof so the successor retains both safety and publication coverage. -/

public section

namespace SSA.AtomicVisibility.Mixed.Proofs

open Nom SepAlg RAV RAV.Atomic Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {A F L X I : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A L]
  [Nominal A X] {El : I → Type} [∀ i, Nominal A (El i)]
  {sem : RSem A (CMem A F) L} {app : F → Val A → L} {E : XFam A (Atomic.asig A) (CMem A F) L}
  {r : Restricts sem app E} {Q : RPostQ A (CMem A F) L X} {Sp : RPostS A (CMem A F) L}
  {g : APart A F L} {w : Accounting.Assignment A F L X (signature A F El)}
  {cfg' : St A (signature A F El) X × Views A} {m' : Mem A} {B : Finset A}

open SSA.AtomicVisibility.Proofs

private theorem successor (hQ : ∀ s t, s ⊆ t → Q s ⊆ Q t) (hSp : ∀ s t, s ⊆ t → Sp s ⊆ Sp t)
    {D : Finset A} {cfg : St A (signature A F El) X × Views A} {m : Mem A}
    {d : WData A (signature A F El) (CMem A F) L X} {z : APart A F L} {a : Reserve A F L}
    (h : Good (stageBeside A F El) sem (r.world El) Q Sp g D cfg.1 cfg.2 m d z)
    (valid : a.Valid sem app d.x z.1) (hs : RPoolStep (pool A F El) cfg m B cfg' m')
    (fresh : Disjoint B D) :
    Successor (r.world El) sem app Q Sp g z D cfg.1 cfg.2 d a cfg'.1 cfg'.2 m' := by
  cases hs with
  | @base σ vs i k v κ m m' B b V' ht ha _ _ =>
    rcases k with k | γ
    · have raw : (Atomic.mach A).ActStep ⟨k, (v, vs.view i)⟩ m B (b, V') m' := ha
      refine step_base hQ hSp h valid ht ha fresh (fun _ => rfl) rfl
        (Atomic.view_le _ _ _ _ _ _ _ _ raw) ?_ ?_ ?_
      · exact fun hk => Accounting.Proofs.ordinary (r.ordinary k (Option.map_eq_none_iff.1 hk)) raw
      · intro zm' hs
        exact (ActStep.ofC (a := ⟨k, (v, vs.view i)⟩) hs).1
      · intro C G Gx K hk j k' hV hv hc
        obtain ⟨c, ec, rfl⟩ := Option.map_eq_some_iff.1 hk
        obtain ⟨H, he, impl⟩ := r.extra k c ec
        rw [← h.mem] at raw
        exact extra he valid j k' h.zD hV hv (impl _ _ _ _ _ hc) _ _ _ _ raw fresh
    · obtain ⟨_, ev, em, _⟩ := (ghost_step El _ _ _ state_w1).1 ha
      refine step_base hQ hSp h valid ht ha fresh (fun _ => rfl) rfl (le_of_eq ev.symm)
        (fun _ => em ▸ Finset.subset_union_left) ?_ ?_
      · intro zm' hs
        exact congrArg Prod.snd ((ghost_step El _ _ _ state_w1).1 hs).2.2.1
      · intro C G Gx K hk
        cases hk
  | fork ht _ _ _ => exact step_fork hQ hSp h valid ht (Finset.disjoint_singleton_left.1 fresh)
  | join ht hr => exact step_join hQ hSp h valid ht hr
  | detach ht hr => exact step_detach hQ hSp h valid ht hr
  | newlock ht _ _ _ => exact step_newlock hQ hSp h valid ht (Finset.disjoint_singleton_left.1 fresh)
  | acquire ht hl => exact step_acquire hQ hSp h valid ht hl
  | release ht hl => exact step_release hQ hSp h valid ht hl
  | destroy ht hl => exact step_destroy hQ hSp h valid ht hl

theorem step (hQ : ∀ s t, s ⊆ t → Q s ⊆ Q t) (hSp : ∀ s t, s ⊆ t → Sp s ⊆ Sp t)
    (fit : Mixed.Fits r Q Sp g w) (hs : RPoolStep (pool A F El) w.cfg w.mem B cfg' m')
    (fresh : Disjoint B w.known) :
    ∃ u, Linked r Q Sp g w B u ∧ u.cfg = cfg' ∧ u.mem = m' := by
  obtain ⟨D', d', z', a', inc, good, valid, _, _, move⟩ := successor hQ hSp fit.1 fit.2.1 hs fresh
  exact ⟨⟨cfg', m', D', d', z', a'⟩, ⟨hs, fresh, inc, move, good, valid, transport fit.2.2 move⟩,
    rfl, rfl⟩

theorem reaches (hQ : ∀ s t, s ⊆ t → Q s ⊆ Q t) (hSp : ∀ s t, s ⊆ t → Sp s ⊆ Sp t)
    (fit : Mixed.Fits r Q Sp g w) (run : RPoolReaches (pool A F El) w.cfg w.mem cfg' m') :
    ∃ (π : FinPerm A) (B : Finset A) (u : Accounting.Assignment A F L X (signature A F El)),
      Machine.Chain (Linked r Q Sp g) w B u ∧ u.cfg = π • cfg' ∧ u.mem = π • m' := by
  refine fresh_chain (pool_equivariant El) Accounting.Assignment.cfg Accounting.Assignment.mem
    Accounting.Assignment.known (Mixed.Fits r Q Sp g) (Linked r Q Sp g) ?_ fit run
  intro v B c' n fv hs hd
  obtain ⟨u, link, ec, em⟩ := step hQ hSp fv hs hd
  exact ⟨u, link, link.2.2.2.2, ec, em⟩

end SSA.AtomicVisibility.Mixed.Proofs
