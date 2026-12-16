module

public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs

/-!
# Worker transitions of the relay

These labels and table actions are from Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay

open Nom Pool

/-- An ordinary worker step viewed at its source and destination phases.
Table actions retain both name sets. For reads and writes the relation
keeps the register value and leaves the learned names unconstrained. -/
inductive WEdge {X : Type} (w : Worker) (s : ℤ) :
    Phase → Config X → Finset ℤ → Finset ℤ → Phase → Config X → Prop where
  | take {a : Task} {σ : Config X} {p r p' : PartR} {T' : Tbl ℤ World Formula} :
      σ.pool.val s = some (work w (.take a), p) →
      TAct sem σ.toTbl p (.acquire wire r) T' p' →
      WEdge w s (.take a) σ ∅ (supp r) (.look a)
        ((σ.withTbl T').setThr s (work w (.look a)) p')
  | look {a : Task} {σ : Config X} {p : PartR} {m : Msg} {N : Finset ℤ} :
      σ.pool.val s = some (work w (.look a), p) → p.1 = some ⟨m⟩ →
      WEdge w s (.look a) σ ∅ N (respond w a m) (σ.setThr s (work w (respond w a m)) p)
  | make {x : ℤ} {n : ℕ} {a : Task} {ℓ : ℤ} {σ : Config X}
      {p r p' : PartR} {T' : Tbl ℤ World Formula} :
      σ.pool.val s = some (work w (.make x n a), p) →
      TAct sem σ.toTbl p (.newlock ℓ (.sign w.id x n) r) T' p' →
      WEdge w s (.make x n a) σ {ℓ} {ℓ} (.collect x n a ℓ)
        ((σ.withTbl T').setThr s (work w (.collect x n a ℓ)) p')
  | collect {x : ℤ} {n : ℕ} {a : Task} {ℓ : ℤ} {σ : Config X}
      {p r p' : PartR} {T' : Tbl ℤ World Formula} :
      σ.pool.val s = some (work w (.collect x n a ℓ), p) →
      TAct sem σ.toTbl p (.acquire ℓ r) T' p' →
      WEdge w s (.collect x n a ℓ) σ ∅ (supp r) (.write (.proof ℓ w.id x n) a)
        ((σ.withTbl T').setThr s (work w (.write (.proof ℓ w.id x n) a)) p')
  | write {m : Msg} {a : Task} {σ : Config X} {p : PartR} {old : Msg} {N : Finset ℤ} :
      σ.pool.val s = some (work w (.write m a), p) → p.1 = some ⟨old⟩ →
      WEdge w s (.write m a) σ ∅ N (.give m a)
        (σ.setThr s (work w (.give m a)) (some ⟨m⟩, p.2))
  | give {m : Msg} {a : Task} {σ : Config X} {p r p' : PartR} {T' : Tbl ℤ World Formula} :
      σ.pool.val s = some (work w (.give m a), p) →
      TAct sem σ.toTbl p (.release wire r) T' p' →
      WEdge w s (.give m a) σ ∅ ∅ (.take a)
        ((σ.withTbl T').setThr s (work w (.take a)) p')

end SSA.LocalDivergence.Relay
