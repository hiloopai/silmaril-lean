module

public import Silmaril.SSA.AtomicVisibility.Accounting.Defs
public import Silmaril.SSA.MixedSafety.Stage.Defs

/-! Mixed pools whose extra clauses strengthen Neel Krishnaswami's atomic
protocols. The physical machine and reserve are unchanged. -/

@[expose] public section

namespace SSA.AtomicVisibility.Mixed

open Nom SepAlg RAV RAV.Atomic Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {A F L X I : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A L]
  (sem : RSem A (CMem A F) L) (app : F → Val A → L) (E : XFam A (Atomic.asig A) (CMem A F) L)

/-- Keep the ordinary kinds ordinary and strengthen protocol clauses
pointwise, with the *same* continuation at each reply. -/
structure Restricts : Prop where
  ordinary : ∀ k, E k = none → Protocols.atFam sem app k = none
  extra : ∀ k C, E k = some C → ∃ H, Protocols.atFam sem app k = some H ∧
    ∀ v D V p K, C.holds v D V p K → H.holds v D V p K

variable {sem app E}

/-- An atomic protocol world with stronger local safety tests. -/
noncomputable def Restricts.extension (r : Restricts sem app E) : WExt (besideC A F) E where
  Inv := AtInv sem app
  base hk := (Protocols.atExt sem app).base (r.ordinary _ hk)
  extra hk := by
    obtain ⟨H, he, impl⟩ := r.extra _ _ hk
    exact fun h j s n v a c => (Protocols.atExt sem app).extra he h j s n v a (impl _ _ _ _ _ c)

variable (El : I → Type) [∀ i, Nominal A (El i)]

/-- Ghost kinds use the original framed step on the physical heap. -/
noncomputable abbrev Restricts.world (r : Restricts sem app E) :=
  Silmaril.SSA.MixedSafety.world El (physical F) (auxiliary A F) state_w1 r.extension

variable {El} [Nominal A X]

/-- Safety and publication coverage for one and the same ownership split. -/
def Fits (r : Restricts sem app E) (Q : RPostQ A (CMem A F) L X)
    (Sp : RPostS A (CMem A F) L) (g : APart A F L)
    (w : Accounting.Assignment A F L X (signature A F El)) : Prop :=
  Good (stageBeside A F El) sem (r.world El) Q Sp g w.known w.cfg.1 w.cfg.2 w.mem w.data w.whole ∧
    w.reserve.Valid sem app w.data.x w.whole.1 ∧ Covered w.cfg.1 w.cfg.2 w.data w.reserve

/-- Fresh physical step with its compatible world choices. -/
def Linked (r : Restricts sem app E) (Q : RPostQ A (CMem A F) L X)
    (Sp : RPostS A (CMem A F) L) (g : APart A F L)
    (w : Accounting.Assignment A F L X (signature A F El)) (B : Finset A)
    (u : Accounting.Assignment A F L X (signature A F El)) : Prop :=
  RPoolStep (pool A F El) w.cfg w.mem B u.cfg u.mem ∧ Disjoint B w.known ∧ w.known ⊆ u.known ∧
    Transport w.cfg.1 w.cfg.2 w.data w.reserve u.cfg.1 u.cfg.2 u.data u.reserve ∧ Fits r Q Sp g u

end SSA.AtomicVisibility.Mixed
