module

public import Silmaril.SSA.TypedCompleteness.Reserve.Defs
import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Prepare

/-!
# Reserving cells in Neel Krishnaswami's sequential SSA

New proofs for *ssa-v2*, `notes/lab-assertions.md` §6.4.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.TypedCompleteness.Reserve

open Ref SSA.Std HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty}
  {r s : RTm (model N) Γ (.arr A) .reg} {P : Assn (model N) Γ} {d n e m : ℕ}

/-- A prepared term is still a direct real heap block. -/
theorem Prepared.block (h : Prepared A n r) : ∃ d, Block A d n r :=
  Proofs.block h

/-- Renaming, including exchange, preserves the number of reservations. -/
theorem Prepared.rename (h : Prepared A n r) (ρ : Ren Γ Δ) : Prepared A n (r.ren ρ) :=
  Proofs.rename h ρ

/-- Compose a universal-post equation with a continuation. Only the
left composite must be checked for safety on the owned heaps. -/
theorem plug {k : RTm (model N) (A :: Γ) (.arr B) .reg} {i j : ℕ}
    (hr : Block A d n r) (hs : Block A e m s) (hk : Block B i j k) (hp : Exact P)
    (eq : Der (specs N) (effects N) (.eqReg (.arr A .top .one) r s P))
    (ok : ∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults ((RTm.slet (.lam k) r).den γ) w) :
    Der (specs N) (effects N) (.eqReg (.arr B .top .one) (.slet (.lam k) r) (.slet (.lam k) s) P) :=
  Proofs.plug hr hs hk hp eq ok

/-- Move a reservation before any heap action. The action may itself
allocate. The continuation can use both returned values. -/
theorem commute {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f))
    {t : RTm (model N) (.base .loc :: sig.etrg f :: Γ) (.arr A) .reg}
    (ht : Block A d n t) (hf : f ≠ .ch) (hp : Exact P)
    (ok : ∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults ((RTm.op (I := model N) f v (.op SEOp.alloc zero t)).den γ) w) :
    Der (specs N) (effects N) (.eqReg (.arr A .top .one)
      (.op f v (.op .alloc zero t)) (.op .alloc zero (.op f v.wk (t.ren Ren.swap))) P) :=
  Proofs.commute v ht hf hp ok

/-- One direct block and one unextended derivation work across all
admitted environments. Bare safety suffices at the universal post. -/
theorem prepare (hr : Block A d n r) (hp : Exact P)
    (ok : ∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults (r.den γ) w) :
    ∃ t, Prepared A n t ∧ Der (specs N) (effects N) (.eqReg (.arr A .top .one) r t P) :=
  Proofs.prepare hr hp ok

/-- Any large enough number of cells can be reserved. Keep the actual
contract, even for assertions sensitive to freshness. -/
theorem normalize (hr : Block A d n r) {k : ℕ} (hn : n ≤ k) (hp : Exact P)
    {L : LTyR (model N) Γ (.arr A)} (ok : TypReg L r P) :
    ∃ t, Prepared A k t ∧ Der (specs N) (effects N) (.eqReg L r t P) :=
  Proofs.normalize hr hn hp ok

end SSA.TypedCompleteness.Reserve
