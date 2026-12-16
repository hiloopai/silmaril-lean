module

public import Silmaril.SSA.BasePreservation.GhostKeyTransfer.Defs
import Silmaril.Proofs.SSA.BasePreservation.GhostKeyTransfer.Donors

/-! # Reserve heap keys through both modes and both effect transfers

New proofs for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA` and
`docs/projects/compilers/ssa-v2/comparisons/ghost-key-transfer.md`.
-/

public section
namespace SSA.BasePreservation.GhostKeyTransfer
open Ref SSA.Std BaseStructure Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy} {A : sig.Ty}
  {G : Assn (model N) Δ} {H P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
  {Q : Assn (model N) (A :: Addr :: Γ)} {j : Site.J N} {b : Rule} {X : Site.J N → Prop}

theorem reservation (σ : Subst Γ Δ) : Reservation (vacant (N := N) σ) :=
  Proofs.reservation σ

theorem Reservation.lift (g : Reservation G) (h : Lift G H) : Reservation H :=
  Proofs.lift g h

/-! ## Hypothetical markers in the original totality premises -/

/-- Some footprint avoids every reserved key, even when the ambient heap owns some of them. -/
theorem Reservation.avail (g : Reservation H) (a : U.Avail) : (U.and H.wk).Avail :=
  Proofs.avail g a

/-- Preserve the chosen fresh name. The marker heap stores only numbers. -/
theorem Reservation.availNu (g : Reservation H) (a : Q.AvailNu) : (Q.and H.wk.wk).AvailNu :=
  Proofs.availNu g a

/-- When the released footprint avoids the keys, some compatible replacement also avoids them. -/
theorem Reservation.room (g : Reservation H) (a : P.Room U) : (P.and H).Room (U.and H.wk) :=
  Proofs.room g a

theorem Reservation.fixed (g : Reservation H) (a : AllocationKeys.FixedKeys P) : Agrees H P :=
  Proofs.fixed g a

/-- Agreement upgrades one safe choice to safety of all choices in the typing premise. -/
theorem Uniform.keeps (ok : Uniform G b j) (g : Reservation G)
    (hs : Step (specs N) (HeapTypicality.effects N) X b j) : Keeps G b j :=
  Proofs.uniform g hs ok

theorem Checked.step (hs : Step (specs N) (HeapTypicality.effects N) (Checked G) b j)
    (ok : Keeps G b j) : Checked G j :=
  .infer ok hs (fun _ a => a)

/-- At every inference except a ghost introduction the last argument is `trivial`. -/
theorem Checked.uniform (g : Reservation G) (hs : Step (specs N) (HeapTypicality.effects N) (Checked G) b j)
    (ok : Uniform G b j) : Checked G j :=
  Checked.step hs (ok.keeps g hs)

theorem Checked.der (d : Checked G j) : Proven j :=
  Proofs.derive d

/-! ## Transfer every effect flag, including across partial premises -/

variable {m : Mode} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
  {r : RTm (model N) Γ l .reg} {t : RTm (model N) Γ l (.lab k)} {ε δ : Fx}

/-- Preserve mode and grade while reserving keys at entry and all exits. -/
theorem region (g : Reservation G) (h : Lift G H) (d : Checked G (.reg m L r P ε)) :
    Proven (.reg m (L.and H) r (P.and H) ε) :=
  Proofs.region g h d

/-- Includes partial fix and well-founded total fix. All label effects are unchanged. -/
theorem label (g : Reservation G) (h : Lift G H) (d : Checked G (.lab m L t M)) :
    Proven (.lab m (L.and H) t (M.and H)) :=
  Proofs.label g h d

variable {R : Assn (model N) Δ} {v : RTm (model N) Δ (.arr A) .reg} (σ : Subst Γ Δ)

/-- Tighten the fresh witness on any subdomain. No result visibility or uniqueness premise. -/
theorem retype (hp : Footprints.Owned P) (hq : AllocationKeys.Allocated P Q) (h : R.Entails (P.substS σ))
    (d : Checked (vacant σ) (.reg m (.arr A ((freshExit Q).substS σ.lift) .one) v R ε)) :
    Proven (.reg m (.arr A (freshExit (Q.substS σ.lift.lift)) .one) v R ε) :=
  Proofs.retype σ hp hq h d

/-- Keep the original exhale even on a smaller input. -/
theorem comparison (hp : HeapTypicality.Exact P) (hq : NoChoice Q) (key : AllocationKeys.Allocated P Q)
    (h : R.Entails (P.substS σ)) (nb : ε.nb)
    (d : Checked (vacant σ) (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) v R ε)) :
    Proven (.eqReg (.arr A .top .one) v (RTm.specTm (P.substS σ) (Q.substS σ.lift.lift)) R) :=
  Proofs.comparison σ hp hq key h nb d

variable {p : Parameters.Code N Γ} {u : RTm (model N) Δ (.arr p.A) .reg} {K : LTyR (model N) Δ (.arr p.A)}

/-- Only the partial effect donor needs the key test if there is a total proof
at the new exit. The comparison to the donor can be at unrelated exits. -/
theorem donor (hq : AllocationKeys.Allocated p.P p.Q) (nb : ε.nb)
    (d : Proven (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) (p.c.subst σ) (p.P.substS σ) δ))
    (e : Proven (.eqReg K (p.c.subst σ) u (p.P.substS σ)))
    (a : Checked (vacant σ) (.reg .part (.arr p.A ((freshExit p.Q).substS σ.lift) .one) u (p.P.substS σ) ε)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.donor σ hq nb d e a

/-- Solve the one-location trial even if the witness is never returned. -/
theorem trial (hq : AllocationKeys.Allocated p.P p.Q)
    (d : Checked (vacant (Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr)))) (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  Proofs.trial hq d

theorem isolated (hq : ∀ γ, (p.P.sat γ).Nonempty → IsolatedCell.Hidden p.Q γ)
    (d : Checked (vacant (Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr)))) (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  trial (AllocationKeys.allocated hq) d

/-! ## Use arbitrary derivations with code tests only -/

theorem Fixed.subst {donating : Bool} {i : sig.CTy} {r : RTm (model N) Γ l i}
    (h : Fixed donating r) (τ : Subst Γ Δ) : Fixed donating (r.subst τ) :=
  Proofs.substitute h τ

/-- A staged observation imposes no footprint condition. -/
theorem Fixed.bind {donating : Bool} {r : RTm (model N) (A :: Γ) l .reg}
    (c : Fixed donating r) (V : Assn (model N) (A :: Γ)) : Fixed donating (StagedObservation.bind V r) :=
  ⟨c, .inl (.exit (.var .z))⟩

/-- Keep totality. Paired inhales may acquire cells. -/
theorem receiver (g : Reservation G) (c : Fixed false r) (d : Proven (.reg .tot L r P ε)) :
    Checked G (.reg .tot (L.set .one) r P Fx.none) :=
  Proofs.receiver g c d

/-- Construct nonblocking even from a partial proof at an unconstrained grade. -/
theorem provider (g : Reservation G) (c : Fixed true r) (d : Proven (.reg m L r P ε)) :
    Checked G (.reg m (L.set .one) r P Fx.nbOnly) :=
  Proofs.provider g c d

/-- Build a nonblocking certificate from the total receiver and an ordinary equation.
No proof restrictions on either premise. -/
theorem fixed_pair {s : RTm (model N) Γ l .reg} (g : Reservation G) (c : Fixed false r) (a : Fixed true s)
    (d : Proven (.reg .tot L r P ε)) (e : Proven (.eqReg L r s P)) :
    Checked G (.reg .tot (L.set .one) r P Fx.nbOnly) :=
  Proofs.fixed_pair g c a d e

/-- An equivalent donor need have neither a total typing nor a previously proved effect.
The equation uses the ordinary exit at the added address. -/
theorem fixed_trial {s : RTm (model N) (Addr :: Γ) (.arr p.A) .reg} (key : AllocationKeys.Allocated p.P p.Q)
    (c : Fixed false p.c) (a : Fixed true s)
    (d : Proven (.reg .tot ((LTyR.arr p.A (freshExit p.Q) .one).wk (A := Addr)) p.c.wk (p.P.wk.and .fresh) ε))
    (e : Proven (.eqReg ((LTyR.arr p.A (freshExit p.Q) .one).wk (A := Addr)) p.c.wk s (p.P.wk.and .fresh))) :
    Proven (ProducerTest.fresh p) :=
  Proofs.fixed_trial key c a d e

/-- Arbitrary substitution. The receiver can also use varying domains confined to names in scope.
Use `ProducerTest.call` to keep the caller's continuation, frame and exit. -/
theorem fixed_equation (key : AllocationKeys.Allocated p.P p.Q)
    (c : Fixed false p.c ∨ ProtectedNames.Check false p.c) (a : Fixed true u)
    (d : Proven (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) (p.P.substS σ) ε))
    (e : Proven (.eqReg (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) u (p.P.substS σ))) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.fixed_equation σ key c a d e

/-- Stage both sides up to allocation. Later typing may require `opFresh`,
even inside a loop. Keep the original terms in the conclusion. -/
theorem staged_trial {s : RTm (model N) (Addr :: Γ) (.arr p.A) .reg} (key : AllocationKeys.Allocated p.P p.Q)
    (c : Fixed false (StagedObservation.stage false p.c)) (a : Fixed true (StagedObservation.stage false s))
    (d : Proven (.reg .tot ((LTyR.arr p.A (freshExit p.Q) .one).wk (A := Addr)) p.c.wk (p.P.wk.and .fresh) ε))
    (e : Proven (.eqReg ((LTyR.arr p.A (freshExit p.Q) .one).wk (A := Addr)) p.c.wk s (p.P.wk.and .fresh))) :
    Proven (ProducerTest.fresh p) :=
  Proofs.staged_trial key c a d e

end SSA.BasePreservation.GhostKeyTransfer
