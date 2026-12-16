module

public import Silmaril.SSA.BaseStructure.Standard.Footprints.Defs
import Silmaril.Proofs.SSA.BaseStructure.Standard.Footprints.Syntax
import Silmaril.Proofs.SSA.BaseStructure.Standard.Footprints.Contexts

/-!
# S2 with ghost commands and effect transfer at bounded exits

New base proofs for Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and
`docs/projects/compilers/ssa-v2/comparisons/base-footprints.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Footprints

open Ref Nom SSA.Std BasePreservation.Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {l k : sig.LTy}
  {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {P : Assn (model N) Γ}
  {Q : Assn (model N) (A :: Addr :: Γ)} {r : RTm (model N) Γ l .reg}
  {c : RTm (model N) Γ (.arr A) .reg} {t : RTm (model N) Γ l (.lab k)}
  {m : Mode} {ε : Fx} {j : Site.J N}

theorem Owned.of_exact (hp : HeapTypicality.Exact P) : Owned P :=
  Proofs.Mask.owned_of_exact hp

theorem Owned.substitute (hp : Owned P) (σ : Subst Γ Δ) : Owned (P.substS σ) :=
  Proofs.Footprints.owned_subst hp σ

theorem Known.substitute {U : Assn (model N) (A :: Γ)} (hp : Known U) (σ : Subst Γ Δ) :
    Known (U.substS σ.lift) :=
  Proofs.Footprints.known_subst hp σ

theorem Bounded.substitute {i : sig.CTy} {u : RTm (model N) Γ l i}
    (h : Bounded u) (σ : Subst Γ Δ) : Bounded (u.subst σ) :=
  Proofs.Footprints.bounded_subst h σ

/-- Construct a certificate from a single base inference on certified premises. -/
theorem Checked.step {b : Rule} (h : Step (specs N) (HeapTypicality.effects N) Checked b j)
    (ok : Local b j) : Checked j :=
  .infer ok h (fun _ a => a)

theorem Checked.of_heap (d : On (specs N) (HeapTypicality.effects N) HeapRule j) : Checked j :=
  Proofs.Footprints.from_heap d

theorem Checked.of_region (d : On (specs N) (HeapTypicality.effects N) NoTransfer (.reg m L r P ε))
    (h : Bounded r) : Checked (.reg m L r P ε) :=
  Proofs.Footprints.region d h

theorem Checked.of_label (d : On (specs N) (HeapTypicality.effects N) NoTransfer (.lab m L t M))
    (h : Bounded t) : Checked (.lab m L t M) :=
  Proofs.Footprints.label d h

theorem Checked.der (d : Checked j) : Proven j :=
  Proofs.Footprints.der d

/-- Keep the exact grade and mode with freshness relative to the entire target.
Input uniqueness, nonblocking and output uniqueness are unnecessary here. -/
theorem refine_exit (σ : Subst Γ Δ) (hp : Owned P) (d : Checked (.reg m (.arr A (freshExit Q) .one) c P ε)) :
    Proven (.reg m (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) ε) :=
  Proofs.Footprints.refine_exit σ hp d

theorem target (s : Site N) (hc : Checked s.produce) (σ : Subst s.Γ Δ) :
    Proven (s.target σ s.ε₀) :=
  Proofs.Footprints.target s hc σ

/-- Reapply replacement even at a collision, given the two ordinary caller typings. -/
theorem reapply (s : Site N) (σ : Subst s.Γ Δ) (hc : Checked s.produce)
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) s.equation σ) :=
  s.reapply σ (target s hc σ) s.nb hl hr

/-- All modes, effects, callers and judgment forms. Includes nested replacements. -/
theorem WithFootprints.substitute (d : WithFootprints j) (σ : Subst (ctx j) Δ) :
    Proven (subst (heapSubst N) j σ) :=
  Proofs.Footprints.substitute d σ

theorem WithFootprints.weaken (d : WithFootprints j) (B : sig.Ty) : Proven (wk B j) :=
  wk_subst j B ▸ d.substitute (Subst.ofRen (Ren.wk (A := B)))

theorem WithFootprints.der (d : WithFootprints j) : Proven j :=
  Proofs.Footprints.derive d

/-- Ordinary nested derivations can in turn supply the bounded interfaces of larger producers. -/
theorem WithFootprints.region (d : WithFootprints (.reg m L r P ε)) (h : Exits L) :
    Checked (.reg m L r P ε) :=
  .region h (fun σ => d.substitute σ)

theorem WithFootprints.readOnly (d : WithFootprints (.reg m L r P ε)) (hr : ε.ro) (h : FromHeap L) :
    Checked (.reg m L r P ε) :=
  .readOnly hr h (fun σ => d.substitute σ)

theorem WithFootprints.label (d : WithFootprints (.lab m L t M)) (h : Exits L) :
    Checked (.lab m L t M) :=
  .label h (fun σ => d.substitute σ)

/-- At any obstruction, exclude every nonblocking certificate, even if the grade changes. -/
theorem obstruction (o : Obstruction N) (ε : Fx) (hb : ε.nb) :
    ¬ Checked (.reg .tot (.arr o.site.A (freshExit o.site.Q) .one) o.site.c o.site.P ε) :=
  fun h => o.noTarget ε hb (refine_exit _ (Owned.of_exact o.site.exactPre) h)

end SSA.BaseStructure.Standard.Footprints
