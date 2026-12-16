module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.UnitPred.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.UnitPred

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/UnitPred.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

section FromEff

variable {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
  {hL : ∀ a, I.mach.LocalAct a} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
  {q : LPart 𝔸 W T.Fml}

/-- **(c1).**  A valid region with the effect clause of today, with the predicates of the model:
where its effect has `ro`, `det` or `nb`, its unit has it. -/
theorem _root_.SSA.Designated.SC.CEffReg.unit {δ : Fx} (hv : CValidReg L r P)
    (he : CEffReg (EffSem.std hE hI hW1 hL) L r P δ) {π : Pred} (hπ : δ.has π) :
    CUnitReg π r P :=
  _root_.SSA.Designated.SC.CEffReg.proof_unit hv he hπ

/-- **(c1), `nb`, where the effect has `ro`.**  A unit with `ro` has `nb`. -/
theorem _root_.SSA.Designated.SC.CEffReg.unit_nb_of_ro {δ : Fx} (hv : CValidReg L r P)
    (he : CEffReg (EffSem.std hE hI hW1 hL) L r P δ) (hro : δ.has .ro) :
    CUnitReg .nb r P := fun γ q hq D hD hqD =>
  Pool.RoU.nbU ((he .ro hro γ q hq D hD hqD).unit_ro (hv γ q hq D hD hqD) hqD)

/-- **(c1), for a judgement.**  A typing that is valid in the partial mode, with the predicates of
the model: where its effect has `ro`, `det` or `nb`, the unit of the region has it. -/
theorem CJudg.unit_of_valid {𝓔 : CEffAlg T} {ε : 𝓔.E Γ}
    (h : (CJudg.reg .part L r P ε).Valid (EffSem.std hE hI hW1 hL)) {π : Pred}
    (hπ : (𝓔.fx ε).has π) : CUnitReg π r P :=
  CEffReg.unit h.1 h.2 hπ

end FromEff

/-! ## (d): the equality of pools keeps the predicates -/

/-- **(d).**  Two valid regions whose pools show the same at each part of the precondition have
the same predicates of the unit. -/
theorem _root_.SSA.Designated.SC.PoolEqAt.unit_iff (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolEqAt r r' P) (π : Pred) : CUnitReg π r P ↔ CUnitReg π r' P :=
  _root_.SSA.Designated.SC.PoolEqAt.proof_unit_iff hv hv' h π

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- **(d), for an equation.**  An equation that holds of the equality of pools keeps the predicates
of the unit: this is `eq-effect`, for the predicates read on what the pool shows. -/
theorem _root_.SSA.Designated.SC.CEqReg.unit_iff (h : CEqReg (EqSem.pool T hE hI hW1 hL) L r r' P) (π : Pred) :
    CUnitReg π r P ↔ CUnitReg π r' P := by
  obtain ⟨hv, hv', hp⟩ := (ceqReg_pool_iff hE hI hW1 hL).1 h
  exact PoolEqAt.unit_iff hv hv' hp π

/-- **(d), for a law.**  Each instance of a law that the equality of pools satisfies, with two valid
sides, keeps the predicates of the unit. -/
theorem CLaw.unit_iff {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}
    (hSat : (EqSem.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b)
    (hl : CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P) (hv : CValidReg L r P)
    (hv' : CValidReg L r' P) (π : Pred) : CUnitReg π r P ↔ CUnitReg π r' P :=
  CEqReg.unit_iff hE hI hW1 hL (hSat hl hv hv') π

/-! ## (T5): what the predicates say of the scheduler -/

section Out

variable [Nonempty T.Fml] {γ : I.env Γ} {h₀ g w : W} {o : Obs}

include hE hI hW1

/-- **(T5), `nb`.**  Let the unit of a valid region have `nb`.  From each state `h · g` where `(h,
∅)`
with a token is a part of the precondition, the `out` of the scheduler on the region is not a fault
and is not empty: some run exits, or some run diverges.  By (P5). -/
theorem _root_.SSA.Designated.SC.CUnitReg.out_nb (hv : CValidReg L r P) (hu : CUnitReg .nb r P)
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧ O.Nonempty :=
  _root_.SSA.Designated.SC.CUnitReg.proof_out_nb hE hI hW1 hv hu hp hj

/-- **(T5), `det`.**  Let the unit of a region have `det`.  From each such state the `out` of the
scheduler on the region is the `out` of the scheduler on a tree of the model, with no thread node,
that has `Ψ_det` at `h`; and it is not a fault.  By (P6). -/
theorem _root_.SSA.Designated.SC.CUnitReg.out_det (hu : CUnitReg .det r P)
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ c₀ : Tree I.sig.R (I.lab l),
      Supports (↑(supp (𝔸 := 𝔸) γ ∪ supp h₀ ∪ supp g) : Set 𝔸) c₀ ∧
      I.Mt.psiDet (I.lab l) (supp γ ∪ supp h₀ ∪ supp g) c₀ h₀ ∧
      I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (Tree.thrF c₀ : T.Tr (I.lab l))))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  _root_.SSA.Designated.SC.CUnitReg.proof_out_det hE hI hW1 hu hp hj

/-- **(T5), `ro`.**  Let the unit of a region have `ro`.  From each such state the `out` of the
scheduler on the region is that of the scheduler on one `ret x`, or on `⊥`; and it is not a fault.
By (P6). -/
theorem _root_.SSA.Designated.SC.CUnitReg.out_ro (hu : CUnitReg .ro r P)
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ((∃ x : I.lab l, I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (Tree.ret x : T.Tr (I.lab l))))) w) ∨
      I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (⊥ : T.Tr (I.lab l))))) w) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  _root_.SSA.Designated.SC.CUnitReg.proof_out_ro hE hI hW1 hu hp hj

/-- **(T5), `ro`, one outcome.**  Let the unit of a region have `ro`.  From each such state the
`out` of the scheduler on the region has one element: the exit at one `x` in the same state, with
no new name, or the divergence. -/
theorem _root_.SSA.Designated.SC.CUnitReg.out_ro_one (hu : CUnitReg .ro r P)
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∃ x : I.lab l, I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        some {some (Res.mk ∅ (x, w))}) ∨
      I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some {none} :=
  _root_.SSA.Designated.SC.CUnitReg.proof_out_ro_one hE hI hW1 hu hp hj

end Out

/-! ## (e): the four examples -/

include hE hW1 in
/-- **(e), `fork-join`.**  `let a = fork[P, Q] c; join a; r` has the predicates of the unit of `c ;
r`,
at each part with which both are safe: the thread that is forked and joined is not seen.  No child
of a `fork` of `c` returns, as in the tree of a region. -/
theorem unitP_forkJoin {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z)
    (r : T.Tr X) (hc : Tree.ChildStops c) {D : Finset 𝔸} {p : Part 𝔸 W T.Fml} (hp : supp p ⊆ D)
    (hs : Pool.SafeRetRev I.Mt T.sem D (forkT T P Q c fun a => joinT T a r) p)
    (hs' : Pool.SafeRetRev I.Mt T.sem D (Tree.bind c fun _ => r) p) (π : Pred) :
    Pool.UnitP I.Mt T.sem (fun _ => ∅) π D (forkT T P Q c fun a => joinT T a r) p ↔
      Pool.UnitP I.Mt T.sem (fun _ => ∅) π D (Tree.bind c fun _ => r) p :=
  Pool.EquivSRev.unitP_iff (poolLaw_forkJoin hE hW1 P Q c r hc D p hp hs hs') π

include hE hW1 in
/-- **(e), `newlock-destroy`.**  `let ℓ = newlock[R]; destroy ℓ; r` has the predicates of the unit
of
`r`: the lock that is made and destroyed is not seen. -/
theorem unitP_newlockDestroy {X : Type} [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X) {D : Finset 𝔸}
    {p : Part 𝔸 W T.Fml} (hp : supp p ⊆ D)
    (hs : Pool.SafeRetRev I.Mt T.sem D (newlockT T R fun ℓ => destroyT T ℓ r) p)
    (hs' : Pool.SafeRetRev I.Mt T.sem D r p) (π : Pred) :
    Pool.UnitP I.Mt T.sem (fun _ => ∅) π D (newlockT T R fun ℓ => destroyT T ℓ r) p ↔
      Pool.UnitP I.Mt T.sem (fun _ => ∅) π D r p :=
  Pool.EquivSRev.unitP_iff (poolLaw_newlockDestroy hE hW1 R r D p hp hs hs') π

include hE hW1 in
/-- **(e), `acquire-release₁`.**  At the whole lock, `acquire v; release v; r` has the predicates
of the
unit of `r`. -/
theorem unit_acquireRelease {F : CAssn T Γ} {m : WithTop ℕ} {O : Finset ℕ} (R : FmlIn T Γ)
    (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (hv : CValidReg L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F))
    (hv' : CValidReg L r (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F))
    (π : Pred) :
    CUnitReg π (.acquire v (.release v r))
        (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) ↔
      CUnitReg π r (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) :=
  PoolEqAt.unit_iff hv hv' (poolLaw_acquireRelease hE hW1 R v r hv hv') π

include hE hI hW1 hL in
/-- **(e), `fork-first`.**  For a child `c` that is local and always ends,
`let a = fork[P, Q] c; (d ; x. join a; r)` has the predicates of the unit of `c ; d ; x. r`. -/
theorem unit_forkFirst {Es : EffSem I} {𝓔 : CEffAlg T} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es)
    (hv : CValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) (π : Pred) :
    CUnitReg π (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
        P₀ ↔
      CUnitReg π (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  PoolEqAt.unit_iff hv hv' (poolLaw_forkFirst hE hI hW1 hL P Q d r hc hΦ hent hct hv hv') π

/-! ## `acquire ℓ; release ℓ; r ≤ r`, at any share of the lock; (N1) -/

/-- **`acquire v; release v; r` is below `r`, as pools**, at each part of a precondition at which
both
are valid.  The part may have any share of the lock: where the share is less than `1` the converse
fails, since the pool of `r` ends beside an environment that holds the lock. -/
theorem poolLeAt_acquire_release (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (hv : CValidReg L (.acquire v (.release v r)) P) (hv' : CValidReg L r P) :
    PoolLeAt (.acquire v (.release v r)) r P :=
  proof_poolLeAt_acquire_release v r hv hv'

include hE hI hW1 hL in
/-- **`acquire v; release v; r ≤ r` in the equality of pools**, at any share of the lock:
`(acquire v; release v; r) ⊕ r = r`, for two valid sides (equations 4.11 (a)). -/
theorem ceqReg_acquire_release_le (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (hv : CValidReg L (.acquire v (.release v r)) P) (hv' : CValidReg L r P) :
    CEqReg (EqSem.pool T hE hI hW1 hL) L (CTm.choice (.acquire v (.release v r)) r) r P :=
  (ceqReg_pool_le_iff hE hI hW1 hL).2 ⟨hv, hv', poolLeAt_acquire_release v r hv hv'⟩

include hE hI hW1 hL in
/-- **(N1), the equality.**  The choice of `acquire v; release v; r` and `r` has the predicates of
the
unit of `r`, at any share of the lock. -/
theorem unit_choice_acquire_release (v : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg) (hv : CValidReg L (.acquire v (.release v r)) P)
    (hv' : CValidReg L r P) (π : Pred) :
    CUnitReg π (CTm.choice (.acquire v (.release v r)) r) P ↔ CUnitReg π r P :=
  CEqReg.unit_iff hE hI hW1 hL (ceqReg_acquire_release_le hE hI hW1 hL v r hv hv') π

end Laws

/-- **(N1), the cut.**  A choice whose first branch starts with `acquire` is `π`-safe for no `π`,
with
any predicates on segments: its first segment has an end at the node `acquire`, which no predicate
has.  So a predicate that is read at the thread nodes that a region reaches is not kept by the
equality of pools, even at a lock of which the region has a share less than `1`
(`ceqReg_acquire_release_le`). -/
theorem not_effAt_choice_acquire (Es : EffSem I) (π : Pred)
    (v : Tm S .pure ξ.ctx (.base T.lck)) (s r : CTm T Γ ξ l .reg) (γ : I.env Γ) (D : Finset 𝔸)
    (q : LPart 𝔸 W T.Fml) :
    ¬ EffAt Es π L γ D ((CTm.choice (.acquire v s) r).den γ) q :=
  proof_not_effAt_choice_acquire Es π v s r γ D q

end Ref

end SSA.Designated
