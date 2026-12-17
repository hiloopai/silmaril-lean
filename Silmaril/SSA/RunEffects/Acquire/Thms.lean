module

public import Silmaril.SSA.RunEffects.Locks.Thms
public import Silmaril.SSA.RunEffects.Typing.Thms
public import Silmaril.SSA.RunEffects.Acquire.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ThreadRuns.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyNode.Thms
import Silmaril.Proofs.SSA.RunEffects.Acquire

/-!
# Typing a whole acquisition

The decomposition of the assertion and its reconstruction after acquisition
adapt Neel Krishnaswami's `scRuns_acquire`, `lean/SSA/SC/Conc/ThreadRuns.lean`
at `82249052`. Silmaril proves the new nonblocking and exit obligations.
-/

public section

namespace SSA.RunEffects

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {F : CAssn T Γ}
  {R : FmlIn T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)} {m : WithTop ℕ} {O : Finset ℕ}

/-- The continuation owns the invariant and the held cell. -/
theorem Reg.acquire (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    (h : Reg .part L r ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA 1 one_pos (le_refl 1) v.lg R)).star F) Fx.nbOnly) :
    Reg .part L (.acquire v r) (((Designated.Ref.obsA T Γ m O).star
      (lockA 1 one_pos (le_refl 1) v.lg R)).star F) Fx.nbOnly :=
  Proofs.acquire he hi hw hl h

/-- Partial safety still admits a positive fraction. It earns no predicate here. -/
theorem Reg.acquireShare (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {δ : Fx}
    (h : Reg .part L r ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA x hx hx' v.lg R)).star F) δ) :
    Reg .part L (.acquire v r) (((Designated.Ref.obsA T Γ m O).star
      (lockA x hx hx' v.lg R)).star F) Fx.none :=
  ⟨Designated.Ref.SafeRel.ValidReg.acquire (scRuns_acquire he hw hi hl)
    (fun x : False => x.elim) h.1, fun π hp => (Fx.not_has_none π hp).elim⟩

/-- The full effect rule, intersecting the generator and continuation predicates. -/
theorem Reg.acquireSeq (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {δ : Fx}
    (h : Reg .part L r ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA x hx hx' v.lg R)).star F) δ) :
    Reg .part L (.acquire v r) (((Designated.Ref.obsA T Γ m O).star
      (lockA x hx hx' v.lg R)).star F) ((acquireFx x).both δ) :=
  Proofs.acquireSeq he hi hw hl h

end SSA.RunEffects
