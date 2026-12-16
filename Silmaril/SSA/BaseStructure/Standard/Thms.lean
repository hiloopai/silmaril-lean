module

public import Silmaril.SSA.BaseStructure.Standard.Defs
public import Silmaril.SSA.BaseStructure.Weakening.Thms
import Silmaril.Proofs.SSA.BaseStructure.Standard.Erase
import Silmaril.Proofs.SSA.BaseStructure.Standard.Beta
import Silmaril.Proofs.SSA.BaseStructure.Standard.Cut
import Silmaril.Proofs.SSA.BaseStructure.Standard.Fresh
import Silmaril.Proofs.SSA.BaseStructure.Standard.Replace
import Silmaril.Proofs.SSA.BaseStructure.Standard.Allocation
import Silmaril.Proofs.SSA.BaseStructure.Standard.Refine
import Silmaril.Proofs.SSA.BaseStructure.Standard.Nonblocking
import Silmaril.Proofs.SSA.BaseStructure.Standard.Contract

/-!
# Structural rules for the standard heap

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

/-! ## Discarding effect guarantees while keeping the refinements -/

section

/-- On any label type the empty suffix forgets all effect guarantees. -/
theorem seq_none {l : Std.sig.LTy} (L : LTyR (Std.model 𝔸) Γ l) :
    L.seq .none = L.set .none :=
  Proofs.seq_none L

variable {m : Mode} {l k : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
  {M : LTyR (Std.model 𝔸) Γ k} {P : Assn (Std.model 𝔸) Γ} {ε : Fx}

/-- A region typing with no use of read-only invariance has a regular typing
at the same assertions with unconstrained exit and region effects. -/
theorem erase_reg {r : RTm (Std.model 𝔸) Γ l .reg}
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.reg m L r P ε)) :
    On Sg (HeapTypicality.effects 𝔸) Regular (.reg m (L.seq .none) r P Fx.none) :=
  Proofs.erase_reg h

/-- Erase all effects from a label typing while preserving the mode and refinements. -/
theorem erase_lab {t : RTm (Std.model 𝔸) Γ l (.lab k)}
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab m L t M)) :
    On Sg (HeapTypicality.effects 𝔸) Regular (.lab m (L.seq .none) t (M.seq .none)) :=
  Proofs.erase_lab h

end

/-! ## Exact effects for root contractions -/

section

variable {m : Mode} {l k : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
  {M : LTyR (Std.model 𝔸) Γ k} {P : Assn (Std.model 𝔸) Γ} {ε : Fx}

/-- S7 for let, products, sums and region stoup-let, with exactly the requested effect. -/
theorem reg_beta {r t : RTm (Std.model 𝔸) Γ l .reg} (b : RegBeta r t)
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.reg m L r P ε)) :
    Der Sg (HeapTypicality.effects 𝔸) (.reg m L t P ε) ∧
    Der Sg (HeapTypicality.effects 𝔸) (.eqReg L r t P) :=
  Proofs.reg_beta b h

/-- S7 for jumps to lambdas, including the original region effect. -/
theorem arr_beta {A : Std.sig.Ty} {r : RTm (Std.model 𝔸) (A :: Γ) l .reg}
    {v : Tm Std.sig .pure Γ A}
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.reg m L (.app (.lam r) v) P ε)) :
    Der Sg (HeapTypicality.effects 𝔸) (.reg m L (r.subst₁ v) P ε) ∧
    Der Sg (HeapTypicality.effects 𝔸) (.eqReg L (.app (.lam r) v) (r.subst₁ v) P) :=
  Proofs.arr_beta h

/-- S7 for both projections, label stoup-let and fix unfolding, including total fix. -/
theorem lab_beta {t u : RTm (Std.model 𝔸) Γ l (.lab k)} (b : LabBeta t u)
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab m L t M)) :
    Der Sg (HeapTypicality.effects 𝔸) (.lab m L u M) ∧
    Der Sg (HeapTypicality.effects 𝔸) (.eqLab L t u M) :=
  Proofs.lab_beta b h

end

/-! ## Exact effects for stoup substitution -/

section

variable {m n : Mode} {l k j : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
  {M : LTyR (Std.model 𝔸) Γ k} {K : LTyR (Std.model 𝔸) Γ j}
  {P : Assn (Std.model 𝔸) Γ} {ε ε' : Fx} {t t' : RTm (Std.model 𝔸) Γ l (.lab k)}

/-- The receiving derivation excludes read-only invariance only on the active stoup.
The inserted typing may use replacement and equality to change effects. -/
theorem ssubst_reg {r : RTm (Std.model 𝔸) Γ k .reg}
    (hr : Scoped Sg (HeapTypicality.effects 𝔸) True (.reg m M r P ε)) (hm : Mode.Below n m)
    (ht : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab n L t M)) :
    Der Sg (HeapTypicality.effects 𝔸) (.reg n L (r.ssubst t) P ε) :=
  Proofs.ssubst_reg hr hm ht

/-- Label substitution keeps the full output type in either mode. -/
theorem ssubst_lab {u : RTm (Std.model 𝔸) Γ k (.lab j)}
    (hu : Scoped Sg (HeapTypicality.effects 𝔸) True (.lab m M u K)) (hm : Mode.Below n m)
    (ht : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab n L t M)) :
    Der Sg (HeapTypicality.effects 𝔸) (.lab n L (u.ssubst t) K) :=
  Proofs.ssubst_lab hu hm ht

/-- Region equations under stoup substitution. The equations can use every rule. -/
theorem ssubst_eqReg {r r' : RTm (Std.model 𝔸) Γ k .reg}
    (ht : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab .part L t M))
    (ht' : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab .part L t' M))
    (hr : Scoped Sg (HeapTypicality.effects 𝔸) True (.reg .part M r P ε))
    (hr' : Scoped Sg (HeapTypicality.effects 𝔸) True (.reg .part M r' P ε'))
    (et : Der Sg (HeapTypicality.effects 𝔸) (.eqLab L t t' M))
    (er : Der Sg (HeapTypicality.effects 𝔸) (.eqReg M r r' P)) :
    Der Sg (HeapTypicality.effects 𝔸) (.eqReg L (r.ssubst t) (r'.ssubst t') P) :=
  Proofs.ssubst_eqReg ht ht' hr hr' et er

/-- Label equations under stoup substitution with the same four typing premises. -/
theorem ssubst_eqLab {u u' : RTm (Std.model 𝔸) Γ k (.lab j)}
    (ht : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab .part L t M))
    (ht' : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab .part L t' M))
    (hu : Scoped Sg (HeapTypicality.effects 𝔸) True (.lab .part M u K))
    (hu' : Scoped Sg (HeapTypicality.effects 𝔸) True (.lab .part M u' K))
    (et : Der Sg (HeapTypicality.effects 𝔸) (.eqLab L t t' M))
    (eu : Der Sg (HeapTypicality.effects 𝔸) (.eqLab M u u' K)) :
    Der Sg (HeapTypicality.effects 𝔸) (.eqLab L (u.ssubst t) (u'.ssubst t') K) :=
  Proofs.ssubst_eqLab ht ht' hu hu' et eu

end

/-! ## Fresh exits for substituted allocation blocks -/

section

variable {Δ : Ctx Std.sig} {A : Std.sig.Ty} {P : Assn (Std.model 𝔸) Γ}
  {Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)} {c : RTm (Std.model 𝔸) Γ (.arr A) .reg}

theorem freshExit_iff (γ : (Std.model 𝔸).env Γ) (a : (Std.model 𝔸).ty A) (u : Heap 𝔸) :
    u ∈ (freshExit Q).sat (γ, a) ↔ ∃ y : 𝔸, y ∉ supp γ ∧ u ∈ Q.sat ((γ, y), a) :=
  Proofs.freshExit_iff γ a u

/-- A witness can be moved out of a larger context if no newly visible name
occurs in the result or heap. This adapts the swap in Ref.Replace. -/
theorem freshExit_move (σ : Subst Γ Δ) (δ : (Std.model 𝔸).env Δ)
    (a : (Std.model 𝔸).ty A) (u : Heap 𝔸)
    (hs : supp (a, u) ∩ supp δ ⊆ supp (𝔸 := 𝔸) ((Std.model 𝔸).substEnv σ δ))
    (hu : u ∈ (freshExit Q).sat ((Std.model 𝔸).substEnv σ δ, a)) :
    u ∈ (freshExit (Q.substS σ.lift.lift)).sat (δ, a) :=
  Proofs.freshExit_move σ δ a u hs hu

/-- On any unframed run, exactness and the bound names justify the stronger fresh exit.
There is no restriction on the producer's syntax, run length or number of allocations. -/
theorem fresh_post {ε : Fx} {m : Mode} (σ : Subst Γ Δ) (hp : HeapTypicality.Exact P)
    (h : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m (.arr A (freshExit Q) .one) c P ε))
    (n : ℕ) :
    HeapTypicality.LocalPost n (c.subst σ) (P.substS σ) (freshExit (Q.substS σ.lift.lift)) :=
  Proofs.fresh_post σ hp h n

/-- Retype a substituted heap block at the fresh exit required by replacement.
The original derivation can use all 123 rules and need only be partial. -/
theorem block_producer {m : Mode} {ε : Fx} {d n : ℕ} (σ : Subst Γ Δ)
    (hb : HeapTypicality.Block A d n c) (hp : HeapTypicality.Exact P)
    (h : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m (.arr A (freshExit Q) .one) c P ε)) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)
      (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.detNb) :=
  Proofs.block_producer σ hb hp h

end

/-! ## Weakening through one-name replacement -/

section

variable {j : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸)}

/-- Apply any base rule except replacement to premises in the restricted system. -/
theorem step {c : Rule} (hc : c ≠ .replace)
    (h : Step (Std.specs 𝔸) (HeapTypicality.effects 𝔸) WithProducers c j) : WithProducers j :=
  Proofs.step hc h

/-- The system includes the previous positive weakening theorem's entire fragment. -/
theorem of_noReplace (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoReplace j) :
    WithProducers j :=
  Proofs.of_noReplace h

/-- Forget the producer restriction. -/
theorem producer_der (h : WithProducers j) : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) j :=
  Proofs.producer_der h

/-- Simultaneous substitution through one-name replacement for all four judgments.
No hypothesis on the supports of the two environments is needed. -/
theorem producer_subst {Δ : Ctx Std.sig} (h : WithProducers j) (σ : Subst (ctx j) Δ) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (subst (heapSubst 𝔸) j σ) :=
  Proofs.producer_subst h σ

/-- S2 under the original allocation contract. The new variable can carry arbitrary names. -/
theorem producer_wk (h : WithProducers j) (A : Std.sig.Ty) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (wk A j) :=
  Proofs.producer_wk h A

end

/-! ## Returning the freshly allocated cell -/

section

/-- An inhabited certificate under the unchanged allocation contract, for any argument. -/
theorem allocate_producer (v : Tm Std.sig .pure Γ (.base .val)) :
    Producer (allocationPost v) (allocate v) (Assn.emp (I := Std.model 𝔸)) :=
  Proofs.allocate_producer v

/-- One application of replacement, with the resulting cell live at the exit. -/
theorem allocation_equation (v : Tm Std.sig .pure Γ (.base .val)) :
    WithProducers (allocationEquation (𝔸 := 𝔸) v) :=
  Proofs.allocation_equation v

end

/-! ## Preserving a fresh exit through heap operations and loops -/

section

variable {Δ : Ctx Std.sig} {A : Std.sig.Ty} {Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)}
  {c : RTm (Std.model 𝔸) Γ (.arr A) .reg} {P : Assn (Std.model 𝔸) Γ}

/-- Preserve the marker for a fresh name relative to the *target* environment,
including through total loops. No determinism or allocation-count premise is used. -/
theorem heap_producer {m : Mode} {ε : Fx} (σ : Subst Γ Δ) (hp : HeapTypicality.Exact P)
    (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) HeapRule (.reg m (.arr A (freshExit Q) .one) c P ε)) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)
      (.reg m (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) ε) :=
  Proofs.heap_producer σ hp h

/-- Either certificate suffices for replacement after arbitrary substitution. -/
theorem producer_exit (σ : Subst Γ Δ) (hp : HeapTypicality.Exact P) (h : Producer Q c P) :
    ∃ ε : Fx, ε.nb ∧ Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)
      (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) ε) :=
  Proofs.producer_exit σ hp h

end

/-! ## Nonblocking certificates for heap code -/

section

variable {l : Std.sig.LTy} {A : Std.sig.Ty}

/-- For heap code, a total typing that omits only read-only invariance
suffices. It need not have the nonblocking effect, and its equations
can introduce intermediate programs outside the heap fragment. -/
theorem code_producer {P : Assn (Std.model 𝔸) Γ} {Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)}
    {c : RTm (Std.model 𝔸) Γ (.arr A) .reg} {ε : Fx}
    (hc : HeapCode c)
    (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoInv (.reg .tot (.arr A (freshExit Q) .one) c P ε)) :
    Producer Q c P :=
  Proofs.code_producer hc h

end

/-! ## The original allocation contract preserves the four examples -/

section

/-- With the original allocation contract the earlier region equation admits weakening. -/
theorem stored_equation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    WithProducers (Weakening.equation 𝔸) :=
  Proofs.stored_equation 𝔸

/-- With the original contract the scheduler choice still promises determinism after weakening. -/
theorem stored_typing (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    WithProducers (Weakening.regionTyping 𝔸 .tot Fx.detNb) :=
  Proofs.stored_typing 𝔸

/-- All four counterexample judgments weaken by arbitrary sorts under the standard contract. -/
theorem stored_weakened (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (B : Std.sig.Ty) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (wk B (Weakening.equation 𝔸)) ∧
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (wk B (Weakening.labelEquation 𝔸)) ∧
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (wk B (Weakening.regionTyping 𝔸 .tot Fx.detNb)) ∧
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (wk B (Weakening.labelTyping 𝔸 .tot Fx.detNb)) :=
  Proofs.stored_weakened 𝔸 B

end

end SSA.BaseStructure.Standard
