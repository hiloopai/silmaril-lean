module

public import Silmaril.SSA.HeapWeakening.Thms

/-! # Eliminating ghost acquisitions in base SSA

Independent results for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11
and S2. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.HeapGhostLowering
open Ref SSA.Std SepAlg BasePreservation Escape AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N]

section
variable {Γ : Ctx sig} {A : sig.Ty}

/-- Beside any owned input a frame can exclude every offered heap.
No uniform frame or fixed response is required. -/
def Blockable (Q : Assn (model N) (A :: Γ)) : Prop :=
  ∀ (γ : (model N).env Γ) (h : Heap N), ∃ g w, Join h g w ∧
    ∀ a p, p ∈ Q.sat (γ, a) → ∀ t, ¬ Join w p t

variable {l : sig.LTy}

/-- Release and reacquire a footprint. Both reply binders are unused. -/
noncomputable abbrev exchange (U V : Assn (model N) Γ) (r : RTm (model N) Γ l .reg) :=
  RTm.exhale .unit U.wk (.inhale .unit V.wk.wk r.wk.wk)

/-- Eliminate an exact, blockable exchange, a write refill, or arbitrary
cell contents immediately overwritten or freed. -/
inductive Refill : Assn (model N) Γ → Assn (model N) Γ →
    RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | exact (U : Assn (model N) Γ) (r : RTm (model N) Γ l .reg) :
      HeapTypicality.Exact U → Blockable (U.wk (A := .unit)) → Refill U U r r
  | write (a : Tm sig .pure Γ Addr) (v : Tm sig .pure Γ (.base .val)) (r : RTm (model N) Γ l .reg) :
      Refill (ptAny a) (pt a v) r (.op .write (.pair a v) r.wk)
  | overwrite (a : Tm sig .pure Γ Addr) (v : Tm sig .pure Γ (.base .val)) (r : RTm (model N) Γ l .reg) :
      Refill (ptAny a) (ptAny a) (.op .write (.pair a v) r.wk) (.op .write (.pair a v) r.wk)
  | free (a : Tm sig .pure Γ Addr) (r : RTm (model N) Γ l .reg) :
      Refill (ptAny a) (ptAny a) (.op .free a r.wk) (.op .free a r.wk)

/-- Directed changes at the head of a region. At a location inhale
the continuation can use the acquired name without restriction. -/
inductive Head : RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | pick (r : RTm (model N) (Addr :: Γ) l .reg) : Head (.inhale Addr .emp r) (.new r)
  | allocate (v : Tm sig .pure Γ (.base .val)) (r : RTm (model N) (Addr :: Γ) l .reg) :
      Head (expand v r) (.op .alloc v r)
  | exchange {U V r t} : Refill U V r t → Head (exchange U V r) t

end

/-- One pass of directed reductions. Descend on either side of a label
binding, including a recursive label, and through fresh action replies.
Parallel composition stays opaque. At a selected head leave its tail alone. -/
inductive Pass : {Γ : Ctx sig} → {l : sig.LTy} → {i : sig.CTy} →
    RTm (model N) Γ l i → RTm (model N) Γ l i → Prop
  | head {Γ l} {r t : RTm (model N) Γ l .reg} : Head r t → Pass r t
  | keep {Γ l} (r : RTm (model N) Γ l .reg) : Pass r r
  | stoup {Γ l} : Pass (RTm.stoup (I := model N) (Γ := Γ) (L := l)) .stoup
  | top {Γ l} : Pass (RTm.top (I := model N) (Γ := Γ) (L := l)) .top
  | fst {Γ l k j} {t u : RTm (model N) Γ l (.lab (.prod k j))} : Pass t u → Pass (.fst t) (.fst u)
  | snd {Γ l k j} {t u : RTm (model N) Γ l (.lab (.prod k j))} : Pass t u → Pass (.snd t) (.snd u)
  | pair {Γ l k j} {t u : RTm (model N) Γ l (.lab k)} {v w : RTm (model N) Γ l (.lab j)} :
      Pass t u → Pass v w → Pass (.pair t v) (.pair u w)
  | fix {Γ l k j} {t u : RTm (model N) Γ l (.lab k)} {v w : RTm (model N) Γ (.prod k j) (.lab j)} :
      Pass t u → Pass v w → Pass (.fix t v) (.fix u w)
  | slet {Γ l k i} {t u : RTm (model N) Γ l (.lab k)} {v w : RTm (model N) Γ k i} :
      Pass t u → Pass v w → Pass (.slet t v) (.slet u w)
  | lam {Γ l A} {r s : RTm (model N) (A :: Γ) l .reg} : Pass r s → Pass (.lam r) (.lam s)
  | app {Γ l A} {t u : RTm (model N) Γ l (.lab (.arr A))} (v : Tm sig .pure Γ A) :
      Pass t u → Pass (.app t v) (.app u v)
  | let_ {Γ l A} {r s : RTm (model N) (A :: Γ) l .reg} (v : Tm sig .pure Γ A) :
      Pass r s → Pass (.let_ v r) (.let_ v s)
  | letpair {Γ l A B} {r s : RTm (model N) (B :: A :: Γ) l .reg} (v : Tm sig .pure Γ (.prod A B)) :
      Pass r s → Pass (.letpair v r) (.letpair v s)
  | case {Γ l A B} {r s : RTm (model N) (A :: Γ) l .reg} {t u : RTm (model N) (B :: Γ) l .reg}
      (v : Tm sig .pure Γ (.sum A B)) : Pass r s → Pass t u → Pass (.case v r t) (.case v s u)
  | op {Γ l f} {r s : RTm (model N) (sig.etrg f :: Γ) l .reg} (v : Tm sig .pure Γ (sig.esrc f)) :
      Pass r s → Pass (.op f v r) (.op f v s)
  | new {Γ l} {r s : RTm (model N) (Addr :: Γ) l .reg} : Pass r s → Pass (.new r) (.new s)
  | inhale {Γ l A} {r s : RTm (model N) (A :: Γ) l .reg} (Q : Assn (model N) (A :: Γ)) :
      Pass r s → Pass (.inhale A Q r) (.inhale A Q s)
  | exhale {Γ l A} {r s : RTm (model N) (A :: Γ) l .reg} (Q : Assn (model N) (A :: Γ)) :
      Pass r s → Pass (.exhale A Q r) (.exhale A Q s)
  | observe {Γ l A} {r s : RTm (model N) (A :: Γ) l .reg} (Q : Assn (model N) (A :: Γ)) :
      Pass r s → Pass (.observe A Q r) (.observe A Q s)

/-- Any finite number of passes, independent of the number of executions. -/
abbrev Lowers {Γ : Ctx sig} {l : sig.LTy} {i : sig.CTy} (u v : RTm (model N) Γ l i) := Relation.ReflTransGen Pass u v

open BaseStructure ObservationRelay

/-- At a replacement, first lower any number of ghost operations, then
pass observation replies to labels. The private witness and its contract
stay fixed. An inhale-free result passes without a visibility test. -/
def Eligible {Γ : Ctx sig} (p : Parameters.Code N Γ) : Prop :=
  ∃ v, Lowers p.c v ∧ Ready p (relay true v)

/-- Restrict only the replacement sites used in the derivation. The
finite path case still accepts an unrestricted original producer proof. -/
inductive Checked : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : NoReplace b →
      Step (RuleCorrespondence.baseSpecs N) (HeapTypicality.effects N) X b j →
      (∀ i, X i → Checked i) → Checked j
  | replace (s : Site N) : Eligible (ProducerTest.code s) ∨ Hidden s.Q →
      Checked s.produce → Checked s.left → Checked s.right → Checked s.equation
  | finite (s : Site N) {d n} : HeapTypicality.Observed.Path s.A d n s.c →
      WithHeap s.produce → Checked s.left → Checked s.right → Checked s.equation

/-! ## A variable cell before a recursive choice -/

noncomputable section
namespace Example

variable (N : Type) [DecidableEq N] [Infinite N]

/-- The old address is public. The stored word may contain any name. -/
def input : Assn (model N) [Addr] := ptAny (.var .z)

/-- Free the old cell. Run the two-block recursive choice from
`HeapWeakening`, with its observation passed to a label. -/
def body : RTm (model N) [Addr] (.arr .unit) .reg :=
  .op .free (.var .z) (relay true (HeapWeakening.Example.code N).c).wk

/-- First release the cell and acquire arbitrary new contents. -/
def program : RTm (model N) [Addr] (.arr .unit) .reg := RTm.havoc (input N) (body N)

/-- An exact slice for use at an ordinary replacement site.
The private output is an isolated cell, never returned as a value. -/
def code : Parameters.Code N [Addr] :=
  { HeapWeakening.Example.code N with
    c := program N
    P := pt (.var .z) (numT 0)
    exactPre := fun _ _ a _ b => a.trans b.symm }

end Example
end
end SSA.HeapGhostLowering
