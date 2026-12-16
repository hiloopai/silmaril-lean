module

public import Silmaril.SSA.BaseInsertion.Signature.Defs

/-!
# Heap schemas with derivable endpoints

Adapted from `SSA.RuleCorrespondence.HeapRule` for Neel Krishnaswami's
*ssa-v2*, `notes/lab-assertions.md` §§1.1, 1.4, 4.7–4.8.
A continuation can contain any instruction. Only the built-in allocator
has the allocation equations. Exchange also permits the new action.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature

open Nom Ref SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}

/-- `l ↦ v` -/
def pt (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) :
    Ref.Assn (model N) Γ :=
  ⟨fun γ => {h | h = Heap.single ((model N).val l γ) ((model N).val v γ)}, fun π γ h hh => by
    obtain rfl : h = Heap.single ((model N).val l γ) ((model N).val v γ) := hh
    rw [(model N).val_smul, (model N).val_smul]
    exact Heap.smul_single π _ _⟩

/-- `l ↦ −` -/
def ptAny (l : Tm sig .pure Γ (.base .loc)) : Ref.Assn (model N) Γ :=
  ⟨fun γ => {h | ∃ v, h = Heap.single ((model N).val l γ) v}, fun π γ h hh => by
    obtain ⟨v, rfl⟩ := hh
    rw [(model N).val_smul]
    exact ⟨π • v, Heap.smul_single π _ _⟩⟩

/-- Heap schemas before substitution and framing. Both sides must separately
satisfy the ordinary partial typing at the chosen stoup. -/
inductive HeapRule (P : Assn (model N) Γ) :
    RTm (model N) Γ k .reg → RTm (model N) Γ k .reg → Prop
  | read (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm (model N) (.base .val :: Γ) k .reg) :
      P.Entails ((pt l w).star .top) →
      HeapRule P (.op (Op.builtin .read) l r) (r.subst₁ w)
  | writeSame (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm (model N) Γ k .reg) :
      P.Entails ((pt l w).star .top) →
      HeapRule P (.op (Op.builtin .write) (.pair l w) r.wk) r
  | writeWrite (l : Tm sig .pure Γ (.base .loc)) (w w' : Tm sig .pure Γ (.base .val))
      (r : RTm (model N) Γ k .reg) :
      HeapRule P (.op (Op.builtin .write) (.pair l w) (.op (Op.builtin .write) (.pair l.wk w'.wk) r.wk.wk))
        (.op (Op.builtin .write) (.pair l w') r.wk)
  | allocWrite (w w' : Tm sig .pure Γ (.base .val)) (r : RTm (model N) (.base .loc :: Γ) k .reg) :
      HeapRule P (.op (Op.builtin .alloc) w (.op (Op.builtin .write) (.pair (.var .z) w'.wk) r.wk))
        (.op (Op.builtin .alloc) w' r)
  | allocFree (w : Tm sig .pure Γ (.base .val)) (r : RTm (model N) Γ k .reg) :
      HeapRule P (.op (Op.builtin .alloc) w (.op (Op.builtin .free) (.var .z) r.wk.wk)) r
  | writeFree (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm (model N) Γ k .reg) :
      HeapRule P (.op (Op.builtin .write) (.pair l w) (.op (Op.builtin .free) l.wk r.wk.wk)) (.op (Op.builtin .free) l r.wk)
  | commute (f g : Op) (v : Tm sig .pure Γ (sig.esrc f)) (u : Tm sig .pure Γ (sig.esrc g))
      (e : Tm sig .pure Γ ((specs N).sp f).G) (e' : Tm sig .pure Γ ((specs N).sp g).G)
      (r : RTm (model N) (sig.etrg g :: sig.etrg f :: Γ) k .reg) :
      P.Entails (((((specs N).sp f).preAt v e).star (((specs N).sp g).preAt u e')).star .top) →
      HeapRule P (.op f v (.op g u.wk r)) (.op g u (.op f v.wk (r.ren Ren.swap)))
  | allocNew (w : Tm sig .pure Γ (.base .val)) (r : RTm (model N) (.base .loc :: Γ) k .reg) :
      HeapRule P (.op (Op.builtin .alloc) w r) (.new (.inhale .unit (pt (.var .z) w.wk).wk r.wk))
  | freeExhale (l : Tm sig .pure Γ (.base .loc)) (r : RTm (model N) (.unit :: Γ) k .reg) :
      HeapRule P (.op (Op.builtin .free) l r) (.exhale .unit (ptAny l).wk r)
  | readObserve (l : Tm sig .pure Γ (.base .loc)) (r : RTm (model N) (.base .val :: Γ) k .reg) :
      HeapRule P (.op (Op.builtin .read) l r) (.observe (.base .val) (pt l.wk (.var .z)) r)
  | writeHavoc (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm (model N) Γ k .reg) :
      HeapRule P (.op (Op.builtin .write) (.pair l w) (RTm.havoc (ptAny l.wk) r.wk)) (RTm.havoc (ptAny l) r)
  | havocFree (l : Tm sig .pure Γ (.base .loc)) (r : RTm (model N) Γ k .reg) :
      HeapRule P (RTm.havoc (ptAny l) (.op (Op.builtin .free) l r.wk)) (.op (Op.builtin .free) l r.wk)
  | writeRefill (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
      (r : RTm (model N) Γ k .reg) :
      HeapRule P (.op (Op.builtin .write) (.pair l v) r.wk)
        (.exhale .unit (ptAny l).wk (.inhale .unit (pt l v).wk.wk r.wk.wk))
  | havocWrite (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
      (r : RTm (model N) Γ k .reg) :
      HeapRule P (RTm.havoc (ptAny l) (.op (Op.builtin .write) (.pair l v) r.wk))
        (.op (Op.builtin .write) (.pair l v) r.wk)

/-- Simultaneous inference of typing and equality. Keep every base rule,
and add the heap equations with the typing presupposition on both sides. -/
inductive WithHeap : Judg (model N) (effects N) → Prop
  | infer {X : Judg (model N) (effects N) → Prop} {c j} :
      BaseStructure.Step (specs N) (effects N) X c j → (∀ i, X i → WithHeap i) → WithHeap j
  | heap {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (model N) Γ k} {P : Assn (model N) Γ}
      {r s : RTm (model N) Γ k .reg} {a b : Fx} :
      HeapRule P r s → WithHeap (.reg .part L r P a) → WithHeap (.reg .part L s P b) →
      WithHeap (.eqReg L r s P)

end SSA.BaseInsertion.Signature
