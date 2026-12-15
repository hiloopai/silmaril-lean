module

public import Silmaril.SSA.Krishnaswami.Conc.LawAgree.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/AxAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The heap equations of the standard model, as region axioms
(notes/concurrent/equations.md 4.7, 4.8; theorems.md (L1))

* `Std.ax 𝔸`: the heap rules of `equations.md` as a family of region axioms of the standard model,
  the parameter `Ax` of the equality judgement.  Of 4.7: `read`, `write-same`, `write-write`,
  `alloc-write`, `alloc-free`, `write-free`, and `commute` for each pair of actions.  Of 4.8:
  `alloc-new`, `free-exhale`, `read-observe`, `write-havoc`, `havoc-free`.  Each has the premises
  of the notes.  In `free-exhale` and `read-observe` the two sides bind the same variable, and
  the continuation may use it.
* `Std.agreeAt_ax`: the two sides of each instance of a heap rule are two trees of the model
  before one continuation, and the two trees agree along frames at the state of each part of the
  precondition (`Ref.AgreeAt`), by the rules along frames of `Std/HeapAlong.lean`.

`agreeAt_ax` has no relation between regions in it, and each has the axioms from it: pools that
show the same by the bridge (`Std.poolEqAt_ax`, `Std/EqAx.lean`), equality at a type
(`Std.teqAt_ax`, `Std/EqTEq.lean`).  No rule takes that a side is valid.

Where what a rule along frames asks of the part comes from:

* `read`, `write-same`: the part has the cell with the value.  The premise `Γ ; P ⊢ l ↦ w ∗ ⊤`.
* `write-write`: the part has the cell.  The safety of the left tree: a `write` that does not
  fault from the part alone writes a cell of the part.
* `commute`: two separate parts, from each of which one action does not fault.  The premise
  `Γ ; P ⊢ Pre_f[v, e] ∗ Pre_g[u, e'] ∗ ⊤`, and that each action has its specification.
* the others: nothing but the names of the values, which the environment has.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- **The heap equations**, as region axioms: `ax 𝔸 L r r' P` is an instance
`Γ | k : L ⊢ r = r' : P` of a heap rule of `equations.md` 4.7 or 4.8. -/
inductive ax : {Γ : Ctx sig} → {k : sig.LTy} → LTyR (thr 𝔸).parts Γ k →
    CTm (thr 𝔸) Γ k .reg → CTm (thr 𝔸) Γ k .reg → CAssn (thr 𝔸) Γ → Prop
  /-- `read`: `let x = read(l); r = r[w/x]`, from `l ↦ w ∗ ⊤` -/
  | read {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : CTm (thr 𝔸) (.base .val :: Γ) k .reg) :
      P.Entails ((liftA (thr 𝔸) (pt l w)).star .top) →
      ax L (.op SEOp.read l r) (r.subst₁ w) P
  /-- `write-same`: `let _ = write(l, w); r = r`, from `l ↦ w ∗ ⊤` -/
  | writeSame {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : CTm (thr 𝔸) Γ k .reg) :
      P.Entails ((liftA (thr 𝔸) (pt l w)).star .top) →
      ax L (.op SEOp.write (.pair l w) r.wk) r P
  /-- `write-write`: `let _ = write(l, w); let _ = write(l, w'); r = let _ = write(l, w'); r` -/
  | writeWrite {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (l : Tm sig .pure Γ (.base .loc)) (w w' : Tm sig .pure Γ (.base .val))
      (r : CTm (thr 𝔸) Γ k .reg) :
      ax L (.op SEOp.write (.pair l w) (.op SEOp.write (.pair l.wk w'.wk) r.wk.wk))
        (.op SEOp.write (.pair l w') r.wk) P
  /-- `alloc-write`: `let x = alloc(w); let _ = write(x, w'); r = let x = alloc(w'); r` -/
  | allocWrite {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (w w' : Tm sig .pure Γ (.base .val)) (r : CTm (thr 𝔸) (.base .loc :: Γ) k .reg) :
      ax L (.op SEOp.alloc w (.op SEOp.write (.pair (.var .z) w'.wk) r.wk))
        (.op SEOp.alloc w' r) P
  /-- `alloc-free`: `let x = alloc(w); let _ = free(x); r = r` -/
  | allocFree {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (w : Tm sig .pure Γ (.base .val)) (r : CTm (thr 𝔸) Γ k .reg) :
      ax L (.op SEOp.alloc w (.op SEOp.free (.var .z) r.wk.wk)) r P
  /-- `write-free`: `let _ = write(l, w); let _ = free(l); r = let _ = free(l); r` -/
  | writeFree {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : CTm (thr 𝔸) Γ k .reg) :
      ax L (.op SEOp.write (.pair l w) (.op SEOp.free l.wk r.wk.wk)) (.op SEOp.free l r.wk) P
  /-- `commute`: `let x = f(v); let y = g(u); r = let y = g(u); let x = f(v); r`, from
  `Pre_f[v, e] ∗ Pre_g[u, e'] ∗ ⊤` -/
  | commute {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (f g : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (u : Tm sig .pure Γ (sig.esrc g))
      (e : Tm sig .pure Γ ((specs 𝔸).sp f).G) (e' : Tm sig .pure Γ ((specs 𝔸).sp g).G)
      (r : CTm (thr 𝔸) (sig.etrg g :: sig.etrg f :: Γ) k .reg) :
      P.Entails ((liftA (thr 𝔸)
        ((((specs 𝔸).sp f).preAt v e).star (((specs 𝔸).sp g).preAt u e'))).star .top) →
      ax L (.op f v (.op g u.wk r)) (.op g u (.op f v.wk (r.ren Ren.swap))) P
  /-- `alloc-new`: `let x = alloc(w); r = let x = new; let _ = inhale (x ↦ w); r` -/
  | allocNew {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (w : Tm sig .pure Γ (.base .val)) (r : CTm (thr 𝔸) (.base .loc :: Γ) k .reg) :
      ax L (.op SEOp.alloc w r) (.new (.inhale .unit (pt (.var .z) w.wk).wk r.wk)) P
  /-- `free-exhale`: `let y = free(l); r = let y = exhale (l ↦ −); r` -/
  | freeExhale {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (l : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) (.unit :: Γ) k .reg) :
      ax L (.op SEOp.free l r) (.exhale .unit (ptAny l).wk r) P
  /-- `read-observe`: `let x = read(l); r = let x = observe (x : Val. l ↦ x); r` -/
  | readObserve {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (l : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) (.base .val :: Γ) k .reg) :
      ax L (.op SEOp.read l r) (.observe (.base .val) (pt l.wk (.var .z)) r) P
  /-- `write-havoc`: `let _ = write(l, w); havoc (l ↦ −); r = havoc (l ↦ −); r` -/
  | writeHavoc {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : CTm (thr 𝔸) Γ k .reg) :
      ax L (.op SEOp.write (.pair l w) (CTm.havoc (ptAny l.wk) r.wk)) (CTm.havoc (ptAny l) r) P
  /-- `havoc-free`: `havoc (l ↦ −); let _ = free(l); r = let _ = free(l); r` -/
  | havocFree {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (l : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) Γ k .reg) :
      ax L (CTm.havoc (ptAny l) (.op SEOp.free l r.wk)) (.op SEOp.free l r.wk) P

/-- The heap equations are a family of region axioms. -/
example : CAx (thr 𝔸) := ax 𝔸

variable {Γ : Ctx sig} {k : sig.LTy}

/-! ## Values, families and supports -/

theorem val_pair {A B : sig.Ty} (v : Tm sig .pure Γ A) (w : Tm sig .pure Γ B)
    (γ : (model 𝔸).env Γ) :
    (model 𝔸).val (.pair v w) γ = ((model 𝔸).val v γ, (model 𝔸).val w γ) := by
  simp only [Model.val]

/-- A part of `l ↦ w ∗ F` has the cell with the value. -/
theorem val_of_pt {l : Tm sig .pure Γ (.base .loc)} {w : Tm sig .pure Γ (.base .val)}
    {F : CAssn (thr 𝔸) Γ} {γ : (model 𝔸).env Γ} {q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml}
    (hq : q ∈ ((liftA (thr 𝔸) (pt l w)).star F).sat γ) :
    q.1.1.val ((model 𝔸).val l γ) = some ((model 𝔸).val w γ) := by
  obtain ⟨p₀, g, hp, -, hj⟩ := state_mem_star hq
  obtain rfl : p₀ = Heap.single ((model 𝔸).val l γ) ((model 𝔸).val w γ) := hp
  exact Heap.join_val hj (single_val_self _ _)

/-- The family of `l ↦ −` under a variable that it does not use. -/
theorem fam_ptAny_wk (l : Tm sig .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ) :
    ((ptAny (𝔸 := 𝔸) l).wk (A := .unit)).fam γ = ptAnyF ((model 𝔸).val l γ) := rfl

end Std

end SSA
