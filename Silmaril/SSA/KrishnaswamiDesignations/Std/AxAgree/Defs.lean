module

public import Silmaril.SSA.Krishnaswami9BA.Std.AxAgree.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Flip.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Fml.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/AxAgree.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- **The heap equations**, as region axioms: `ax 𝔸 L r r' P` is an instance
`Γ | k : L ⊢ r = r' : P` of a heap rule of `equations.md` 4.7, or of an axiom of `flip`. -/
inductive ax : {Γ : Ctx sigD16} → {ξ : Comp Γ} → {k : sigD16.LTy} → LTyR (thr 𝔸).parts Γ k →
    CTm (thr 𝔸) Γ ξ k .reg → CTm (thr 𝔸) Γ ξ k .reg → CAssn (thr 𝔸) Γ → Prop
  /-- `read`: `let x = read(l); r = r[w/x]`, from `l ↦ w ∗ ⊤` -/
  | read {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
      (l : Tm sigD16 .pure ξ.ctx (.base .loc)) (w : Tm sigD16 .pure ξ.ctx (.base .val))
      (r : CTm (thr 𝔸) (.base .val :: Γ) ξ.c k .reg) :
      P.Entails ((liftA (thr 𝔸) (pt l.lg w.lg)).star .top) →
      ax L (.op SEOpD16.read l r) (r.subst₁ w) P
  /-- `write-same`: `let _ = write(l, w); r = r`, from `l ↦ w ∗ ⊤` -/
  | writeSame {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {P : CAssn (thr 𝔸) Γ}
      (l : Tm sigD16 .pure ξ.ctx (.base .loc)) (w : Tm sigD16 .pure ξ.ctx (.base .val))
      (r : CTm (thr 𝔸) Γ ξ k .reg) :
      P.Entails ((liftA (thr 𝔸) (pt l.lg w.lg)).star .top) →
      ax L (.op SEOpD16.write (.pair l w) r.wk) r P
  /-- `write-write`: `let _ = write(l, w); let _ = write(l, w'); r = let _ = write(l, w'); r` -/
  | writeWrite {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {P : CAssn (thr 𝔸) Γ}
      (l : Tm sigD16 .pure ξ.ctx (.base .loc)) (w w' : Tm sigD16 .pure ξ.ctx (.base .val))
      (r : CTm (thr 𝔸) Γ ξ k .reg) :
      ax L (.op SEOpD16.write (.pair l w) (.op SEOpD16.write (.pair l.wk w'.wk) r.wk.wk))
        (.op SEOpD16.write (.pair l w') r.wk) P
  /-- `alloc-write`: `let x = alloc(w); let _ = write(x, w'); r = let x = alloc(w'); r` -/
  | allocWrite {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {P : CAssn (thr 𝔸) Γ}
      (w w' : Tm sigD16 .pure ξ.ctx (.base .val)) (r : CTm (thr 𝔸) (.base .loc :: Γ) ξ.c k .reg) :
      ax L (.op SEOpD16.alloc w (.op SEOpD16.write (.pair (.var .z) w'.wk) r.wk))
        (.op SEOpD16.alloc w' r) P
  /-- `alloc-free`: `let x = alloc(w); let _ = free(x); r = r` -/
  | allocFree {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {P : CAssn (thr 𝔸) Γ}
      (w : Tm sigD16 .pure ξ.ctx (.base .val)) (r : CTm (thr 𝔸) Γ ξ k .reg) :
      ax L (.op SEOpD16.alloc w (.op SEOpD16.free (.var .z) r.wk.wk)) r P
  /-- `write-free`: `let _ = write(l, w); let _ = free(l); r = let _ = free(l); r` -/
  | writeFree {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {P : CAssn (thr 𝔸) Γ}
      (l : Tm sigD16 .pure ξ.ctx (.base .loc)) (w : Tm sigD16 .pure ξ.ctx (.base .val))
      (r : CTm (thr 𝔸) Γ ξ k .reg) :
      ax L (.op SEOpD16.write (.pair l w) (.op SEOpD16.free l.wk r.wk.wk)) (.op SEOpD16.free l r.wk) P
  /-- `commute`: `let x = f(v); let y = g(u); r = let y = g(u); let x = f(v); r`, from
  `Pre_f[v, e] ∗ Pre_g[u, e'] ∗ ⊤` -/
  | commute {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {P : CAssn (thr 𝔸) Γ}
      (f g : SEOpD16) (v : Tm sigD16 .pure ξ.ctx (sigD16.esrc f)) (u : Tm sigD16 .pure ξ.ctx (sigD16.esrc g))
      (e : Tm sigD16 .pure Γ ((specs 𝔸).sp f).G) (e' : Tm sigD16 .pure Γ ((specs 𝔸).sp g).G)
      (r : CTm (thr 𝔸) (sigD16.etrg g :: sigD16.etrg f :: Γ) ξ.c.c k .reg) :
      P.Entails ((liftA (thr 𝔸)
        ((((specs 𝔸).sp f).preAt v.lg e).star (((specs 𝔸).sp g).preAt u.lg e'))).star .top) →
      ax L (.op f v (.op g u.wk r)) (.op g u (.op f v.wk (r.ren MRen.swap9BA))) P
  /-- `flip-discard`: `let b = flip(); r = r` -/
  | flipDiscard {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {P : CAssn (thr 𝔸) Γ}
      (r : CTm (thr 𝔸) Γ ξ k .reg) :
      ax L (.op SEOpD16.flip .unit r.wk) r P
  /-- `flip-swap`: `r ⊕ r' = r' ⊕ r` -/
  | flipSwap {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {P : CAssn (thr 𝔸) Γ}
      (r r' : CTm (thr 𝔸) Γ ξ k .reg) :
      ax L (CTm.choice r r') (CTm.choice r' r) P
  /-- `flip-assoc`: `(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)` -/
  | flipAssoc {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {P : CAssn (thr 𝔸) Γ}
      (r₁ r₂ r₃ : CTm (thr 𝔸) Γ ξ k .reg) :
      ax L (CTm.choice (CTm.choice r₁ r₂) r₃) (CTm.choice r₁ (CTm.choice r₂ r₃)) P
  /-- `flip-commute`: `let b = flip(); let y = g(u); r = let y = g(u); let b = flip(); r`, for
  any action `g`; no premise -/
  | flipCommute {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {P : CAssn (thr 𝔸) Γ}
      (g : SEOpD16) (u : Tm sigD16 .pure ξ.ctx (sigD16.esrc g))
      (r : CTm (thr 𝔸) (sigD16.etrg g :: .sum .unit .unit :: Γ) ξ.c.c k .reg) :
      ax L (.op SEOpD16.flip .unit (.op g u.wk r))
        (.op g u (.op SEOpD16.flip .unit (r.ren MRen.swap9BA))) P

variable {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

/-! ## Values, families and supports -/

theorem val_pair {A B : sigD16.Ty} (v : Tm sigD16 .pure Γ A) (w : Tm sigD16 .pure Γ B)
    (γ : (model 𝔸).env Γ) :
    (model 𝔸).val (.pair v w) γ = ((model 𝔸).val v γ, (model 𝔸).val w γ) := by
  simp only [Interpretation.val]

/-- A part of `l ↦ w ∗ F` has the cell with the value. -/
theorem val_of_pt {l : Tm sigD16 .pure Γ (.base .loc)} {w : Tm sigD16 .pure Γ (.base .val)}
    {F : CAssn (thr 𝔸) Γ} {γ : (model 𝔸).env Γ} {q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml}
    (hq : q ∈ ((liftA (thr 𝔸) (pt l w)).star F).sat γ) :
    q.1.1.val ((model 𝔸).val l γ) = some ((model 𝔸).val w γ) := by
  obtain ⟨p₀, g, hp, -, hj⟩ := state_mem_star hq
  obtain rfl : p₀ = Heap.single ((model 𝔸).val l γ) ((model 𝔸).val w γ) := hp
  exact Heap.join_val hj (single_val_self _ _)

theorem supports_bind' {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
    {t : (model 𝔸).T X} {κ : X → (model 𝔸).T Y} (ht : Supports (↑D : Set 𝔸) t)
    (hκ : FunSupports (↑D : Set 𝔸) κ) : Supports (↑D : Set 𝔸) (Tree.bind t κ) := by
  have h := Tree.supports_bind ht hκ
  rwa [Set.union_self] at h

/-- The names known support an action at a value of the environment. -/
theorem supports_actD (f : SEOpD16) (v : Tm sigD16 .pure Γ (sigD16.esrc f)) (γ : (model 𝔸).env Γ)
    {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) ((model 𝔸).act f ((model 𝔸).val v γ)) :=
  (model 𝔸).supports_actD f v γ hD

/-- The names known support a `write` of values of the environment. -/
theorem supports_writeD (l : Tm sigD16 .pure Γ (.base .loc)) (w : Tm sigD16 .pure Γ (.base .val))
    (γ : (model 𝔸).env Γ) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸)
      ((model 𝔸).act SEOpD16.write ((model 𝔸).val l γ, (model 𝔸).val w γ)) := by
  have h := supports_actD SEOpD16.write (.pair l w) γ hD
  rwa [val_pair] at h

theorem mem_of_val (l : Tm sigD16 .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) : (model 𝔸).val l γ ∈ D := by
  have h := (supp_val (I := (model 𝔸).toInterpretation) l γ).trans hD
  rw [supp_name] at h
  exact Finset.singleton_subset_iff.1 h

end SC.Std

end SSA.Designated
