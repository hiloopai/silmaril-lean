module

public import Silmaril.SSA.KrishnaswamiRevised.Std.AxAgree.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.LawAgree.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Flip.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlong.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/AxAgree.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- **The heap equations**, as region axioms: `ax 𝔸 L r r' P` is an instance
`Γ | k : L ⊢ r = r' : P` of a heap rule of `equations.md` 4.7, or of an axiom of `flip`. -/
inductive axD16 : {Γ : Ctx sigD16} → {k : sigD16.LTy} → LTyRD16 (thrD16 𝔸).parts Γ k →
    CTmD16 (thrD16 𝔸) Γ k .reg → CTmD16 (thrD16 𝔸) Γ k .reg → CAssnD16 (thrD16 𝔸) Γ → Prop
  /-- `read`: `let x = read(l); r = r[w/x]`, from `l ↦ w ∗ ⊤` -/
  | read {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (l : Tm sigD16 .pure Γ (.base .loc)) (w : Tm sigD16 .pure Γ (.base .val))
      (r : CTmD16 (thrD16 𝔸) (.base .val :: Γ) k .reg) :
      P.Entails ((liftAD16 (thrD16 𝔸) (ptD16 l w)).star .top) →
      axD16 L (.op SEOpD16.read l r) (r.subst₁ w) P
  /-- `write-same`: `let _ = write(l, w); r = r`, from `l ↦ w ∗ ⊤` -/
  | writeSame {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (l : Tm sigD16 .pure Γ (.base .loc)) (w : Tm sigD16 .pure Γ (.base .val))
      (r : CTmD16 (thrD16 𝔸) Γ k .reg) :
      P.Entails ((liftAD16 (thrD16 𝔸) (ptD16 l w)).star .top) →
      axD16 L (.op SEOpD16.write (.pair l w) r.wk) r P
  /-- `write-write`: `let _ = write(l, w); let _ = write(l, w'); r = let _ = write(l, w'); r` -/
  | writeWrite {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (l : Tm sigD16 .pure Γ (.base .loc)) (w w' : Tm sigD16 .pure Γ (.base .val))
      (r : CTmD16 (thrD16 𝔸) Γ k .reg) :
      axD16 L (.op SEOpD16.write (.pair l w) (.op SEOpD16.write (.pair l.wk w'.wk) r.wk.wk))
        (.op SEOpD16.write (.pair l w') r.wk) P
  /-- `alloc-write`: `let x = alloc(w); let _ = write(x, w'); r = let x = alloc(w'); r` -/
  | allocWrite {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (w w' : Tm sigD16 .pure Γ (.base .val)) (r : CTmD16 (thrD16 𝔸) (.base .loc :: Γ) k .reg) :
      axD16 L (.op SEOpD16.alloc w (.op SEOpD16.write (.pair (.var .z) w'.wk) r.wk))
        (.op SEOpD16.alloc w' r) P
  /-- `alloc-free`: `let x = alloc(w); let _ = free(x); r = r` -/
  | allocFree {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (w : Tm sigD16 .pure Γ (.base .val)) (r : CTmD16 (thrD16 𝔸) Γ k .reg) :
      axD16 L (.op SEOpD16.alloc w (.op SEOpD16.free (.var .z) r.wk.wk)) r P
  /-- `write-free`: `let _ = write(l, w); let _ = free(l); r = let _ = free(l); r` -/
  | writeFree {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (l : Tm sigD16 .pure Γ (.base .loc)) (w : Tm sigD16 .pure Γ (.base .val))
      (r : CTmD16 (thrD16 𝔸) Γ k .reg) :
      axD16 L (.op SEOpD16.write (.pair l w) (.op SEOpD16.free l.wk r.wk.wk)) (.op SEOpD16.free l r.wk) P
  /-- `commute`: `let x = f(v); let y = g(u); r = let y = g(u); let x = f(v); r`, from
  `Pre_f[v, e] ∗ Pre_g[u, e'] ∗ ⊤` -/
  | commute {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (f g : SEOpD16) (v : Tm sigD16 .pure Γ (sigD16.esrc f)) (u : Tm sigD16 .pure Γ (sigD16.esrc g))
      (e : Tm sigD16 .pure Γ ((specsD16 𝔸).sp f).G) (e' : Tm sigD16 .pure Γ ((specsD16 𝔸).sp g).G)
      (r : CTmD16 (thrD16 𝔸) (sigD16.etrg g :: sigD16.etrg f :: Γ) k .reg) :
      P.Entails ((liftAD16 (thrD16 𝔸)
        ((((specsD16 𝔸).sp f).preAt v e).star (((specsD16 𝔸).sp g).preAt u e'))).star .top) →
      axD16 L (.op f v (.op g u.wk r)) (.op g u (.op f v.wk (r.ren Ren.swap))) P
  /-- `flip-discard`: `let b = flip(); r = r` -/
  | flipDiscard {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (r : CTmD16 (thrD16 𝔸) Γ k .reg) :
      axD16 L (.op SEOpD16.flip .unit r.wk) r P
  /-- `flip-swap`: `r ⊕ r' = r' ⊕ r` -/
  | flipSwap {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (r r' : CTmD16 (thrD16 𝔸) Γ k .reg) :
      axD16 L (CTmD16.choice r r') (CTmD16.choice r' r) P
  /-- `flip-assoc`: `(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)` -/
  | flipAssoc {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (r₁ r₂ r₃ : CTmD16 (thrD16 𝔸) Γ k .reg) :
      axD16 L (CTmD16.choice (CTmD16.choice r₁ r₂) r₃) (CTmD16.choice r₁ (CTmD16.choice r₂ r₃)) P
  /-- `flip-commute`: `let b = flip(); let y = g(u); r = let y = g(u); let b = flip(); r`, for
  any action `g`; no premise -/
  | flipCommute {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (g : SEOpD16) (u : Tm sigD16 .pure Γ (sigD16.esrc g))
      (r : CTmD16 (thrD16 𝔸) (sigD16.etrg g :: .sum .unit .unit :: Γ) k .reg) :
      axD16 L (.op SEOpD16.flip .unit (.op g u.wk r))
        (.op g u (.op SEOpD16.flip .unit (r.ren Ren.swap))) P

variable {Γ : Ctx sigD16} {k : sigD16.LTy}

/-! ## Values, families and supports -/

theorem val_pairD16 {A B : sigD16.Ty} (v : Tm sigD16 .pure Γ A) (w : Tm sigD16 .pure Γ B)
    (γ : (modelD16 𝔸).env Γ) :
    (modelD16 𝔸).val (.pair v w) γ = ((modelD16 𝔸).val v γ, (modelD16 𝔸).val w γ) := by
  simp only [ModelD16.val]

/-- A part of `l ↦ w ∗ F` has the cell with the value. -/
theorem val_of_ptD16 {l : Tm sigD16 .pure Γ (.base .loc)} {w : Tm sigD16 .pure Γ (.base .val)}
    {F : CAssnD16 (thrD16 𝔸) Γ} {γ : (modelD16 𝔸).env Γ} {q : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml}
    (hq : q ∈ ((liftAD16 (thrD16 𝔸) (ptD16 l w)).star F).sat γ) :
    q.1.1.val ((modelD16 𝔸).val l γ) = some ((modelD16 𝔸).val w γ) := by
  obtain ⟨p₀, g, hp, -, hj⟩ := state_mem_starD16 hq
  obtain rfl : p₀ = Heap.single ((modelD16 𝔸).val l γ) ((modelD16 𝔸).val w γ) := hp
  exact Heap.join_val hj (single_val_self _ _)

theorem supports_bind'D16 {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
    {t : (modelD16 𝔸).T X} {κ : X → (modelD16 𝔸).T Y} (ht : Supports (↑D : Set 𝔸) t)
    (hκ : FunSupports (↑D : Set 𝔸) κ) : Supports (↑D : Set 𝔸) (Tree.bind t κ) := by
  have h := Tree.supports_bind ht hκ
  rwa [Set.union_self] at h

/-- The names known support an action at a value of the environment. -/
theorem supports_actDD16 (f : SEOpD16) (v : Tm sigD16 .pure Γ (sigD16.esrc f)) (γ : (modelD16 𝔸).env Γ)
    {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) ((modelD16 𝔸).act f ((modelD16 𝔸).val v γ)) :=
  (modelD16 𝔸).supports_actD f v γ hD

/-- The names known support a `write` of values of the environment. -/
theorem supports_writeDD16 (l : Tm sigD16 .pure Γ (.base .loc)) (w : Tm sigD16 .pure Γ (.base .val))
    (γ : (modelD16 𝔸).env Γ) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸)
      ((modelD16 𝔸).act SEOpD16.write ((modelD16 𝔸).val l γ, (modelD16 𝔸).val w γ)) := by
  have h := supports_actDD16 SEOpD16.write (.pair l w) γ hD
  rwa [val_pairD16] at h

theorem mem_of_valD16 (l : Tm sigD16 .pure Γ (.base .loc)) (γ : (modelD16 𝔸).env Γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) : (modelD16 𝔸).val l γ ∈ D := by
  have h := (supp_valD16 (I := modelD16 𝔸) l γ).trans hD
  rw [supp_name] at h
  exact Finset.singleton_subset_iff.1 h

end Std

end SSA
