module

public import Silmaril.SSA.KrishnaswamiDec16.Std.AxAgree.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.LawAgree.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Flip.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/AxAgree.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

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
inductive ax9BA : {Γ : Ctx sigD16} → {ξ : Comp Γ} → {k : sigD16.LTy} → LTyRD16 (thrD16 𝔸).parts Γ k →
    CTm9BA (thrD16 𝔸) Γ ξ k .reg → CTm9BA (thrD16 𝔸) Γ ξ k .reg → CAssnD16 (thrD16 𝔸) Γ → Prop
  /-- `read`: `let x = read(l); r = r[w/x]`, from `l ↦ w ∗ ⊤` -/
  | read {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {P : CAssnD16 (thrD16 𝔸) Γ}
      (l : Tm sigD16 .pure ξ.ctx (.base .loc)) (w : Tm sigD16 .pure ξ.ctx (.base .val))
      (r : CTm9BA (thrD16 𝔸) (.base .val :: Γ) ξ.c k .reg) :
      P.Entails ((liftAD16 (thrD16 𝔸) (ptD16 l.lg w.lg)).star .top) →
      ax9BA L (.op SEOpD16.read l r) (r.subst₁ w) P
  /-- `write-same`: `let _ = write(l, w); r = r`, from `l ↦ w ∗ ⊤` -/
  | writeSame {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
      {P : CAssnD16 (thrD16 𝔸) Γ}
      (l : Tm sigD16 .pure ξ.ctx (.base .loc)) (w : Tm sigD16 .pure ξ.ctx (.base .val))
      (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg) :
      P.Entails ((liftAD16 (thrD16 𝔸) (ptD16 l.lg w.lg)).star .top) →
      ax9BA L (.op SEOpD16.write (.pair l w) r.wk) r P
  /-- `write-write`: `let _ = write(l, w); let _ = write(l, w'); r = let _ = write(l, w'); r` -/
  | writeWrite {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
      {P : CAssnD16 (thrD16 𝔸) Γ}
      (l : Tm sigD16 .pure ξ.ctx (.base .loc)) (w w' : Tm sigD16 .pure ξ.ctx (.base .val))
      (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg) :
      ax9BA L (.op SEOpD16.write (.pair l w) (.op SEOpD16.write (.pair l.wk w'.wk) r.wk.wk))
        (.op SEOpD16.write (.pair l w') r.wk) P
  /-- `alloc-write`: `let x = alloc(w); let _ = write(x, w'); r = let x = alloc(w'); r` -/
  | allocWrite {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
      {P : CAssnD16 (thrD16 𝔸) Γ}
      (w w' : Tm sigD16 .pure ξ.ctx (.base .val)) (r : CTm9BA (thrD16 𝔸) (.base .loc :: Γ) ξ.c k .reg) :
      ax9BA L (.op SEOpD16.alloc w (.op SEOpD16.write (.pair (.var .z) w'.wk) r.wk))
        (.op SEOpD16.alloc w' r) P
  /-- `alloc-free`: `let x = alloc(w); let _ = free(x); r = r` -/
  | allocFree {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
      {P : CAssnD16 (thrD16 𝔸) Γ}
      (w : Tm sigD16 .pure ξ.ctx (.base .val)) (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg) :
      ax9BA L (.op SEOpD16.alloc w (.op SEOpD16.free (.var .z) r.wk.wk)) r P
  /-- `write-free`: `let _ = write(l, w); let _ = free(l); r = let _ = free(l); r` -/
  | writeFree {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
      {P : CAssnD16 (thrD16 𝔸) Γ}
      (l : Tm sigD16 .pure ξ.ctx (.base .loc)) (w : Tm sigD16 .pure ξ.ctx (.base .val))
      (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg) :
      ax9BA L (.op SEOpD16.write (.pair l w) (.op SEOpD16.free l.wk r.wk.wk)) (.op SEOpD16.free l r.wk) P
  /-- `commute`: `let x = f(v); let y = g(u); r = let y = g(u); let x = f(v); r`, from
  `Pre_f[v, e] ∗ Pre_g[u, e'] ∗ ⊤` -/
  | commute {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
      {P : CAssnD16 (thrD16 𝔸) Γ}
      (f g : SEOpD16) (v : Tm sigD16 .pure ξ.ctx (sigD16.esrc f)) (u : Tm sigD16 .pure ξ.ctx (sigD16.esrc g))
      (e : Tm sigD16 .pure Γ ((specsD16 𝔸).sp f).G) (e' : Tm sigD16 .pure Γ ((specsD16 𝔸).sp g).G)
      (r : CTm9BA (thrD16 𝔸) (sigD16.etrg g :: sigD16.etrg f :: Γ) ξ.c.c k .reg) :
      P.Entails ((liftAD16 (thrD16 𝔸)
        ((((specsD16 𝔸).sp f).preAt v.lg e).star (((specsD16 𝔸).sp g).preAt u.lg e'))).star .top) →
      ax9BA L (.op f v (.op g u.wk r)) (.op g u (.op f v.wk (r.ren MRen.swap9BA))) P
  /-- `flip-discard`: `let b = flip(); r = r` -/
  | flipDiscard {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
      {P : CAssnD16 (thrD16 𝔸) Γ}
      (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg) :
      ax9BA L (.op SEOpD16.flip .unit r.wk) r P
  /-- `flip-swap`: `r ⊕ r' = r' ⊕ r` -/
  | flipSwap {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
      {P : CAssnD16 (thrD16 𝔸) Γ}
      (r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg) :
      ax9BA L (CTm9BA.choice r r') (CTm9BA.choice r' r) P
  /-- `flip-assoc`: `(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)` -/
  | flipAssoc {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
      {P : CAssnD16 (thrD16 𝔸) Γ}
      (r₁ r₂ r₃ : CTm9BA (thrD16 𝔸) Γ ξ k .reg) :
      ax9BA L (CTm9BA.choice (CTm9BA.choice r₁ r₂) r₃) (CTm9BA.choice r₁ (CTm9BA.choice r₂ r₃)) P
  /-- `flip-commute`: `let b = flip(); let y = g(u); r = let y = g(u); let b = flip(); r`, for
  any action `g`; no premise -/
  | flipCommute {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
      {P : CAssnD16 (thrD16 𝔸) Γ}
      (g : SEOpD16) (u : Tm sigD16 .pure ξ.ctx (sigD16.esrc g))
      (r : CTm9BA (thrD16 𝔸) (sigD16.etrg g :: .sum .unit .unit :: Γ) ξ.c.c k .reg) :
      ax9BA L (.op SEOpD16.flip .unit (.op g u.wk r))
        (.op g u (.op SEOpD16.flip .unit (r.ren MRen.swap9BA))) P

end Std

end SSA
