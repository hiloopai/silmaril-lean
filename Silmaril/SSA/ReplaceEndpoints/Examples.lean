module

public import Silmaril.SSA.ReplaceEndpoints.Thms

/-! One-name replacement and arbitrary vectors in the original judgment. -/

public section
open SSA SSA.Nom SSA.SepAlg SSA.Ref SSA.ReplaceEndpoints SSA.BaseStructure

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {A : S.Ty} {l : S.LTy}
  {E : EffAlg I} {sg : Specs I} {L : LTyR I Γ l} {Q : Assn I (A :: .base I.loc :: Γ)} {P F : Assn I Γ}
  {r : RTm I (A :: Γ) l .reg} {c : RTm I Γ (.arr A) .reg} {ε : E.E Γ} {η : E.E (A :: Γ)}

/-- The implementation premise cannot fail at all grades. -/
example (hc : Der sg E (.reg .tot (.arr A (hidden Q) .one) c P ε))
    (hr : Der sg E (.reg .part L.wk r ((hidden Q).star F.wk) η)) :
    ∃ δ, Der sg E (.reg .part L (.slet (.lam r) c) (P.star F) δ) :=
  ⟨_,implementation hc hr⟩

section Heap
open SSA.Std VectorTypicality
variable {Δ : Ctx sig} {B : sig.Ty} {k : sig.LTy}
  {T : Specs (model N)} {K : LTyR (model N) Δ k} {X Y : Assn (model N) Δ}
  {p : RTm (model N) Δ (.arr B) .reg} {u : RTm (model N) (B :: Δ) k .reg}
  {α β : Fx}

/-- Both partial typings at the printed assertions, for every vector length. -/
example {H : Post N Δ B} {n : ℕ} (hx : HeapTypicality.Exact X)
    (hp : Der T (HeapTypicality.effects N) (.reg .tot (.arr B (H.hidden n) .one) p X α))
    (hu : On T (HeapTypicality.effects N) Standard.NoInv (.reg .part K.wk u ((H.hidden n).star Y.wk) β)) :
    Der T (HeapTypicality.effects N) (.reg .part K (.slet (.lam u) p) (X.star Y) (α.both β)) ∧
    Der T (HeapTypicality.effects N) (.reg .part K (specThen n X H u) (X.star Y) Fx.none) :=
  ⟨compose (E := HeapTypicality.effects N) (δ := β) hp.forgetReg (toDer hu) (Fx.le_refl _), vector_noInv hx hu⟩

/-- Recover the caller's composed grade on the specification by eq-effect,
after obtaining the original equation with both partial typings. -/
example {H : Assn (model N) (B :: .base .loc :: Δ)} (hx : HeapTypicality.Exact X) (hh : NoChoice H)
    (hp : Der T (HeapTypicality.effects N) (.reg .tot (.arr B (hidden H) .one) p X α)) (hn : α.nb)
    (hu : On T (HeapTypicality.effects N) Standard.NoInv (.reg .part K.wk u ((hidden H).star Y.wk) β)) :
    Der T (HeapTypicality.effects N) (.reg .part K (statement X H u) (X.star Y) (α.both β)) :=
  (one_noInv hx hu).eqEffectReg (derive hp hn hx hh (Standard.loose_reg hu)).symmReg
    (compose (E := HeapTypicality.effects N) (δ := β) hp.forgetReg (toDer hu) (Fx.le_refl _))

end Heap
