module

public import Silmaril.Logic.Isabelle.HOL.Native.Product.Thms
public import Silmaril.Logic.Lem.Core.Library.Thms

@[expose] public section

/-! # Products in the Isabelle representation

Embeddings suffice for pairing, projections and equality. Quantifying over
the entire predicate type would include values outside the product. -/

namespace Silmaril.Logic.Lem.ToIsabelle.Basic

open HOLLight (Carrier)
open Isabelle.HOL.Native

universe u
variable {X Y : Type} {A B : Carrier.{u}}

/-- May be iterated for nested products, without identifying the product
with the full function space. -/
noncomputable def pairEmbedding (e : X ↪ A.val) (f : Y ↪ B.val) :
    X × Y ↪ (A → B → Carrier.bool.{u}) :=
  (e.prodMap f).trans ((Product.equiv A B).toEmbedding.trans (Function.Embedding.subtype _))

variable {T : Core.TypeModel} {n d : Nat} {δ : Core.TyEnv n} {γ : Core.Ctx n d}
  (xs : Core.Env δ γ) {a b : Core.Ty n} {sig : HOLLight.Signature}
  {Γ : List HOLLight.Ty} {N : HOLLight.Model.{u} sig} {ρ : HOLLight.TypeValuation.{u}}
  {ν : HOLLight.FreeEnv N ρ} {η : HOLLight.BoundEnv N ρ Γ} {C D : HOLLight.Ty}
  (hc : C.WellFormed sig.tyOps) (hd : D.WellFormed sig.tyOps)
  (e : Core.Val δ a ↪ (HOLLight.Value N ρ C).val) (f : Core.Val δ b ↪ (HOLLight.Value N ρ D).val)

open HOLLight (Eval)
open Core

theorem pair_eval {x y : HOLLight.Tm} {s : Core.Val δ a} {t : Core.Val δ b}
    (hx : Eval N ρ ν η x C (e s)) (hy : Eval N ρ ν η y D (f t)) :
    Eval N ρ ν η (.app (.app (Product.pairQuote.{u} (Γ := Γ) hc hd).term x) y)
      (Product.predTy C D) (pairEmbedding e f ((Data.pair a b).eval Data.model δ xs s t)) :=
  .app (.app ((Product.pairQuote hc hd).eval N ρ ν η) hx) hy

variable {p : HOLLight.Tm} {z : Core.Val δ (.prod a b)}
    (hp : Eval N ρ ν η p (Product.predTy C D) (pairEmbedding e f z))

include hp in
theorem fst_eval :
    Eval N ρ ν η (.app (Product.fstQuote.{u} (Γ := Γ) hc hd).term p)
      C (e ((Data.fst a b).eval Data.model δ xs z)) :=
  Product.fst_rep _ _ (e z.1) (f z.2) ▸ Eval.app ((Product.fstQuote hc hd).eval N ρ ν η) hp

include hp in
theorem snd_eval :
    Eval N ρ ν η (.app (Product.sndQuote.{u} (Γ := Γ) hc hd).term p)
      D (f ((Data.snd a b).eval Data.model δ xs z)) :=
  Product.snd_rep _ _ (e z.1) (f z.2) ▸ Eval.app ((Product.sndQuote hc hd).eval N ρ ν η) hp

end Silmaril.Logic.Lem.ToIsabelle.Basic
