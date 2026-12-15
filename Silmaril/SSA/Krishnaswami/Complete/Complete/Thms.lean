module

public import Silmaril.SSA.Krishnaswami.Complete.Complete.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Complete.Complete

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Complete.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

open Tm

namespace Syn

/-- The key lemma: every term denotes itself.  In the term model, `Γ ⊢ a : A` denotes the class
of `den a p = let y = a[unpackAt p]; enc y`, where `p : Syn.ctx Γ` is the one variable,
`unpackAt p` sends each variable `x` of `Γ` to `dec (proj x)⟨p⟩`, and `enc`, `dec` mediate
between a type and the object it denotes.

Each clause is `den_step` applied to the binding rule of the term former, followed by the β-rule
of the type concerned; the clause for `iter` uses uniformity (with the pure map `enc`) and
let-iter. -/
theorem interp_eq : {Γ : Ctx S} → {A : S.Ty} → (a : Tm S .imp Γ A) →
    (interp S).interp a = kmk (den a (.var .z)) :=
  @proof_interp_eq S

/-- Substituting the tuple of the variables in the denotation of a term gives the term back,
encoded: `den a (pack Γ) ≈ let y = a; enc y`. -/
theorem den_pack {Γ : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) :
    Eqv (den a (pack Γ)) ((enc A).app a) :=
  proof_den_pack a

/-- The pure half of the key lemma (proofs.md §9.4, "`⟦v⟧ₚ = v°` in `𝒮` for pure `v`"): in the
term model a pure term `Γ ⊢ v : A` denotes the map of `𝒮` that is the class of `enc (v[unpackAt p])`.
It follows from `interp_eq` for the subsumption of `v`, since a map of `𝒮` is a class of pure
terms under `≈` of their subsumptions. -/
theorem interpP_eq {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) :
    (interp S).interpP v = mk ((enc A).inst (v.subst (unpackAt (.var .z)))) :=
  proof_interpP_eq v

/-- A term is recovered from its encoding: `let z = (let y = a; enc y); dec z ≈ a`.  Uses
let-assoc, let-β, `dec_enc` and let-η. -/
theorem dec_app_enc_app {Γ : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) :
    Eqv ((dec A).app ((enc A).app a)) a :=
  proof_dec_app_enc_app a

/-- Completeness for the term model: two terms with the same denotation in the term model are
provably equal.  With soundness, the term model is fully abstract for provable equality. -/
theorem interp_eq_iff {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} :
    (interp S).interp a = (interp S).interp a' ↔ a ≈ a' :=
  proof_interp_eq_iff

end Syn

/-- Completeness of λ_iter: two terms with the same denotation in every indexed Elgot Freyd
category (in universe 0), under every interpretation of the signature, are provably equal. -/
theorem Eqv.complete {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A}
    (h : ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (K : IndexedElgotFreyd.{0} V) (I : Interp S K), I.interp a = I.interp a') : a ≈ a' :=
  Syn.interp_eq_iff.1 (h (Syn S) (Syn.K S) (Syn.interp S))

/-- Soundness and completeness of λ_iter: provable equality is equality of denotations in all
indexed Elgot Freyd categories (in universe 0) under all interpretations. -/
theorem Eqv.iff_interp {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} :
    a ≈ a' ↔ ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (K : IndexedElgotFreyd.{0} V) (I : Interp S K), I.interp a = I.interp a' :=
  ⟨fun h _ _ _ _ _ I => I.sound h, Eqv.complete⟩

/-- λ_iter is complete for the family of all models in universe 0. -/
theorem iterComplete_models :
    IterComplete (S := S) (ι := IterModel S) (fun m => m.K) (fun m => m.I) :=
  fun _ _ h => Eqv.complete fun V _ _ _ K I => h ⟨V, K, I⟩

/-- λ_lab is complete for the family of all models in universe 0, by `complete_iff`. -/
theorem labComplete_models :
    LabComplete (S := S) (ι := IterModel S) (fun m => m.K) (fun m => m.I) :=
  (complete_iff _ _).1 iterComplete_models

/-- Completeness of λ_lab: two label terms or regions with the same denotation in every indexed
Elgot Freyd category (in universe 0), under every interpretation, are provably equal. -/
theorem LEqv.complete {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P}
    (h : ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (K : IndexedElgotFreyd.{0} V) (I : Interp S K), I.interpL u = I.interpL u') : LEqv u u' :=
  labComplete_models u u' fun m => h m.V m.K m.I

/-- Soundness and completeness of λ_lab. -/
theorem LEqv.iff_interp {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} :
    LEqv u u' ↔ ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (K : IndexedElgotFreyd.{0} V) (I : Interp S K), I.interpL u = I.interpL u' :=
  ⟨fun h _ _ _ _ _ I => I.sound_lab h, LEqv.complete⟩

/-- Completeness of λ_lab for the term model alone: `complete_iff` for the one-element family
consisting of the term model. -/
theorem Syn.interpL_eq_iff {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} :
    (Syn.interp S).interpL u = (Syn.interp S).interpL u' ↔ LEqv u u' :=
  Syn.proof_interpL_eq_iff

end SSA
