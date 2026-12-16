module

public import Silmaril.SSA.RecordObstruction.Defs
import Silmaril.Proofs.SSA.RecordObstruction.Slice

/-!
# Restrictions on countermodels for meet and existential label equations

New proofs about Neel Krishnaswami's original base calculus. See the
[guide](README.md) for the source, assumptions and unresolved cases.
-/

public section
namespace SSA.RecordObstruction
open Ref Nom BaseStructure BaseRuleRepair
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}

/-- An exact criterion for refining the inputs to a cover with disjoint framed domains.
This is the criterion for the two-way observation used in the proof. -/
theorem split_iff (P Q : Assn I Γ) :
    (∀ γ, ¬ Crosses (P.sat γ) (Q.sat γ)) ↔
    ∃ R T : Assn I Γ, R.Entails P ∧ T.Entails Q ∧ (P.or Q).Entails (R.or T) ∧
      ∀ γ, Disjoint ((R.star .top).sat γ) ((T.star .top).sat γ) :=
  Proofs.split_iff P Q

/-- A meet countermodel needs a crossing at one fixed environment, record entry and argument. -/
theorem meet_failure_requires_crossing (g : EffectSubst E)
    (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N)
    (f : ¬ Der Sg E (.eqLab L t u (M.meet N))) :
    ∃ γ x, Crosses (M.at γ x) (N.at γ x) := by
  by_contra hn
  exact f (Proofs.separated g d e (fun γ x h => hn ⟨γ, x, h⟩))

/-- The equation itself is derivable whenever there is no crossing. -/
theorem no_crossing (g : EffectSubst E)
    (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N)
    (h : ∀ γ x, ¬ Crosses (M.at γ x) (N.at γ x)) :
    Der Sg E (.eqLab L t u (M.meet N)) :=
  Proofs.separated g d e h

/-- An existential separation with a domain covered by two definable witness
values forces a crossing between their fibers. The witness sort is arbitrary. -/
theorem ex_failure_requires_crossing {Z : S.Ty} {F : LTyR I (Z :: Γ) k} (g : EffectSubst E)
    (d : TypedEquation Sg E L.wk t.wk u.wk F)
    (f : ¬ Der Sg E (.eqLab L t u F.ex)) (a b : Tm S .pure Γ Z)
    (cover : ∀ γ x, F.ex.at γ x ⊆ F.at (γ, I.val a γ) x ∪ F.at (γ, I.val b γ) x) :
    ∃ γ x, Crosses (F.at (γ, I.val a γ) x) (F.at (γ, I.val b γ) x) :=
  Proofs.ex_failure_requires_crossing g d f a b cover

/-- Construct the existential counterexample explicitly from a meet counterexample. -/
theorem tag_failure (g : EffectSubst E)
    (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N)
    (f : Separation Sg E L t u (M.meet N)) :
    TypedEquation Sg E L.wk t.wk u.wk (tagged M N) ∧ Separation Sg E L t u (tagged M N).ex :=
  ⟨Proofs.tagged_eq g d e, Proofs.transfer Proofs.hide f⟩

/-- Equivalence for each fixed pair of terms, stoup, context, model and signature.
Both sides require the partial typings of every equation, including the failed conclusion. -/
theorem failure_iff (g : EffectSubst E) :
    (∃ M N, TypedEquation Sg E L t u M ∧ TypedEquation Sg E L t u N ∧
      Separation Sg E L t u (M.meet N)) ↔
    (∃ F : LTyR I (Bit :: Γ) k, TypedEquation Sg E L.wk t.wk u.wk F ∧
      Separation Sg E L t u F.ex) :=
  Proofs.failure_iff g

omit [Infinite 𝔸] in
/-- Two domains promising distinct contents at the same heap address cannot cross. -/
theorem different_contents {X Y : Set (Heap 𝔸)} {a : 𝔸} {v w : Val 𝔸}
    (hx : ∀ p ∈ X, p.val a = some v) (hy : ∀ p ∈ Y, p.val a = some w)
    (ne : v ≠ w) : ¬ Crosses X Y :=
  Proofs.different_contents hx hy ne

end SSA.RecordObstruction
