module

public import Silmaril.SSA.WitnessElimination.Table.Defs
public import Silmaril.SSA.WitnessElimination.Thms
import Silmaril.Proofs.SSA.WitnessElimination.Fibers
import Silmaril.SSA.WitnessPackets.Fresh.Thms
import Silmaril.SSA.BaseRecordEquality.Argument.Thms

/-! Cut away entire components in Neel Krishnaswami's *ssa-v2*
base equations. See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessElimination.Table.Proofs
open Ref SSA.Std RecordBasis RecordSaturation BaseRuleRepair HandlerChains HeapTypicality
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty} {l : sig.LTy}
    {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P : Assn (model N) (A :: Y :: Γ)} {T : Specs (model N)}
local notation "D" => Der (extended T) (effects N)
local notation "TE" => TypedEquation (extended T) (effects N)

def limit (P : Assn (model N) (A :: Y :: Γ)) (U : Assn (model N) (A :: Γ)) :=
  P.and (U.map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl))

theorem limit_domain {U : Assn (model N) (A :: Γ)} (sub : U.Entails (hidden P)) :
    hidden (limit P U) = U := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext w
  exact ⟨fun ⟨_, _, q⟩ => q, fun h => let ⟨y, a⟩ := sub (γ, x) h; ⟨y, a, h⟩⟩

theorem shrink {Q : Assn (model N) (A :: Y :: Γ)} (sub : Q.Entails P)
    (d : TE L.wk t.wk u.wk (.arr A P .none)) : TE L.wk t.wk u.wk (.arr A Q .none) :=
  let k := SubD.arr sub (Fx.le_refl Fx.none)
  ⟨d.left.subLab k, d.right.subLab k, d.equation.subEq k⟩

theorem core_iff (d : TE L.wk t.wk u.wk (.arr A P .none)) (es : List (Tm sig .pure Γ Y)) :
    D (.eqLab L t u (.arr A (hidden P) .none)) ↔ D (.eqLab L t u (.arr A (core P es) .none)) := by
  refine ⟨fun h => h.subEq (.arr (fun _ _ z => z.1.1) (Fx.le_refl _)), fun e => ?_⟩
  apply (remaining_iff (BaseStructure.heapSubst N) d es).mpr
  let H := hidden P
  let R := remaining P es
  let U := R.and (WitnessViews.remainder P)
  have trim {S V : Assn (model N) (A :: Γ)} (sub : V.Entails H)
      (g : TE L t u (.arr A (hidden (limit P (diff V (spread H S)))) .none))
      (r : D (.eqLab L t u (.arr A (V.and (spread H S)) .none))) :
      D (.eqLab L t u (.arr A V .none)) := by
    have q : (diff V (spread H S)).Entails (hidden P) := fun δ _ p => sub δ p.1
    rw [limit_domain q] at g
    exact WitnessElimination.Proofs.excise sub (d.left.exLab.subLab (.arr sub (Fx.le_refl _)))
      (d.right.exLab.subLab (.arr sub (Fx.le_refl _))) g.equation r
  apply trim (V := R) (S := WitnessViews.clash P) (fun _ _ p => p.1)
  · let B := limit P (diff R (WitnessViews.remainder P))
    apply WitnessViews.exactKey T _ _ (shrink (Q := B) (fun _ _ p => p.1) d)
    · rintro ⟨γ, y⟩ w f p g q x z j k ⟨a, _, no⟩ ⟨b, _⟩
      by_contra ne
      exact no ⟨⟨y, a⟩, p, .inl ⟨y, a, z, Ne.symm ne, q, b, w, f, g, j, k⟩, .refl⟩
    · rintro ⟨γ, x⟩ w f p g q y z j k ⟨a, _, no⟩ ⟨b, _⟩
      by_contra ne
      exact no ⟨⟨y, a⟩, p, .inr ⟨y, a, z, Ne.symm ne, q, b, w, f, g, j, k⟩, .refl⟩
  apply trim (V := U) (S := ambiguous H) (fun _ _ p => p.1.1)
  · apply BaseRecordEquality.ex_recoverable (BaseStructure.heapSubst N) (ε := Fx.one)
      trivial _ (shrink (Q := limit P (diff U (spread H (ambiguous H)))) (fun _ _ p => p.1) d)
    rintro γ w f p g q x z j k ⟨y, a, _, no⟩ ⟨v, b, _⟩
    by_contra ne
    exact no ⟨⟨y, a⟩, p, ⟨⟨y, a⟩, z, Ne.symm ne, q, ⟨v, b⟩, w, f, g, j, k⟩, .refl⟩
  exact e.subEq (.arr (fun _ _ p => ⟨p.1.1, p.1.2, p.2⟩) (Fx.le_refl _))

theorem inhabited (d : TE L.wk t.wk u.wk (.arr A P .none)) (es : List (Tm sig .pure Γ Y))
    (bad : ¬ D (.eqLab L t u (.arr A (hidden P) .none))) :
    ∃ γ x w, w ∈ (core P es).sat (γ, x) := by
  by_contra no
  apply bad ∘ (core_iff d es).mpr
  have empty : (core P es).Entails .bot := fun ⟨γ, x⟩ w p => no ⟨γ, x, w, p⟩
  have sub : SubD (.arr A (hidden P) .none) (.arr A (core P es) .none) :=
    .arr (fun _ _ p => p.1.1) (Fx.le_refl _)
  exact arrow_ext (d.left.exLab.subLab sub) (d.right.exLab.subLab sub)
    (Der.bot.conseq empty) (Der.bot.conseq empty) ((Der.botEq _ _).conseqEq empty)

open WitnessPackets.Fresh Nom

theorem fresh_on_core {b : SBase} {φ : Fx} {P : Assn (model N) (A :: .base b :: Γ)}
    (d : TE L.wk t.wk u.wk (.arr A P φ)) (c : Code N A) (es : List (Tm sig .pure Γ (.base b))) (n : ℕ)
    (h : ∀ γ x w, w ∈ (core P es).sat (γ, x) →
      (∃ y, w ∈ P.sat ((γ, y), x) ∧ ¬ supp (𝔸 := N) y ⊆ supp ((γ, x), w)) ∧
      (exceptions P γ x w).card ≤ n) :
    TE L t u (.arr A (hidden P) φ) := by
  classical
  let Q := limit P (core P es)
  have domain : hidden Q = core P es := limit_domain (fun _ _ p => p.1.1)
  obtain ⟨Z, ok⟩ : ∃ Z, Enough Q Z := by
    apply enough_iff.mpr
    refine ⟨?_, n, ?_⟩
    · rintro γ x w ⟨_, _, p⟩
      obtain ⟨z, q, s⟩ := (h γ x w p).1
      exact ⟨z, ⟨q, p⟩, s⟩
    · rintro γ x w ⟨_, _, p⟩
      apply le_trans (Finset.card_le_card ?_) (h γ x w p).2
      intro k m
      obtain ⟨o, f⟩ := Finset.mem_filter.mp m
      exact Finset.mem_filter.mpr ⟨o, fun ⟨y, s, a⟩ => f ⟨y, s, a, p⟩⟩
  have g : TE L.wk t.wk u.wk (.arr A P .none) := ⟨d.left, d.right, .effEqLab d.equation rfl rfl⟩
  have q := withTable T c ok (shrink (Q := Q) (fun _ _ p => p.1) g)
  rw [domain] at q
  exact ⟨.exLab d.left, .exLab d.right, ((core_iff g es).mpr q.equation).effEqLab rfl rfl⟩

end SSA.WitnessElimination.Table.Proofs
