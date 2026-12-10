module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.Product
import Mathlib.Tactic.DSimpPercent
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Basic.Equality

@[expose] public section

/-! # Componentwise pair comparison

Lem selects structural equality for `pairEqual` on Isabelle. Its
`pairEqualBy` has no Isabelle replacement. This quotation implements
the componentwise algorithm explicitly, for any two comparators. -/

namespace Silmaril.Logic.Lem.ToIsabelle.Basic

open Isabelle.HOL.Native
open HOLLight
open HOLLight.Shallow (Quote)
open HOLLight.Shallow.Quote (app bvar lam)

universe u

def cmpTy (a : Ty) : Ty := .arr a (.arr a .bool)

variable (A B : Carrier.{u})

noncomputable def pairBy (f : A → A → Carrier.bool.{u}) (g : B → B → Carrier.bool.{u})
    (p q : A → B → Carrier.bool.{u}) : Carrier.bool.{u} :=
  Carrier.conj (f (Product.fst A B p) (Product.fst A B q)) (g (Product.snd A B p) (Product.snd A B q))

def pairByQuote {sig : Signature} {Γ : List Ty} {a b : Ty}
    (ha : a.WellFormed sig.tyOps) (hb : b.WellFormed sig.tyOps) :
    Quote.{u} sig Γ (.arr (cmpTy a) (.arr (cmpTy b) (cmpTy (Product.predTy a b))))
      (fun M ρ _ _ => pairBy (Value M ρ a) (Value M ρ b)) := dsimp% only [lam, app, andQuote]
  let P := Product.predTy a b
  let hp : P.WellFormed sig.tyOps := ⟨ha, hb, trivial⟩
  let hf : (cmpTy a).WellFormed sig.tyOps := ⟨ha, ha, trivial⟩
  let hg : (cmpTy b).WellFormed sig.tyOps := ⟨hb, hb, trivial⟩
  let Δ := P :: P :: cmpTy b :: cmpTy a :: Γ
  let p := bvar (Γ := Δ) 1 rfl hp
  let q := bvar (Γ := Δ) 0 rfl hp
  let left := Product.fstQuote (Γ := Δ) ha hb
  let right := Product.sndQuote (Γ := Δ) ha hb
  let x := app (app (bvar 3 rfl hf) (app left p)) (app left q)
  let y := app (app (bvar 2 rfl hg) (app right p)) (app right q)
  lam hf (lam hg (lam hp (lam hp (andQuote x y))))

theorem pairBy_rep (f : A → A → Carrier.bool.{u}) (g : B → B → Carrier.bool.{u})
    (a x : A) (b y : B) :
    pairBy A B f g (Product.rep A B a b) (Product.rep A B x y) = Carrier.conj (f a x) (g b y) := by
  simp only [pairBy, Product.fst_rep, Product.snd_rep]

/-- Exact Boolean output on encoded inputs. The supplied functions
need only implement the two source comparisons on the respective images. -/
theorem pairBy_value {X Y : Type} (i : X ↪ A.val) (j : Y ↪ B.val)
    {f : A → A → Carrier.bool.{u}} {g : B → B → Carrier.bool.{u}}
    {l : X → X → Bool} {r : Y → Y → Bool}
    (hf : ∀ x y, f (i x) (i y) = .up (l x y))
    (hg : ∀ x y, g (j x) (j y) = .up (r x y)) (p q : X × Y) :
    pairBy A B f g (pairEmbedding i j p) (pairEmbedding i j q) =
      .up (l p.1 q.1 && r p.2 q.2) := by
  apply Carrier.bool_ext
  erw [pairBy_rep, Carrier.truth_conj, hf, hg]
  simp only [Carrier.Truth, Bool.and_eq_true]

/-- Replacing the componentwise algorithm by equality is sound on the
representing subset when the components recognize equality. -/
theorem pairBy_eq (a x : A) (b y : B) :
    pairBy A B (Carrier.eq A) (Carrier.eq B) (Product.rep A B a b) (Product.rep A B x y) =
      Carrier.eq (Product.space A B) (Product.rep A B a b) (Product.rep A B x y) := by
  apply Carrier.bool_ext
  rw [pairBy_rep, Carrier.truth_conj, Carrier.truth_eq, Carrier.truth_eq, Carrier.truth_eq, Product.rep_inj]

/-- Conversely, agreement on all represented pairs forces *both*
comparators to be equality. Both factor carriers are nonempty. -/
theorem pairBy_eq_iff (f : A → A → Carrier.bool.{u}) (g : B → B → Carrier.bool.{u}) :
    (∀ a x b y, pairBy A B f g (Product.rep A B a b) (Product.rep A B x y) =
      Carrier.eq (Product.space A B) (Product.rep A B a b) (Product.rep A B x y)) ↔
      f = Carrier.eq A ∧ g = Carrier.eq B :=
  ⟨fun h => Proofs.components fun a x b y => by
    rw [← Carrier.truth_conj, ← pairBy_rep, h, Carrier.truth_eq, Product.rep_inj],
   fun ⟨hf, hg⟩ => hf ▸ hg ▸ pairBy_eq A B⟩

/-- A comparator that ignores one coordinate accepts unequal pairs. -/
example (a : A) :
    let p := Product.rep A Carrier.bool a (.up false)
    let q := Product.rep A Carrier.bool a (.up true)
    Carrier.Truth (pairBy A Carrier.bool (Carrier.eq A) (fun _ _ => Carrier.truth) p q) ∧ p ≠ q := by
  dsimp only
  rw [pairBy_rep, Carrier.truth_conj, Carrier.truth_eq, ne_eq, Product.rep_inj]
  exact ⟨⟨rfl, Carrier.truth_truth⟩, fun h => Bool.false_ne_true (congrArg ULift.down h.2)⟩

end Silmaril.Logic.Lem.ToIsabelle.Basic
