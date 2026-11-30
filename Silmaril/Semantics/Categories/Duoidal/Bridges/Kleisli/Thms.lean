module

public import Silmaril.Semantics.Categories.Duoidal.Bridges.Kleisli.Defs
import Silmaril.Proofs.Semantics.Categories.Duoidal.Bridges.Kleisli.Laws

/-! # Ordered parallel on the canonical Kleisli Freyd category

Sufficient data from a categorical construction over cartesian types are a
symmetric lax monoidal structure on the monad functor with ordinary functor
`map`, unit `pure ()`, and monotone binary structure map. With monotone
Kleisli composition, the remaining directed condition is the multiplication
comparison `JoinExchange`. A monoidal multiplication with an equality also
supplies that comparison. -/

public section

namespace Silmaril.Elgot.OrderedKleisli

open CategoryTheory

universe u

variable {m : Type u → Type u} [_root_.Monad m] [LawfulMonad m]
variable [∀ A : Type u, Preorder (m A)]
variable (P : ParallelPairing m)

local notation "T" => ofTypeMonad m
local notation "J" => Kleisli.Adjunction.toKleisli T

/-- Naturality of pairing reduces exchange for arbitrary continuations to the
multiplication comparison, and identity continuations give the converse. -/
theorem bind_exchange_iff_join : BindExchange P ↔ JoinExchange P :=
  Proofs.bind_exchange_iff_join P

/-- Equip the canonical Kleisli Freyd category with ordered parallel. The pure
and coherent laws follow from lawful bind and the existing pairing laws. -/
noncomputable def ofParallelPairing (pair_mono : PairMonotone P) (exchange : BindExchange P) :
    FreydCategory.OrderedParallel J :=
  Proofs.ofParallelPairing P pair_mono exchange

/-- The adapter's tensor pairs the results on separate inputs. -/
@[simp] theorem ofParallelPairing_tensor (pair_mono : PairMonotone P) (exchange : BindExchange P)
    {X Y A B : Type u} (f : (J).obj X ⟶ (J).obj Y) (g : (J).obj A ⟶ (J).obj B) :
    (ofParallelPairing P pair_mono exchange).tensor f g = tensor P f g :=
  Proofs.ofParallelPairing_tensor P pair_mono exchange f g

/-- Monotonicity of bind gives the ambient composition law for this hom order. -/
theorem comp_mono (bind_mono : BindMonotone (m := m)) {X Y Z : Kleisli T}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f ≤ f') (hg : g ≤ g') :
    f ≫ g ≤ f' ≫ g' :=
  Proofs.comp_mono bind_mono hf hg

/-- Sharing the input evaluates both branches at the same value. This is the
pairing used by the monadic LetParIter evaluator before transport along its
chosen product equivalence. -/
theorem par_apply (pair_mono : PairMonotone P) (exchange : BindExchange P)
    {R A B : Type u} (f : (J).obj R ⟶ (J).obj A) (g : (J).obj R ⟶ (J).obj B) (r : R) :
    ((ofParallelPairing P pair_mono exchange).par f g).of r = P.pair (f.of r) (g.of r) :=
  Proofs.par_apply P pair_mono exchange f g r

end Silmaril.Elgot.OrderedKleisli
