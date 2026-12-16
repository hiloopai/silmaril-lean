module

public import Silmaril.SSA.StandardReset.Defs
public import Silmaril.SSA.AddressSimulation.Validity.Thms
import Silmaril.Proofs.SSA.StandardReset.Limit
import Silmaril.Proofs.SSA.StandardReset.Triangle

/-! # The local and loop equations in Neel Krishnaswami's M9

New results for the fixed standard heap. The local removal equation is
underivable in general. The test proving this cannot refute the loop rule.
See the [comparison](../../../docs/projects/compilers/ssa-v2/comparisons/standard-reset.md).
-/

public section
namespace SSA.StandardReset
open Nom SepAlg Machine Ref ResetSimulation Silmaril.SSA.FixIgnores
open scoped Pointwise

/-- Invariant of every derivation with the unchanged standard contracts,
equation table and effects. -/
theorem respects {j} (d : Der sg E j) : Test j := Proofs.respects d

/-- Each nominal infinite execution is possible with either initial bit,
and an auxiliary divergent execution projects to a nominal one. -/
theorem divergence_iff {X : Type} [Nominal ℕ X] (c : I.T X) (w : W) (i : Bool) :
    aux.Diverges c (.at w i) ↔ I.M.Diverges c w :=
  ⟨Proofs.divergence_projects,fun h => Proofs.divergence_lifts h i⟩

section Absorption
variable {Γ : Ctx sig} {T : sig.Ty} {l : sig.LTy} {P Q : Assn I (T :: Γ)}
  {u : RTm I Γ l (.lab (.arr T))} {L N : LTyR I Γ l}
  {γ : I.env Γ} {x : I.ty T} {w : W} {φ : Fx} {π : Pred}

/-- Necessary condition on every finite exit of a label absorbing a
spread reset. In particular, take the modified round of M9 for the label. -/
theorem must_mark (d : Der sg E (.eqLab L u (hv Q u) (inv P Q)))
    (sp : Spread (Q.sat (γ,x))) (hw : World.at w false ∈ pre ((inv P Q).at γ x))
    {D y v} (he : aux.Exits (u.den γ x) (.at w false) D y v) : ∃ r, v = .at r true :=
  Proofs.must_mark d sp hw he

/-- With ro, det or nb, absorption forces possible divergence and excludes
every finite return on these inputs, even with an arbitrary heap frame. -/
theorem absorption_forces_divergence {m : Mode}
    (typed : Der sg E (.lab m N u ((inv P Q).set φ))) (effect : φ.has π)
    (d : Der sg E (.eqLab L u (hv Q u) (inv P Q)))
    (sp : Spread (Q.sat (γ,x))) {a g : W} (ha : a ∈ (inv P Q).at γ x) (hj : Join a g w) :
    I.M.Diverges (u.den γ x) w ∧ ∀ o, ¬ I.M.ExitsTo (u.den γ x) w o :=
  Proofs.absorption_forces_divergence typed effect d sp ha hj

/-- No total deterministic change of state can be proved to absorb this
reset. The codomain and output contracts can be arbitrary. -/
theorem no_total_absorption
    (typed : Der sg E (.lab .tot N u ((inv P Q).set φ))) (effect : φ.has π)
    (sp : Spread (Q.sat (γ,x))) (hw : w ∈ (inv P Q).at γ x) :
    ¬ Der sg E (.eqLab L u (hv Q u) (inv P Q)) :=
  Proofs.no_total_absorption typed effect sp hw

/-- Failure of the local obligation in AddressSimulation.fix_endpoints. -/
theorem not_removal (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (sp : Spread (Q.sat (γ,x))) (hw : w ∈ (inv P Q).at γ x) :
    ¬ Der sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)) :=
  Proofs.not_removal hq sp hw

end Absorption

theorem precise : Silmaril.SSA.FixIgnores.Precise triangle := Proofs.precise

theorem spread {a b c : ℕ} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    Spread (cycle a b c) := Proofs.spread ab bc ca

theorem inhabited : edge 0 1 ∈ M.at sample .unit := Proofs.inhabited

/-- Both terms of the local equation have derivable partial typings. -/
theorem defined : Der sg E (.lab .part K (hv triangle drop) M) ∧ Der sg E (.lab .part K drop M) :=
  ⟨ResourceLaws.hv_of_typed (BaseStructure.heapSubst ℕ) precise Std.supp_punit Proofs.typed_drop,
    Proofs.typed_drop⟩

/-- Semantic validity and syntactic failure at the same inhabited contract. -/
theorem separation : EqLab K (hv triangle drop) drop M ∧
    ¬ Der sg E (.eqLab K (hv triangle drop) drop M) :=
  ⟨AddressSimulation.absorption_valid .emp triangle Std.equivariant Std.noInvent Heap.w1 Std.w2 precise,
    Proofs.triangle_fails⟩

section Square
variable {Ω X Y Z : Type} [NomSepAlg ℕ Ω] [Nominal ℕ X] [Nominal ℕ Y] [Nominal ℕ Z]
  {B : Machine ℕ I.sig Ω} {c d : X → I.T (Y ⊕ X)} {m : X → I.T X}
  {K : Set (Y × Ω)} {J : Set (X × Ω)} {g : Ω} {D : Finset ℕ} {s : Y → I.T Z}

/-- Exact condition for the unhandled simulation at one framed input.
No effect test is assumed. The source and target share an invariant. -/
theorem simulation_iff (H : B.SimHyp c d m K J J g D) (ks : Supports (↑D : Set ℕ) K)
    {x : X} (hx : supp x ⊆ D) {h w : Ω} (hh : (x,h) ∈ J) (hj : Join h g w) :
    B.out (Tree.dagger c x) w = B.out ((m x).bind (Tree.dagger d)) w ↔
    (B.Diverges (Tree.dagger c x) w → B.Diverges ((m x).bind (Tree.dagger d)) w) :=
  Proofs.simulation_iff H ks hx hh hj

/-- An interpretation separating the actual loops while respecting the
framed square and idempotence must lose a divergence in the simulation.
The witness may use another argument or frame. -/
theorem lost_divergence (hs : FunSupports (↑D : Set ℕ) s)
    (square : ∀ g F, D ⊆ F → supp g ⊆ F → B.SimHyp c d m K J J g F)
    (ks : Supports (↑D : Set ℕ) K)
    (idem : ∀ x, B.Agree ((m x).bind m) (m x) {w | (x,w) ∈ J})
    {x : X} (diff : ¬ B.Agree ((Tree.dagger c x).bind s)
      ((m x).bind fun y => (Tree.dagger c y).bind s) {w | (x,w) ∈ J}) :
    ∃ y g v, B.SimGood J g y v ∧ B.Diverges (Tree.dagger c y) v ∧
      ¬ B.Diverges ((m y).bind (Tree.dagger d)) v :=
  Proofs.lost_divergence hs square ks idem diff

end Square

/-- The printed premise forces the test to accept the actual loop equation,
for every handler. This conclusion is agreement in the test alone. -/
theorem cannot_separate {Γ : Ctx sig} {T : sig.Ty} {k l : sig.LTy} {K : LTyR I Γ k}
    {P Q : Assn I (T :: Γ)} {t : RTm I Γ (.prod k (.arr T)) (.lab (.arr T))}
    {s : RTm I Γ l (.lab k)} {L : LTyR I Γ l}
    (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (p : Der sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Test (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) :=
  Proofs.cannot_separate hq p

end SSA.StandardReset
