module

public import Silmaril.SSA.FixIgnores.Defs
import Silmaril.Proofs.SSA.FixIgnores.Deterministic
import Silmaril.Proofs.SSA.FixIgnores.General
import Silmaril.Proofs.SSA.FixIgnores.Nonblocking

/-! # Neel Krishnaswami’s fix-ignores rule, theory §5.5 (M9) -/

@[expose] public section

namespace Silmaril.SSA.FixIgnores

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {A : S.Ty}

/-- At most one substate of any whole can satisfy the assertion. -/
theorem precise_iff (Q : Assn I Γ) :
    Precise Q ↔ ∀ γ (p q u v w : W), p ∈ Q.sat γ → q ∈ Q.sat γ →
      Join u p w → Join v q w → p = q :=
  Proofs.precise_iff Q

/-- Havoc changes the state and preserves the argument. -/
theorem den_hv (Q : Assn I (A :: Γ)) (t : RTm I Γ l (.lab (.arr A))) (γ : I.env Γ) (x : I.ty A) :
    (hv Q t).den γ x = Tree.bind ((entry Q).den γ x) (t.den γ) :=
  Proofs.den_hv Q t γ x

/-- Havoc is placed only on the recursive arm. -/
theorem den_onBack (Q : Assn I (A :: Γ)) (t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A)))
    (γ : I.env Γ) :
    (onBack Q t).den γ = fun x => Tree.bind (t.den γ x) (Machine.hat ((entry Q).den γ)) :=
  Proofs.den_onBack Q t γ

/-- A successful refill preserves the label argument and replaces a Q-part
without changing the remainder of the state. -/
theorem entry_remainder {Q : Assn I (A :: Γ)} (hW1 : NomSepAlg.W1 𝔸 W) (hd : Precise Q)
    {γ : I.env Γ} {x z : I.ty A} {w v : W} {B : Finset 𝔸}
    (hex : I.M.Exits ((entry Q).den γ x) w B z v) :
    z = x ∧ ∃ u p q, Join u p w ∧ Join u q v ∧ p ∈ Q.sat (γ, x) ∧ q ∈ Q.sat (γ, x) ∧
      supp (𝔸 := 𝔸) q ⊆ supp γ ∪ supp x ∪ B :=
  Proofs.entry_remainder hW1 hd hex

/-- The effect supplied by the exhale and inhale rules lacks nb. -/
theorem havoc_effect_not_nb (ε : Fx) : ¬ (Fx.detNb.both (Fx.none.both ε)).nb :=
  fun h => h.2.1

section Divergence

open Machine

universe u
variable {α : Type*} [DecidableEq α] [Infinite α] {Ω : Type u} [NomSepAlg α Ω]
    {S₀ : ActSig.{u}} [∀ a, Nominal α (S₀.Arg a)] [∀ a, Nominal α (S₀.Ret a)]
    {M : Machine α S₀ Ω} {X Y Z : Type u} [Nominal α X] [Nominal α Y] [Nominal α Z]
    {c : X → Tree S₀.R (Y ⊕ X)} {d : Z → Tree S₀.R (Y ⊕ Z)} {m : X → Tree S₀.R Z}
    {K : Set (Y × Ω)} {U : Set (X × Ω)} {V : Set (Z × Ω)} {D : Finset α} {g : Ω}

/-- A sufficient condition for general §3.11 simulation at one frame.
At each admissible successor of the state map, one target round must
reproduce the observations of the source round with the map on its back edge. -/
theorem simulate_each (H : M.SimHyp c d m K U V g D) (hK : Supports (↑D : Set α) K)
    (each : ∀ x w, M.SimGood U g x w → ∀ B z v, M.Exits (m x) w B z v → Disjoint B D →
      M.out (Tree.bind (c x) (hat m)) w = M.out (d z) v)
    {x : X} (hx : supp x ⊆ D) {h w : Ω} (hh : (x, h) ∈ U) (hj : Join h g w) :
    M.out (Tree.dagger c x) w = M.out (Tree.bind (m x) (Tree.dagger d)) w :=
  H.out_eq hK (Proofs.step_each H each) hx hh hj

end Divergence

variable {m : Mode} {ε : Fx} {L : LTyR I Γ l}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
include hE hI hW1 hW2

/-- M9(a). The mode, including totality, is preserved. Effects are forgotten. -/
theorem valid_hv {P Q : Assn I (A :: Γ)} {t : RTm I Γ l (.lab (.arr A))} (hd : Precise Q)
    (ht : ValidLab m L t (.arr A (P.star Q) ε)) :
    ValidLab m L (hv Q t) (.arr A (P.star Q) Fx.none) :=
  Proofs.valid_hv hE hI hW1 hW2 hd ht

variable {P Q : Assn I (A :: Γ)} {K : LTyR I Γ k}
    {u : RTm I Γ l (.lab (.arr A))} {s : RTm I Γ l (.lab k)}
    {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}

/-- The entire substituted stoup has the original label type in either
mode. In particular, the substitution is total. -/
theorem valid_back (m : Mode) (hd : Precise Q) :
    ValidLab m (.prod K (inv P Q)) (.pair (.fst .stoup) (hv Q (.snd .stoup)))
      (.prod K (inv P Q)) :=
  Proofs.valid_back hE hI hW1 hW2 m hd

/-- Substitution on the back edge preserves partial typing. -/
theorem typ_onBack (hd : Precise Q) (ht : TypLab (.prod K (inv P Q)) t (inv P Q)) :
    TypLab (.prod K (inv P Q)) (onBack Q t) (inv P Q) :=
  Proofs.typ_onBack hE hI hW1 hW2 hd ht

/-- A typed body that starts with precise havoc satisfies the one-round
premise. Its back edge may change the argument, and its refill may branch. -/
theorem premise_hv (hd : Precise Q) (ht : TypLab (.prod K (inv P Q)) t (inv P Q)) :
    AgreeLab (onBack Q (hv Q t)) (hv Q (onBack Q (hv Q t))) (inv P Q) :=
  Proofs.premise_hv hE hI hW1 hW2 hd ht

/-- No run of the change of state faults, blocks or diverges on the framed invariant. -/
theorem entry_total (hd : Precise Q) (γ : I.env Γ) (x : I.ty A) :
    I.M.TripleTotal ((entry Q).den γ x) ((inv P Q).at γ x) ((inv P Q).post γ) :=
  Proofs.entry_total hE hI hW1 hW2 hd γ x

/-- Semantic nonblocking on every frame, independently of the effect predicate. -/
theorem entry_nonblocking (hd : Precise Q) (γ : I.env Γ) (x : I.ty A)
    {h g w : W} (hh : h ∈ (inv P Q).at γ x) (hj : Join h g w) :
    ¬ I.M.Blocked ((entry Q).den γ x) w :=
  ((entry_total hE hI hW1 hW2 hd γ x).2 h hh g w hj).2

/-- Two precise havocs at the entry of a typed label agree with one. -/
theorem hv_idem (hd : Precise Q) (hu : TypLab L u (inv P Q)) :
    AgreeLab (hv Q (hv Q u)) (hv Q u) (inv P Q) :=
  Proofs.hv_idem hE hI hW1 hW2 hd hu

variable (hd : Precise Q)
include hd

/-- Semantic nb, including the support bound on the local state after refill. -/
theorem entry_nb (γ : I.env Γ) (x : I.ty A) :
    I.M.Nb (supp γ ∪ supp x) ((entry Q).den γ x) ((inv P Q).at γ x) :=
  Proofs.entry_nb hE hI hW1 hW2 hd γ x

/-- A sound stronger effect for the isolated havoc label in the model. -/
theorem entry_valid_nb : ValidLab .tot ((inv P Q).set Fx.one) (entry Q)
    ((inv P Q).set ⟨False, False, True⟩) :=
  validLab_one_iff.mpr fun γ x => ⟨entry_total hE hI hW1 hW2 hd γ x,
    False.elim, False.elim, fun _ => entry_nb hE hI hW1 hW2 hd γ x⟩

/-- Theory §3.11(ii) for the actual change of state. The modified body
has an exit or divergence, without a syntactic nb premise. -/
theorem simulate_det {m : Mode} {φ : Fx}
    (ht : ValidLab m ((LTyR.prod K (inv P Q)).set Fx.one) t ((inv P Q).set φ))
    (det : φ.det) (eq : AgreeLab (onBack Q t) (hv Q (onBack Q t)) (inv P Q))
    (γ : I.env Γ) (x : I.ty A) :
    I.M.Agree (Tree.dagger (t.den γ) x)
      (Tree.bind ((entry Q).den γ x) (Tree.dagger ((onBack Q t).den γ))) ((inv P Q).at γ x) :=
  Proofs.simulate_det hE hI hW1 hW2 hd ht det eq γ x

/-- M9(b). The result includes both endpoint typings and agreement on every frame. -/
theorem fix_ignores_det {m : Mode} {φ : Fx}
    (hs : TypLab L s K)
    (ht : ValidLab m ((LTyR.prod K (inv P Q)).set Fx.one) t ((inv P Q).set φ))
    (det : φ.det) (eq : AgreeLab (onBack Q t) (hv Q (onBack Q t)) (inv P Q)) :
    EqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q) :=
  Proofs.fix_ignores_det hE hI hW1 hW2 hd hs ht det eq

omit hW2 in
/-- Havoc followed by any label has the same outcomes at the source and
at each of the concrete successors of the havoc. -/
theorem out_reset (t : RTm I Γ l (.lab (.arr A))) {γ : I.env Γ}
    {x z : I.ty A} {w v : W} {B : Finset 𝔸} (ex : I.M.Exits ((entry Q).den γ x) w B z v) :
    I.M.out ((hv Q t).den γ x) w = I.M.out ((hv Q t).den γ z) v :=
  Proofs.out_reset hE hI hW1 hd t ex

/-- New simulation for precise havoc. Neither loop needs to be deterministic. -/
theorem simulate (ht : TypLab (.prod K (inv P Q)) t (inv P Q))
    (eq : AgreeLab (onBack Q t) (hv Q (onBack Q t)) (inv P Q))
    (γ : I.env Γ) (x : I.ty A) :
    I.M.Agree (Tree.dagger (t.den γ) x)
      (Tree.bind ((entry Q).den γ x) (Tree.dagger ((onBack Q t).den γ))) ((inv P Q).at γ x) :=
  Proofs.simulate hE hI hW1 hW2 hd ht eq γ x

/-- Semantic fix-ignores for partial, possibly nondeterministic loops.
There is no effect, progress, termination or syntactic derivability premise. -/
theorem fix_ignores (hs : TypLab L s K) (ht : TypLab (.prod K (inv P Q)) t (inv P Q))
    (eq : AgreeLab (onBack Q t) (hv Q (onBack Q t)) (inv P Q)) :
    EqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q) :=
  Proofs.fix_ignores hE hI hW1 hW2 hd hs ht eq

end Silmaril.SSA.FixIgnores
