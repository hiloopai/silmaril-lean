module

public import Mathlib.Order.Hom.BoundedLattice
public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms

/-!
# Guarded indexed Elgot Freyd categories

Neel Krishnaswami, `lab-assertions-ideas.md` §§6.4–5, Target A.
This presentation fixes the pure category and assertion oracle.
Computation terms are in the indexed combinator language of
Krishnaswami's `SSA.IndexedElgotFreyd`.
-/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.Abstract

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
universe u v w z
variable (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- Assertion classes, substitution, existential quantification along
first projections and equality tests for pure maps. -/
structure Tests where
  Pred : V → Type w
  [boolean (Δ) : BooleanAlgebra (Pred Δ)]
  pull {Γ Δ : V} : (Γ ⟶ Δ) → BoundedLatticeHom (Pred Δ) (Pred Γ)
  pull_id {Δ : V} (p : Pred Δ) : pull (𝟙 Δ) p = p
  pull_comp {Γ Δ A : V} (u : Γ ⟶ Δ) (v : Δ ⟶ A) (p : Pred A) :
    pull (u ≫ v) p = pull u (pull v p)
  ex {Δ A : V} : Pred (Δ ⊗ A) → Pred Δ
  adj {Δ A : V} (p : Pred (Δ ⊗ A)) (q : Pred Δ) : ex p ≤ q ↔ p ≤ pull (fst Δ A) q
  baseChange {Γ Δ A : V} (u : Γ ⟶ Δ) (p : Pred (Δ ⊗ A)) :
    pull u (ex p) = ex (pull (u ▷ A) p)
  same {Δ A : V} : (Δ ⟶ A) → (Δ ⟶ A) → Pred Δ
  same_refl {Δ A : V} (v : Δ ⟶ A) : same v v = ⊤
  same_pull {Γ Δ A : V} (u : Γ ⟶ Δ) (v w : Δ ⟶ A) :
    pull u (same v w) = same (u ≫ v) (u ≫ w)
  subst {Δ A : V} (v w : Δ ⟶ A) (p : Pred A) :
    same v w ⊓ pull v p = same v w ⊓ pull w p

attribute [instance] Tests.boolean

variable {V} (G : Tests.{u,v,w} V) (Op : V → V → Type w)

def Tests.all {Δ A : V} (p : G.Pred (Δ ⊗ A)) : G.Pred Δ := (G.ex pᶜ)ᶜ

/-- The invariant premise tests returns to the loop header. Faults are
propagated unchanged. This law makes no claim of safety. -/
structure Model where
  K : IndexedElgotFreyd.{z} V
  call {Δ A : V} : Op Δ A → K.Hom Δ A
  gate {Δ A : V} : G.Pred Δ → K.Hom Δ A → K.Hom Δ A
  top {Δ A : V} (f : K.Hom Δ A) : gate ⊤ f = f
  meet {Δ A : V} (p q : G.Pred Δ) (f : K.Hom Δ A) :
    gate p (gate q f) = gate (p ⊓ q) f
  empty {Δ A : V} (f g : K.Hom Δ A) : gate ⊥ f = gate ⊥ g
  union {Δ A : V} (p q : G.Pred Δ) (f g : K.Hom Δ A)
    (hp : gate p f = gate p g) (hq : gate q f = gate q g) :
    gate (p ⊔ q) f = gate (p ⊔ q) g
  witness {Δ A B : V} (p : G.Pred (Δ ⊗ A)) (f g : K.Hom Δ B)
    (h : gate p (K.reidx (fst Δ A) f) = gate p (K.reidx (fst Δ A) g)) :
    gate (G.ex p) f = gate (G.ex p) g
  subst {Γ Δ A : V} (u v : Γ ⟶ Δ) (f : K.Hom Δ A) :
    gate (G.same u v) (K.reidx u f) = gate (G.same u v) (K.reidx v f)
  reidx_gate {Γ Δ A : V} (u : Γ ⟶ Δ) (p : G.Pred Δ) (f : K.Hom Δ A) :
    K.reidx u (gate p f) = gate (G.pull u p) (K.reidx u f)
  gate_bind {Δ A B : V} (p : G.Pred Δ) (f : K.Hom Δ A) (g : K.Hom (Δ ⊗ A) B) :
    K.bind (gate p f) g = gate p (K.bind f g)
  invariant {Δ A B : V} (p : G.Pred (Δ ⊗ A)) (f : K.Hom (Δ ⊗ A) (B ⊕ₒ A))
    (h : gate p f = gate p (K.bind f (K.case
      (K.pure (snd (Δ ⊗ A) B ≫ Distributive.inl B A))
      (gate (G.pull (fst Δ A ▷ A) p) (K.pure (snd (Δ ⊗ A) A ≫ Distributive.inr B A)))))) :
    gate p (K.iter f) = gate p (K.iter (gate p f))

/-- Free computation trees over an indexed collection of primitives.
Contexts, pure maps and predicates already incorporate the oracle. -/
inductive Code : V → V → Type (max u v w)
  | call {Δ A : V} : Op Δ A → Code Δ A
  | gate {Δ A : V} : G.Pred Δ → Code Δ A → Code Δ A
  | reidx {Γ Δ A : V} : (Γ ⟶ Δ) → Code Δ A → Code Γ A
  | pure {Δ A : V} : (Δ ⟶ A) → Code Δ A
  | bind {Δ A B : V} : Code Δ A → Code (Δ ⊗ A) B → Code Δ B
  | branch {Δ A B C : V} : Code (Δ ⊗ A) C → Code (Δ ⊗ B) C → Code (Δ ⊗ (A ⊕ₒ B)) C
  | abort {Δ C : V} : Code (Δ ⊗ 𝟘_ V) C
  | iter {Δ A B : V} : Code (Δ ⊗ A) (B ⊕ₒ A) → Code (Δ ⊗ A) B

/-- Additional equations, e.g. pre/post guard instances for instructions. -/
structure Theory where
  laws : ∀ {Δ A : V}, Code G Op Δ A → Code G Op Δ A → Prop

variable {G Op}

def eval (M : Model G Op) : {Δ A : V} → Code G Op Δ A → M.K.Hom Δ A
  | _, _, .call i => M.call i
  | _, _, .gate p f => M.gate p (eval M f)
  | _, _, .reidx u f => M.K.reidx u (eval M f)
  | _, _, .pure v => M.K.pure v
  | _, _, .bind f g => M.K.bind (eval M f) (eval M g)
  | _, _, .branch f g => M.K.case (eval M f) (eval M g)
  | _, _, .abort => M.K.abort
  | _, _, .iter f => M.K.iter (eval M f)

def Models (M : Model G Op) (T : Theory G Op) : Prop :=
  ∀ {Δ A : V} (f g : Code G Op Δ A), T.laws f g → eval M f = eval M g

/-- Derivability by congruence, Krishnaswami's rules (R), (F1–5),
(E1–4), and the §6.4 guard rules. Premises of conditional rules
are themselves derivations. -/
inductive Der (T : Theory G Op) : {Δ A : V} → Code G Op Δ A → Code G Op Δ A → Prop
  | given {Δ A : V} {f g : Code G Op Δ A} : T.laws f g → Der T f g
  | refl {Δ A : V} (f : Code G Op Δ A) : Der T f f
  | symm {Δ A : V} {f g : Code G Op Δ A} : Der T f g → Der T g f
  | trans {Δ A : V} {f g h : Code G Op Δ A} : Der T f g → Der T g h → Der T f h
  | gate {Δ A : V} (p : G.Pred Δ) {f g : Code G Op Δ A} : Der T f g → Der T (.gate p f) (.gate p g)
  | reidx {Γ Δ A : V} (u : Γ ⟶ Δ) {f g : Code G Op Δ A} : Der T f g → Der T (.reidx u f) (.reidx u g)
  | bind {Δ A B : V} {f f' : Code G Op Δ A} {g g' : Code G Op (Δ ⊗ A) B} :
    Der T f f' → Der T g g' → Der T (.bind f g) (.bind f' g')
  | branch {Δ A B C : V} {f f' : Code G Op (Δ ⊗ A) C} {g g' : Code G Op (Δ ⊗ B) C} :
    Der T f f' → Der T g g' → Der T (.branch f g) (.branch f' g')
  | iter {Δ A B : V} {f g : Code G Op (Δ ⊗ A) (B ⊕ₒ A)} : Der T f g → Der T (.iter f) (.iter g)
  | reidx_id {Δ A : V} (f : Code G Op Δ A) :
    Der T (.reidx (𝟙 Δ) f) f
  | reidx_comp {Δ'' Δ' Δ A : V} (u' : Δ'' ⟶ Δ') (u : Δ' ⟶ Δ) (f : Code G Op Δ A) :
    Der T (.reidx (u' ≫ u) f) (.reidx u' (.reidx u f))
  | reidx_pure {Δ' Δ A : V} (u : Δ' ⟶ Δ) (v : Δ ⟶ A) :
    Der T (.reidx u (.pure v)) (.pure (u ≫ v))
  | pure_bind {Δ A B : V} (v : Δ ⟶ A) (g : Code G Op (Δ ⊗ A) B) :
    Der T (.bind (.pure v) g) (.reidx (lift (𝟙 Δ) v) g)
  | bind_pure {Δ A : V} (f : Code G Op Δ A) :
    Der T (.bind f (.pure (snd Δ A))) f
  | bind_assoc {Δ A B C : V} (f : Code G Op Δ A) (g : Code G Op (Δ ⊗ A) B)
    (h : Code G Op (Δ ⊗ B) C) :
    Der T (.bind (.bind f g) h) (.bind f (.bind g (.reidx (fst Δ A ▷ B) h)))
  | reidx_bind {Δ' Δ A B : V} (u : Δ' ⟶ Δ) (f : Code G Op Δ A) (g : Code G Op (Δ ⊗ A) B) :
    Der T (.reidx u (.bind f g)) (.bind (.reidx u f) (.reidx (u ▷ A) g))
  | inl_case {Δ A B C : V} (g₁ : Code G Op (Δ ⊗ A) C) (g₂ : Code G Op (Δ ⊗ B) C) :
    Der T (.reidx (Δ ◁ Distributive.inl A B) (.branch g₁ g₂)) g₁
  | inr_case {Δ A B C : V} (g₁ : Code G Op (Δ ⊗ A) C) (g₂ : Code G Op (Δ ⊗ B) C) :
    Der T (.reidx (Δ ◁ Distributive.inr A B) (.branch g₁ g₂)) g₂
  | case_ext {Δ A B C : V} (g g' : Code G Op (Δ ⊗ (A ⊕ₒ B)) C)
    (hl : Der T (.reidx (Δ ◁ Distributive.inl A B) g) (.reidx (Δ ◁ Distributive.inl A B) g'))
    (hr : Der T (.reidx (Δ ◁ Distributive.inr A B) g) (.reidx (Δ ◁ Distributive.inr A B) g')) :
    Der T g g'
  | abort_ext {Δ C : V} (g g' : Code G Op (Δ ⊗ 𝟘_ V) C) :
    Der T g g'
  | reidx_iter {Δ' Δ A B : V} (u : Δ' ⟶ Δ) (g : Code G Op (Δ ⊗ A) (B ⊕ₒ A)) :
    Der T (.reidx (u ▷ A) (.iter g)) (.iter (.reidx (u ▷ A) g))
  | iter_fix {Δ A B : V} (g : Code G Op (Δ ⊗ A) (B ⊕ₒ A)) :
    Der T (.iter g)
      (.bind g (.branch (.pure (snd (Δ ⊗ A) B)) (.reidx (fst Δ A ▷ A) (.iter g))))
  | iter_bind {Δ A B C : V} (g : Code G Op (Δ ⊗ A) (B ⊕ₒ A)) (h : Code G Op (Δ ⊗ B) C) :
    Der T (.bind (.iter g) (.reidx (fst Δ A ▷ B) h))
      (.iter (.bind g (.branch
        (.bind (.reidx (fst Δ A ▷ B) h) (.pure (snd ((Δ ⊗ A) ⊗ B) C ≫ Distributive.inl C A)))
        (.pure (snd (Δ ⊗ A) A ≫ Distributive.inr C A)))))
  | iter_codiag {Δ A B : V} (g : Code G Op (Δ ⊗ A) ((B ⊕ₒ A) ⊕ₒ A)) :
    Der T (.iter (.iter g))
      (.iter (.bind g (.pure (Distributive.case (snd (Δ ⊗ A) (B ⊕ₒ A))
        (snd (Δ ⊗ A) A ≫ Distributive.inr B A)))))
  | iter_unif {Δ A A' B : V} (h : Δ ⊗ A ⟶ A') (g : Code G Op (Δ ⊗ A) (B ⊕ₒ A))
    (g' : Code G Op (Δ ⊗ A') (B ⊕ₒ A'))
    (hyp : Der T (.bind g (.branch (.pure (snd (Δ ⊗ A) B ≫ Distributive.inl B A'))
        (.pure (fst Δ A ▷ A ≫ h ≫ Distributive.inr B A'))))
      (.reidx (lift (fst Δ A) h) g')) :
    Der T (.iter g) (.reidx (lift (fst Δ A) h) (.iter g'))
  | top {Δ A : V} (f : Code G Op Δ A) :
    Der T (.gate ⊤ f) f
  | meet {Δ A : V} (p q : G.Pred Δ) (f : Code G Op Δ A) :
    Der T (.gate p (.gate q f)) (.gate (p ⊓ q) f)
  | empty {Δ A : V} (f g : Code G Op Δ A) :
    Der T (.gate ⊥ f) (.gate ⊥ g)
  | union {Δ A : V} (p q : G.Pred Δ) (f g : Code G Op Δ A)
    (hp : Der T (.gate p f) (.gate p g)) (hq : Der T (.gate q f) (.gate q g)) :
    Der T (.gate (p ⊔ q) f) (.gate (p ⊔ q) g)
  | witness {Δ A B : V} (p : G.Pred (Δ ⊗ A)) (f g : Code G Op Δ B)
    (h : Der T (.gate p (.reidx (fst Δ A) f)) (.gate p (.reidx (fst Δ A) g))) :
    Der T (.gate (G.ex p) f) (.gate (G.ex p) g)
  | subst {Γ Δ A : V} (u v : Γ ⟶ Δ) (f : Code G Op Δ A) :
    Der T (.gate (G.same u v) (.reidx u f)) (.gate (G.same u v) (.reidx v f))
  | reidx_gate {Γ Δ A : V} (u : Γ ⟶ Δ) (p : G.Pred Δ) (f : Code G Op Δ A) :
    Der T (.reidx u (.gate p f)) (.gate (G.pull u p) (.reidx u f))
  | gate_bind {Δ A B : V} (p : G.Pred Δ) (f : Code G Op Δ A) (g : Code G Op (Δ ⊗ A) B) :
    Der T (.bind (.gate p f) g) (.gate p (.bind f g))
  | invariant {Δ A B : V} (p : G.Pred (Δ ⊗ A)) (f : Code G Op (Δ ⊗ A) (B ⊕ₒ A))
    (h : Der T (.gate p f)
      (.gate p (.bind f (.branch
      (.pure (snd (Δ ⊗ A) B ≫ Distributive.inl B A))
      (.gate (G.pull (fst Δ A ▷ A) p) (.pure (snd (Δ ⊗ A) A ≫ Distributive.inr B A))))))) :
    Der T (.gate p (.iter f)) (.gate p (.iter (.gate p f)))

end Silmaril.SSA.AssertionIdeas.Abstract
