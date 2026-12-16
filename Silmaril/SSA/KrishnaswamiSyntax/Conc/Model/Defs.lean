module

public import Silmaril.SSA.KrishnaswamiBridge.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Model.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- The interpretation with the types and the pure instructions of `I`, at the states `K`.  No
field of an interpretation names its states. -/
@[reducible]
def Interpretation.restate (I : Interpretation 𝔸 S W) (K : Type) [NomSepAlg 𝔸 K] :
    Interpretation 𝔸 S K where
  base := I.base
  nom := I.nom
  pop := I.pop
  pop_smul := I.pop_smul
  loc := I.loc
  ofName := I.ofName
  ofName_smul := I.ofName_smul
  flip := I.flip

/-- The base type `b` is a type of names, in an interpretation. -/
structure NameTy (J : Interpretation 𝔸 S W) (b : S.Base) where
  /-- a name as an element -/
  of : 𝔸 → J.base b
  /-- the name of an element -/
  nm : J.base b → 𝔸
  of_smul : ∀ (π : FinPerm 𝔸) (a : 𝔸), of (π a) = π • of a
  nm_smul : ∀ (π : FinPerm 𝔸) (x : J.base b), nm (π • x) = π (nm x)
  nm_of : ∀ a, nm (of a) = a

/-- **The names of threads and of locks in an interpretation**: the base types `Tid` and `Lock`,
each a type of names.  With an interpretation this is what the erased calculus with the thread
operations is read in (notes/concurrent/bridge.md 2.5). -/
structure ThrNames (J : Interpretation 𝔸 S W) where
  /-- the base type `Tid` -/
  tid : S.Base
  tidN : NameTy J tid
  /-- the base type `Lock` -/
  lck : S.Base
  lckN : NameTy J lck

/-- What the model of threads adds to a model: the base types of the ids and of the locks, and
the closed formulas, their meaning and their level. -/
structure ThrModel (I : Interpretation 𝔸 S W) extends ThrNames I where
  /-- the closed formulas -/
  Fml : Type
  [nomF : Nominal 𝔸 Fml]
  /-- the meaning of a formula: a set of parts with no obligation token -/
  sem : Fml → Set (Part 𝔸 W Fml)
  sem_smul : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  /-- the level of a formula -/
  lvl : Fml → ℕ
  lvl_smul : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ

namespace ThrModel

variable {I : Interpretation 𝔸 S W} (T : ThrModel I)

/-- The designated things of the signature, in a model with its thread model: the action `flip`
and the base type `Loc` of the model, and the base types `Tid` and `Lock` of the thread model. -/
def des : S.Des := ⟨I.flip, I.loc, T.tid, T.lck⟩

instance : Nominal 𝔸 T.Fml := T.nomF

/-- The model whose states are the parts of the calculus. -/
@[reducible]
def parts : Interpretation 𝔸 S (LPart 𝔸 W T.Fml) := I.restate (LPart 𝔸 W T.Fml)

end ThrModel

/-- An assertion of the calculus with threads: about parts of the calculus. -/
abbrev CAssn {I : Interpretation 𝔸 S W} (T : ThrModel I) (Γ : Ctx S) : Type := Assn T.parts Γ

/-- A formula over `Γ`: a closed formula for each environment, with one level. -/
structure FmlIn {I : Interpretation 𝔸 S W} (T : ThrModel I) (Γ : Ctx S) where
  /-- the closed formula at an environment -/
  «at» : I.env Γ → T.Fml
  at_smul : ∀ (π : FinPerm 𝔸) (γ : I.env Γ), «at» (π • γ) = π • «at» γ
  /-- the level -/
  lv : ℕ
  lvl_at : ∀ γ, T.lvl («at» γ) = lv

variable {I : Interpretation 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

namespace FmlIn

/-- Reindexing along an equivariant map of environments. -/
def map {Δ : Ctx S} (f : I.env Δ → I.env Γ) (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ)
    (Q : FmlIn T Γ) : FmlIn T Δ where
  «at» δ := Q.at (f δ)
  at_smul π δ := by rw [hf, Q.at_smul]
  lv := Q.lv
  lvl_at δ := Q.lvl_at (f δ)

/-- Weakening by one variable. -/
def wk {A : S.Ty} (Q : FmlIn T Γ) : FmlIn T (A :: Γ) :=
  Q.map (fun γ => γ.1) fun _ _ => rfl

/-- The meaning of a formula: an assertion with no obligation token. -/
def assn (Q : FmlIn T Γ) : CAssn T Γ :=
  ⟨fun γ => liftP (T.sem (Q.at γ)), fun π γ q hq => by
    obtain ⟨h1, h2⟩ := hq
    refine ⟨?_, h2⟩
    show π • q.1 ∈ T.sem (Q.at (π • γ))
    rw [Q.at_smul]
    exact T.sem_smul π _ _ h1⟩

end FmlIn

/-- An assertion about the state, as an assertion with no token. -/
def liftA (T : ThrModel I) (P : Assn I Γ) : CAssn T Γ :=
  ⟨fun γ => liftS (P.sat γ), fun π γ q hq => by
    obtain ⟨h1, h2, h3⟩ := hq
    refine ⟨P.smul_mem π γ _ h1, ?_, h3⟩
    show π • q.1.2 = emp
    rw [h2]
    exact NomSepAlg.smul_emp π⟩

/-- `handle(v, Q)`: the handle of the thread `v`, with the formula `Q`, and nothing else. -/
def handle (v : Tm S .pure Γ (.base T.tid)) (Q : FmlIn T Γ) : CAssn T Γ :=
  ⟨fun γ => {q | q.1 = hdl W (T.tidN.nm (I.val v γ)) (Q.at γ) ∧ q.2 = Obs.none},
    fun π γ q hq => by
      obtain ⟨h1, h2⟩ := hq
      refine ⟨?_, h2⟩
      show π • q.1 = hdl W (T.tidN.nm (I.val v (π • γ))) (Q.at (π • γ))
      rw [h1, smul_hdl, I.val_smul, T.tidN.nm_smul, Q.at_smul]⟩

/-- The cell of the lock `v` at an environment: the fraction `q`, held or not, the formula `R`. -/
def cellAt (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlIn T Γ) (γ : I.env Γ) : Part 𝔸 W T.Fml :=
  cell W (T.lckN.nm (I.val v γ)) ⟨q, s, R.at γ, hq, hq'⟩

theorem smul_cellAt (π : FinPerm 𝔸) (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) (γ : I.env Γ) :
    π • cellAt q hq hq' s v R γ = cellAt q hq hq' s v R (π • γ) := by
  unfold cellAt
  rw [smul_cell, I.val_smul, T.lckN.nm_smul, R.at_smul]
  rfl

/-- A cell of the lock `v`, and nothing else; and the formula of the lock is precise
([syntax 3.11]).  So `release`, which gives up a part of the formula, gives up one part. -/
def cellA (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlIn T Γ) : CAssn T Γ :=
  ⟨fun γ => {p | p.1 = cellAt q hq hq' s v R γ ∧ p.2 = Obs.none ∧ Precise T.sem (R.at γ)},
    fun π γ p hp => by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨?_, h2, ?_⟩
    · show π • p.1 = _
      rw [h1, smul_cellAt]
    · rw [R.at_smul]
      exact h3.smul T.sem_smul π⟩

/-- `lock_q(v, R)`: a cell of the lock `v`, not held. -/
abbrev lockA (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlIn T Γ) : CAssn T Γ := cellA q hq hq' false v R

/-- `held_q(v, R)`: a cell of the lock `v`, held. -/
abbrev heldA (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlIn T Γ) : CAssn T Γ := cellA q hq hq' true v R

/-- `obs(m, O)`: the obligation token, and nothing else. -/
def obsA (T : ThrModel I) (Γ : Ctx S) (m : WithTop ℕ) (O : Finset ℕ) : CAssn T Γ :=
  ⟨fun _ => obsL 𝔸 W T.Fml m O, fun π _ q hq => by
    obtain ⟨h1, h2⟩ := hq
    refine ⟨?_, h2⟩
    show π • q.1 = emp
    rw [h1]
    exact NomSepAlg.smul_emp π⟩

/-- `obs(_)`: an obligation token, and nothing else. -/
def obsAny (T : ThrModel I) (Γ : Ctx S) : CAssn T Γ :=
  ⟨fun _ => {q | q.1 = emp ∧ q.2 ≠ Obs.none}, fun π _ q hq => by
    obtain ⟨h1, h2⟩ := hq
    refine ⟨?_, h2⟩
    show π • q.1 = emp
    rw [h1]
    exact NomSepAlg.smul_emp π⟩

end Ref

end SSA.Interpreted
