module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Model.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

open Classical in
/-- The model with the types and the pure instructions of `I`, and the states `K`.  Its machine
is the action `flip` of `I`; every other action faults.  It is not run. -/
@[reducible]
noncomputable def ModelD16.restate (I : ModelD16 𝔸 S W) (K : Type) [NomSepAlg 𝔸 K] : ModelD16 𝔸 S K where
  base := I.base
  nom := I.nom
  pop := I.pop
  pop_smul := I.pop_smul
  mach :=
    ⟨fun a w => if h : a.kind = I.flip.op then
        some {o | o = Res.mk ∅ (h ▸ I.flip.inl I.base, w) ∨ o = Res.mk ∅ (h ▸ I.flip.inr I.base, w)}
      else none⟩
  flip := I.flip
  flip_step := fun a w => by
    show dite _ _ _ = _
    exact dite_eq_left_of_eq_true (eq_self _)
  loc := I.loc
  ofName := I.ofName
  ofName_smul := I.ofName_smul

/-- The base type `b` is a type of names. -/
structure NameTyD16 (I : ModelD16 𝔸 S W) (b : S.Base) where
  /-- a name as an element -/
  of : 𝔸 → I.base b
  /-- the name of an element -/
  nm : I.base b → 𝔸
  of_smul : ∀ (π : FinPerm 𝔸) (a : 𝔸), of (π a) = π • of a
  nm_smul : ∀ (π : FinPerm 𝔸) (x : I.base b), nm (π • x) = π (nm x)
  nm_of : ∀ a, nm (of a) = a

/-- What the model of threads adds to a model: the closed formulas, their meaning and their
level, and the base types of the ids and of the locks. -/
structure ThrModelD16 (I : ModelD16 𝔸 S W) where
  /-- the closed formulas -/
  Fml : Type
  [nomF : Nominal 𝔸 Fml]
  /-- the meaning of a formula: a set of parts with no obligation token -/
  sem : Fml → Set (Part 𝔸 W Fml)
  sem_smul : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  /-- the level of a formula -/
  lvl : Fml → ℕ
  lvl_smul : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ
  /-- the base type `Tid` -/
  tid : S.Base
  tidN : NameTyD16 I tid
  /-- the base type `Lock` -/
  lck : S.Base
  lckN : NameTyD16 I lck

namespace ThrModelD16

variable {I : ModelD16 𝔸 S W} (T : ThrModelD16 I)

instance : Nominal 𝔸 T.Fml := T.nomF

/-- The model whose states are the parts of the calculus. -/
@[reducible]
noncomputable def parts : ModelD16 𝔸 S (LPart 𝔸 W T.Fml) := I.restate (LPart 𝔸 W T.Fml)

end ThrModelD16

/-- An assertion of the calculus with threads: about parts of the calculus. -/
abbrev CAssnD16 {I : ModelD16 𝔸 S W} (T : ThrModelD16 I) (Γ : Ctx S) : Type := AssnD16 T.parts Γ

/-- A formula over `Γ`: a closed formula for each environment, with one level. -/
structure FmlInD16 {I : ModelD16 𝔸 S W} (T : ThrModelD16 I) (Γ : Ctx S) where
  /-- the closed formula at an environment -/
  «at» : I.env Γ → T.Fml
  at_smul : ∀ (π : FinPerm 𝔸) (γ : I.env Γ), «at» (π • γ) = π • «at» γ
  /-- the level -/
  lv : ℕ
  lvl_at : ∀ γ, T.lvl («at» γ) = lv

variable {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S}

namespace FmlInD16

/-- Reindexing along an equivariant map of environments. -/
def map {Δ : Ctx S} (f : I.env Δ → I.env Γ) (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ)
    (Q : FmlInD16 T Γ) : FmlInD16 T Δ where
  «at» δ := Q.at (f δ)
  at_smul π δ := by rw [hf, Q.at_smul]
  lv := Q.lv
  lvl_at δ := Q.lvl_at (f δ)

/-- Weakening by one variable. -/
def wk {A : S.Ty} (Q : FmlInD16 T Γ) : FmlInD16 T (A :: Γ) :=
  Q.map (fun γ => γ.1) fun _ _ => rfl

/-- The meaning of a formula: an assertion with no obligation token. -/
def assn (Q : FmlInD16 T Γ) : CAssnD16 T Γ :=
  ⟨fun γ => liftP (T.sem (Q.at γ)), fun π γ q hq => by
    obtain ⟨h1, h2⟩ := hq
    refine ⟨?_, h2⟩
    show π • q.1 ∈ T.sem (Q.at (π • γ))
    rw [Q.at_smul]
    exact T.sem_smul π _ _ h1⟩

end FmlInD16

/-- An assertion about the state, as an assertion with no token. -/
def liftAD16 (T : ThrModelD16 I) (P : AssnD16 I Γ) : CAssnD16 T Γ :=
  ⟨fun γ => liftS (P.sat γ), fun π γ q hq => by
    obtain ⟨h1, h2, h3⟩ := hq
    refine ⟨P.smul_mem π γ _ h1, ?_, h3⟩
    show π • q.1.2 = emp
    rw [h2]
    exact NomSepAlg.smul_emp π⟩

/-- `handle(v, Q)`: the handle of the thread `v`, with the formula `Q`, and nothing else. -/
def handleD16 (v : Tm S .pure Γ (.base T.tid)) (Q : FmlInD16 T Γ) : CAssnD16 T Γ :=
  ⟨fun γ => {q | q.1 = hdl W (T.tidN.nm (I.val v γ)) (Q.at γ) ∧ q.2 = Obs.none},
    fun π γ q hq => by
      obtain ⟨h1, h2⟩ := hq
      refine ⟨?_, h2⟩
      show π • q.1 = hdl W (T.tidN.nm (I.val v (π • γ))) (Q.at (π • γ))
      rw [h1, smul_hdl, I.val_smul, T.tidN.nm_smul, Q.at_smul]⟩

/-- The cell of the lock `v` at an environment: the fraction `q`, held or not, the formula `R`. -/
def cellAtD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlInD16 T Γ) (γ : I.env Γ) : Part 𝔸 W T.Fml :=
  cell W (T.lckN.nm (I.val v γ)) ⟨q, s, R.at γ, hq, hq'⟩

theorem smul_cellAtD16 (π : FinPerm 𝔸) (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlInD16 T Γ) (γ : I.env Γ) :
    π • cellAtD16 q hq hq' s v R γ = cellAtD16 q hq hq' s v R (π • γ) := by
  unfold cellAtD16
  rw [smul_cell, I.val_smul, T.lckN.nm_smul, R.at_smul]
  rfl

/-- A cell of the lock `v`, and nothing else; and the formula of the lock is precise
([syntax 3.11]).  So `release`, which gives up a part of the formula, gives up one part. -/
def cellAD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlInD16 T Γ) : CAssnD16 T Γ :=
  ⟨fun γ => {p | p.1 = cellAtD16 q hq hq' s v R γ ∧ p.2 = Obs.none ∧ Precise T.sem (R.at γ)},
    fun π γ p hp => by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨?_, h2, ?_⟩
    · show π • p.1 = _
      rw [h1, smul_cellAtD16]
    · rw [R.at_smul]
      exact h3.smul T.sem_smul π⟩

/-- `lock_q(v, R)`: a cell of the lock `v`, not held. -/
abbrev lockAD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlInD16 T Γ) : CAssnD16 T Γ := cellAD16 q hq hq' false v R

/-- `held_q(v, R)`: a cell of the lock `v`, held. -/
abbrev heldAD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlInD16 T Γ) : CAssnD16 T Γ := cellAD16 q hq hq' true v R

/-- `obs(m, O)`: the obligation token, and nothing else. -/
def obsAD16 (T : ThrModelD16 I) (Γ : Ctx S) (m : WithTop ℕ) (O : Finset ℕ) : CAssnD16 T Γ :=
  ⟨fun _ => obsL 𝔸 W T.Fml m O, fun π _ q hq => by
    obtain ⟨h1, h2⟩ := hq
    refine ⟨?_, h2⟩
    show π • q.1 = emp
    rw [h1]
    exact NomSepAlg.smul_emp π⟩

/-- `obs(_)`: an obligation token, and nothing else. -/
def obsAnyD16 (T : ThrModelD16 I) (Γ : Ctx S) : CAssnD16 T Γ :=
  ⟨fun _ => {q | q.1 = emp ∧ q.2 ≠ Obs.none}, fun π _ q hq => by
    obtain ⟨h1, h2⟩ := hq
    refine ⟨?_, h2⟩
    show π • q.1 = emp
    rw [h1]
    exact NomSepAlg.smul_emp π⟩

end Ref

end SSA
