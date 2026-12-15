module

public import Silmaril.SSA.Krishnaswami.Ref.Assn.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Parts.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Obs.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TokSmul.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Model.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The calculus with threads: formulas, and assertions over parts (notes/concurrent/syntax.md 1.6)

An assertion of the calculus with threads is about a part of the calculus, `((h, τ), o)`: a part of
the state, tokens, and an obligation token.

* `Model.restate I K`: the model with the types and the pure instructions of `I`, and the states `K`.
  The assertions of `Ref/Assn.lean` take a model, and use only its types and its pure
  instructions.  So the machine of `I.restate K` is not used: it is the choice of `I`, and it faults
  on every other action.
* `NameTy I b`: the base type `b` is a type of names.  A name is an element, and an element has a
  name.
* `ThrModel I`: what the model of threads adds.  The closed formulas `Fml`, their meaning `sem` and
  their level `lvl`, which are equivariant, and the base types `Tid` and `Lock`.
* `CAssn T Γ`: an assertion over `Γ`, about parts of the calculus.  It is an `Assn` of the model
  `T.parts`.
* `FmlIn T Γ`: a formula over `Γ`: a closed formula for each environment, equivariantly, with one
  level.  `FmlIn.map`, `FmlIn.wk`.
* `liftA P`: an assertion about the state, with no token.  `FmlIn.assn Q`: the meaning of a
  formula, with no obligation token.
* `handle v Q`, `lockA q v R`, `heldA q v R`, `obsA m O`: the token assertions.
* `ThrModel.val_eq`: the value of a term is the same in `I` and in `T.parts`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

open Classical in
/-- The model with the types and the pure instructions of `I`, and the states `K`.  Its machine
is the choice of `I`; every other action faults.  It is not run. -/
@[reducible]
noncomputable def Model.restate (I : Model 𝔸 S W) (K : Type) [NomSepAlg 𝔸 K] : Model 𝔸 S K where
  base := I.base
  nom := I.nom
  pop := I.pop
  pop_smul := I.pop_smul
  mach :=
    ⟨fun a w => if h : a = I.sched.ch then
        some {o | o = Res.mk ∅ (h ▸ I.sched.l, w) ∨ o = Res.mk ∅ (h ▸ I.sched.r, w)}
      else none⟩
  sched :=
    { ch := I.sched.ch
      l := I.sched.l
      r := I.sched.r
      ne := I.sched.ne
      fix_ch := I.sched.fix_ch
      fix_res := I.sched.fix_res
      step_eq := fun w => by
        show dite _ _ _ = _
        simp only [↓reduceDIte] }
  loc := I.loc
  ofName := I.ofName
  ofName_smul := I.ofName_smul

/-- The base type `b` is a type of names. -/
structure NameTy (I : Model 𝔸 S W) (b : S.Base) where
  /-- a name as an element -/
  of : 𝔸 → I.base b
  /-- the name of an element -/
  nm : I.base b → 𝔸
  of_smul : ∀ (π : FinPerm 𝔸) (a : 𝔸), of (π a) = π • of a
  nm_smul : ∀ (π : FinPerm 𝔸) (x : I.base b), nm (π • x) = π (nm x)
  nm_of : ∀ a, nm (of a) = a

/-- What the model of threads adds to a model: the closed formulas, their meaning and their
level, and the base types of the ids and of the locks. -/
structure ThrModel (I : Model 𝔸 S W) where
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
  tidN : NameTy I tid
  /-- the base type `Lock` -/
  lck : S.Base
  lckN : NameTy I lck

namespace ThrModel

variable {I : Model 𝔸 S W} (T : ThrModel I)

instance : Nominal 𝔸 T.Fml := T.nomF

/-- The model whose states are the parts of the calculus. -/
@[reducible]
noncomputable def parts : Model 𝔸 S (LPart 𝔸 W T.Fml) := I.restate (LPart 𝔸 W T.Fml)

end ThrModel

/-- An assertion of the calculus with threads: about parts of the calculus. -/
abbrev CAssn {I : Model 𝔸 S W} (T : ThrModel I) (Γ : Ctx S) : Type := Assn T.parts Γ

/-- A formula over `Γ`: a closed formula for each environment, with one level. -/
structure FmlIn {I : Model 𝔸 S W} (T : ThrModel I) (Γ : Ctx S) where
  /-- the closed formula at an environment -/
  «at» : I.env Γ → T.Fml
  at_smul : ∀ (π : FinPerm 𝔸) (γ : I.env Γ), «at» (π • γ) = π • «at» γ
  /-- the level -/
  lv : ℕ
  lvl_at : ∀ γ, T.lvl («at» γ) = lv

variable {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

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
  ⟨fun γ => liftP (T.sem (Q.at γ)), fun π γ q hq =>
    ⟨by
      show π • q.1 ∈ T.sem (Q.at (π • γ))
      rw [Q.at_smul]
      exact T.sem_smul π _ _ hq.1, hq.2⟩⟩

end FmlIn

/-- An assertion about the state, as an assertion with no token. -/
def liftA (T : ThrModel I) (P : Assn I Γ) : CAssn T Γ :=
  ⟨fun γ => liftS (P.sat γ), fun π γ _ hq =>
    ⟨P.smul_mem π γ _ hq.1, (congrArg (π • ·) hq.2.1).trans (NomSepAlg.smul_emp π), hq.2.2⟩⟩

/-- `handle(v, Q)`: the handle of the thread `v`, with the formula `Q`, and nothing else. -/
def handle (v : Tm S .pure Γ (.base T.tid)) (Q : FmlIn T Γ) : CAssn T Γ :=
  ⟨fun γ => {q | q.1 = hdl W (T.tidN.nm (I.val v γ)) (Q.at γ) ∧ q.2 = Obs.none},
    fun π γ q hq => ⟨by
      show π • q.1 = hdl W (T.tidN.nm (I.val v (π • γ))) (Q.at (π • γ))
      rw [hq.1, smul_hdl, I.val_smul, T.tidN.nm_smul, Q.at_smul], hq.2⟩⟩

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

/-- A cell of the lock `v`, and nothing else. -/
def cellA (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlIn T Γ) : CAssn T Γ :=
  ⟨fun γ => {p | p.1 = cellAt q hq hq' s v R γ ∧ p.2 = Obs.none},
    fun π γ _ hp => ⟨(congrArg (π • ·) hp.1).trans (smul_cellAt π q hq hq' s v R γ), hp.2⟩⟩

/-- `lock_q(v, R)`: a cell of the lock `v`, not held. -/
abbrev lockA (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlIn T Γ) : CAssn T Γ := cellA q hq hq' false v R

/-- `held_q(v, R)`: a cell of the lock `v`, held. -/
abbrev heldA (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlIn T Γ) : CAssn T Γ := cellA q hq hq' true v R

/-- `obs(m, O)`: the obligation token, and nothing else. -/
def obsA (T : ThrModel I) (Γ : Ctx S) (m : WithTop ℕ) (O : Finset ℕ) : CAssn T Γ :=
  ⟨fun _ => obsL 𝔸 W T.Fml m O,
    fun π _ _ hq => ⟨(congrArg (π • ·) hq.1).trans (NomSepAlg.smul_emp π), hq.2⟩⟩

/-- `obs(_)`: an obligation token, and nothing else. -/
def obsAny (T : ThrModel I) (Γ : Ctx S) : CAssn T Γ :=
  ⟨fun _ => {q | q.1 = emp ∧ q.2 ≠ Obs.none},
    fun π _ _ hq => ⟨(congrArg (π • ·) hq.1).trans (NomSepAlg.smul_emp π), hq.2⟩⟩

end Ref

end SSA
