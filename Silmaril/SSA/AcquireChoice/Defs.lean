module

public import Silmaril.SSA.AcquireChoice.Invariant.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Thms

/-!
# The single input, two observers and typed region

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.2 X5(c)–(d),
revision `aa55df56b101537cecd84b3411535fad12ca07fb`. Independent Silmaril proof.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

@[expose] public section

namespace SSA.Pool.AcquireChoice

open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

local instance : SepAlg Resource := NomSepAlg.toSepAlg ℕ

open Designated.SC.Std (model thr thrDes)

/-- Keep the standard heap machine and name designations. Replace its thread formulas by the mixed
language above. This is a different thread model from Std.thr. -/
def threads : Designated.Ref.ThrModel (model ℕ).toInterpretation thrDes where
  tidN := (thr ℕ).tidN
  lckN := (thr ℕ).lckN
  Fml := Formula
  sem := sem
  lvl := lvl
  sem_smul := equivariant
  lvl_smul := by intro π f; cases f <;> rfl

abbrev actions := (model ℕ).sig

/-- All actions of the designated heap machine are available, including to an upper tree. -/
abbrev machine := (model ℕ).Mt

abbrev Code := Tree (thrSigF ℕ Formula actions).R Unit

abbrev Config := Cfg ℕ actions World Formula Unit

abbrev outer (i : ℕ) (held : Bool) := halfCell held (gate i)

/-- Single physical input for both tests. The inner share is still in the outer invariant. -/
abbrev start (k i : ℕ) : Resource := cell World k (outer i false)

/-- The physical part immediately after acquiring the outer lock. -/
abbrev held (k i : ℕ) (b : Bool) : Resource := cell2 World k (outer i true) i (inner b)

/-- Require the very same physical resource back and no outstanding levels. -/
def post (k i : ℕ) : PostT ℕ World Formula Unit := fun O _ => {y | O = ∅ ∧ y.2 = start k i}

/-- Total upper continuation when the subject receives the whole inner lock. -/
def finish (k : ℕ) : Code := releaseN k (Tree.ret ())

/-- Continuation common to both worlds. It is itself total on the low share. -/
def rest (k i : ℕ) : Code := acquireN i (releaseN i (finish k))

/-- X5(c) with outer key k and inner key i. -/
def subject (k i : ℕ) : Code := acquireN k (rest k i)

/-- The prefix used to test the sequencing law. -/
def first (k : ℕ) : Code := acquireN k (Tree.ret ())

abbrev Observer (g : Resource) := Env.still Unit g

/-- State of the inner lock. Only the low observer holds it. -/
abbrev entry (b : Bool) : Formula × LockE Resource := if b then (hi, .free emp) else (lo, .held)

/-- Both tables have a free outer lock and no thread entries. -/
def table (k i : ℕ) (b : Bool) : Tbl ℕ World Formula :=
  ⟨(FMap.single i (entry b)).insert k (gate i, .free (parcel i b)), FMap.empty⟩

/-- The stationary observer owns the other outer half, plus a held inner half only in the low
world. -/
def frame (k i : ℕ) (b : Bool) : Resource :=
  if b then start k i else cell2 World k (outer i false) i (halfCell true lo)

/-- Total resource accounted for by the thread, table and observer. -/
def whole (k i : ℕ) (b : Bool) : Resource :=
  cell2 World k (LCell.full false (gate i)) i (LCell.full (entry b).2.isHeld (entry b).1)

/-- Start a single principal without a run token. -/
abbrev pool (k i t : ℕ) (b : Bool) (c : Code) : Config := Cfg.one (table k i b) t c (start k i) none

open Designated.Ref Designated.SC

abbrev replyTy : SSA.Std.sigD16.LTy := .arr .unit

abbrev Holding := LPart ℕ World Formula

/-- Krishnaswami’s pointwise total relation, specialized to the custom thread model. -/
abbrev pointwise := Ref.scTotBelow threads

/-- The specified input and output holding, including its obligation token. -/
abbrev initial (k i : ℕ) : Holding := (start k i, .obs 2 ∅)

/-- An admitted holding immediately after acquiring the outer lock. -/
abbrev middle (k i : ℕ) (b : Bool) : Holding := (held k i b, .obs 2 {1})

/-- Exactly the initial holding, at the unit return type. -/
def returns (k i : ℕ) : PostL threads replyTy := fun _ => {initial k i}

/-- The two admissible intermediate holdings for sequencing. -/
def mid (k i : ℕ) : PostL threads replyTy := fun _ => {q | ∃ b, q = middle k i b}

abbrev locks : Ctx SSA.Std.sigD16 := [.base threads.lck, .base threads.lck]

abbrev outerVar : Tm SSA.Std.sigD16 .pure locks (.base threads.lck) := .var .z

abbrev env (k i : ℕ) : (model ℕ).env locks := (((), i), k)

/-- Outer invariant over two lock variables. The second variable names the inner lock. -/
def formula : FmlIn threads locks where
  «at» γ := gate γ.1.2
  at_smul _ _ := rfl
  lv := 1
  lvl_at _ := rfl

theorem half_pos : (0 : ℚ) < 1 / 2 := by norm_num

theorem half_le : (1 / 2 : ℚ) ≤ 1 := by norm_num

/-- Precondition of the acquire rule with empty frame and outer share one half. -/
def pre : CAssn threads locks :=
  ((Designated.Ref.obsA threads locks 2 ∅).star (lockA _ half_pos half_le outerVar formula)).star .emp

/-- Post-acquisition assertion of the same rule, including the level-one obligation. -/
def after : CAssn threads locks :=
  (((Designated.Ref.obsA threads locks 2 {1}).star formula.assn).star (heldA _ half_pos half_le outerVar formula)).star .emp

/-- Typed concurrent region executing the nested locks in the custom model. -/
def program : CTm threads locks (Comp.all9BA _) replyTy .reg :=
  .acquire (.var .z) (.acquire (.var (.s .z))
    (.release (.var (.s .z)) (.release (.var .z) (.app .stoup .unit))))

end
end SSA.Pool.AcquireChoice
