module

public import Silmaril.SSA.BasePreservation.InlineModel.Selector.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Defs
public import Silmaril.SSA.BasePreservation.JointExits.Example.Defs

/-! # An interpretation that records selected allocations

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A B : sig.Ty} {l k : sig.LTy} {T : sig.CTy}
local notation "Md" => model N

namespace Keys

/-- Functional observation on the empty footprint. -/
def pick (a : Keys Γ) (t : RTm Md (Addr :: Γ) l .reg) : Assn Md (Addr :: Γ) where
  sat δ := {w | w = emp ∧ δ.2 = a.destination t δ.1}
  smul_mem := by
    rintro π ⟨γ, x⟩ w ⟨rfl, h⟩
    exact ⟨NomSepAlg.smul_emp π, (congrArg π.toPerm h).trans (a.destination_move t γ π).symm⟩

/-- Reserve two disjoint cells. The one at z is always 1. At d, allow
any number for `none` and precisely n for `some n`. -/
def cells (a : Keys Γ) (i : Option ℕ) : Assn Md Γ where
  sat γ := {h | ∃ n : ℕ, (i = none ∨ i = some n) ∧
    Join (Heap.single (a.read γ).2.2 (.num n)) (Heap.single (a.read γ).2.1 (.num 1)) h}
  smul_mem := by
    rintro π γ h ⟨n, hi, j⟩
    refine ⟨n, hi, ?_⟩
    have k := NomSepAlg.join_smul π j
    simp only [Heap.smul_single, read, Model.val_smul] at k ⊢
    exact k

/-- At no environment can the same exit on one whole heap claim z in
one split and leave it to the frame in another. -/
def Clear (a : Keys Γ) (L : LTyR Md Γ l) : Prop :=
  ∀ γ, ¬ Cross (a.read γ).2.1 emp (L.post γ) (L.post γ)

/-- A fixed number is guaranteed for total typings with clear exits. -/
def Permit (a : Keys Γ) (i : Option ℕ) (m : Mode) (L : LTyR Md Γ l) : Prop :=
  i ≠ none → m = .tot ∧ a.Clear L

end Keys

/-- Write 1 to the selected address, then run the original continuation. -/
def logKey (U : Assn Md (Addr :: Γ)) (r : RTm Md Γ l .reg) : RTm Md Γ l .reg :=
  .observe Addr U (.op .write (.pair (.var .z) (numT 1)) r.wk.wk)

/-- Inspect the original tail t and execute the translated tail u. -/
def instrumentOp (a : Keys Γ) (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f))
    (t u : RTm Md (sig.etrg f :: Γ) l .reg) : RTm Md Γ l .reg :=
  match f with
  | .alloc => logKey (a.pick t) (.op .alloc v u)
  | .read => .op .read v u
  | .write => .op .write v u
  | .free => .op .free v u
  | .ch => .op .ch v u

/-- Translate regions and labels together. The two threads of a parallel
node are unchanged. Translate only the code after the join. -/
def instrument : {Γ : Ctx sig} → {l : sig.LTy} → {T : sig.CTy} →
    Keys Γ → RTm Md Γ l T → RTm Md Γ l T
  | _, _, _, _, .stoup => .stoup
  | _, _, _, a, .fst t => .fst (instrument a t)
  | _, _, _, a, .snd t => .snd (instrument a t)
  | _, _, _, a, .pair t s => .pair (instrument a t) (instrument a s)
  | _, _, _, _, .top => .top
  | _, _, _, a, .lam r => .lam (instrument a.wk r)
  | _, _, _, a, .fix s t => .fix (instrument a s) (instrument a t)
  | _, _, _, a, .app t v => .app (instrument a t) v
  | _, _, _, a, .let_ v r => .let_ v (instrument a.wk r)
  | _, _, _, a, .op f v r => instrumentOp a f v r (instrument a.wk r)
  | _, _, _, a, .letpair v r => .letpair v (instrument a.wk.wk r)
  | _, _, _, a, .case v t s => .case v (instrument a.wk t) (instrument a.wk s)
  | _, _, _, _, .abort v => .abort v
  | _, _, _, a, .slet t u => .slet (instrument a t) (instrument a u)
  | _, _, _, a, .inhale A U r => .inhale A U (instrument a.wk r)
  | _, _, _, a, .exhale A U r => .exhale A U (instrument a.wk r)
  | _, _, _, a, .observe A U r => .observe A U (instrument a.wk r)
  | _, _, _, a, .new r => .new (instrument a.wk r)
  | _, _, _, a, .par t s r => .par t s (instrument a.wk.wk r)

/-- Types retain their modes, grades and enabled exits beside the two
cells. Equations require full framed agreement in the mutable case. -/
def Interpreted : Site.J N → Prop
  | .reg m L r P ε => ∀ (a : Keys _) i, a.Permit i m L →
      ValidReg m (L.star (a.cells i)) (instrument a r) (P.star (a.cells i)) ε
  | .lab m L t K => ∀ (a : Keys _) i, a.Permit i m L →
      ValidLab m (L.star (a.cells i)) (instrument a t) (K.star (a.cells i))
  | .eqReg L r s P => ∀ (a : Keys _),
      EqReg (L.star (a.cells none)) (instrument a r) (instrument a s) (P.star (a.cells none))
  | .eqLab L t u K => ∀ (a : Keys _),
      EqLab (L.star (a.cells none)) (instrument a t) (instrument a u) (K.star (a.cells none))

/-! ## Witnesses for the other three judgment forms -/

/-- The physical scheduler chooses between the two regions. -/
def schedule (r s : RTm Md Γ l .reg) : RTm Md Γ l .reg :=
  .op .ch .unit (.case (.var .z) r.wk.wk s.wk.wk)

open ObservedBlock.Example

variable (N) (k : ℕ)

/-- Allocate and free directly, omitting the ghost observation. -/
def direct : RTm Md Params (.arr .unit) .reg :=
  .op .alloc (numT k) (.op .free (.var (.s .z)) (.app .stoup .unit))

/-- A physical choice between two implementations of the same one-name contract. -/
def program : RTm Md Params (.arr .unit) .reg := schedule (inlined N k).c (direct N k)

/-- A constant address label for each side of the original equation. -/
def labelEquation (φ : Fx) : Site.J N :=
  .eqLab (.arr .unit .top .one) (.lam (inlined N k).c.wk)
    (.lam (RTm.specTm (input N) (output N k)).wk) (.arr Addr (input N).wk φ)

/-- The physical choice with an unrestricted unit return. -/
def regionTyping (m : Mode) (ε : Fx) : Site.J N :=
  .reg m (.arr .unit .top .one) (program N k) (input N) ε

/-- The same choice inside a constant address label. -/
def labelTyping (m : Mode) (ε : Fx) : Site.J N :=
  .lab m (.arr .unit .top .one) (.lam (program N k).wk) (.arr Addr (input N).wk ε)

end SSA.BasePreservation.InlineModel
