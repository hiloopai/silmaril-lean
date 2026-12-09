module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Defs

/-! # Inlining rows into the entry; silent rows

**Entry inlining** (`Flat.inlineRow j K`). Every jump `br j a` to row `j`
becomes `let x := a; K`, where `K` is the row's code read at the new
binder. Other jumps and all exits are unchanged.

`FiniteCFG.inlineEntry g j` inlines row `j`'s own block into the entry, and
leaves every block unchanged. `inlineEntries` does this for a list of rows,
in order.

**Silent rows** (`Silent g j`). Row `j` is *silent* when its block is
genuinely operation-free (`Flat.opFree`). It makes no request; it only
computes with pure operands, cases on them, and jumps or exits.

A **silent ranking** (`SilentRank g r`) is a termination certificate: a
silent row only jumps to silent rows of strictly smaller rank. Silent
cycles therefore have no ranking. `RanksDown r js` says the list `js`
lists rows in strictly decreasing rank.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u}

/-- **Inline row `j`'s code `K`** at every jump to `j`. -/
def Flat.inlineRow {blocks exits : Nat} (j : Fin blocks) (K : Flat Φ (blocks + exits) 1) :
    {m : Nat} → Flat Φ (blocks + exits) m → Flat Φ (blocks + exits) m
  | _, .br i a => if i.val = j.val then .let₁ a (K.bsubst fun _ => .bv 0) else .br i a
  | _, .let₁ a b => .let₁ a (inlineRow j K b)
  | _, .let₂ a b => .let₂ a (inlineRow j K b)
  | _, .case e l r => .case e (inlineRow j K l) (inlineRow j K r)

/-- Inline row `j`'s own block into the entry; blocks are unchanged. -/
def FiniteCFG.inlineEntry {blocks exits : Nat} (g : FiniteCFG Φ blocks exits 0) (j : Fin blocks) :
    FiniteCFG Φ blocks exits 0 :=
  ⟨Flat.inlineRow j (g.block j) g.entry, g.block⟩

/-- Inline a list of rows into the entry, in order. -/
def FiniteCFG.inlineEntries {blocks exits : Nat} (g : FiniteCFG Φ blocks exits 0) :
    List (Fin blocks) → FiniteCFG Φ blocks exits 0
  | [] => g
  | j :: js => (g.inlineEntry j).inlineEntries js

/-- Entry inlining leaves every block unchanged. -/
theorem FiniteCFG.inlineEntries_block {blocks exits : Nat} :
    ∀ (g : FiniteCFG Φ blocks exits 0) (js : List (Fin blocks)) (k : Fin blocks), (g.inlineEntries js).block k = g.block k
  | _, [], _ => rfl
  | g, j :: js, k => FiniteCFG.inlineEntries_block (g.inlineEntry j) js k

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)

variable {α Φ : Type} [HasTy Φ (Ty α)] {blocks exits : Nat}

/-- **Typing survives entry inlining.** -/
def Body.inlineRow {R : Fin blocks → Ty α} {D : Fin exits → Ty α} {j : Fin blocks}
    {K : Flat Φ (blocks + exits) 1} (bK : Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) K) :
    {m : Nat} → {γ : BoundCtx (Ty α) m} → {f : Flat Φ (blocks + exits) m} →
      Body Φ (append R D) γ f → Body Φ (append R D) γ (Flat.inlineRow j K f)
  | _, γ, _, .br i a =>
      if h : i.val = j.val then
        (congrArg (Body Φ (append R D) γ) (by simp only [Flat.inlineRow, h, ↓reduceIte] :
            Flat.inlineRow j K (.br i a.1) = .let₁ a.1 (K.bsubst fun _ => .bv 0))).mpr
          (Body.let₁ (A := R j) ⟨a.1, castLD (by
              rw [show i = Fin.castAdd exits j from Fin.ext h, SSA.FiniteSum.append_left]) a.2⟩
            (Body.bsubst (newestDS (γ := γ) (R j)) bK))
      else
        (congrArg (Body Φ (append R D) γ)
            (by simp only [Flat.inlineRow, h, ↓reduceIte] : Flat.inlineRow j K (.br i a.1) = .br i a.1)).mpr
          (Body.br i a)
  | _, _, _, .let₁ a tail => .let₁ a (Body.inlineRow bK tail)
  | _, _, _, .let₂ a tail => .let₂ a (Body.inlineRow bK tail)
  | _, _, _, .case e left right => .case e (Body.inlineRow bK left) (Body.inlineRow bK right)

variable {g : FiniteCFG Φ blocks exits 0} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

/-- The witness of the inlined graph. -/
def Witness.inlineEntry (w : Witness g BoundCtx.nil R D) (j : Fin blocks) :
    Witness (g.inlineEntry j) BoundCtx.nil R D where
  entry := Body.inlineRow (w.block j) w.entry
  block := w.block

def Witness.inlineEntries : {g : FiniteCFG Φ blocks exits 0} → Witness g BoundCtx.nil R D →
    (js : List (Fin blocks)) → Witness (g.inlineEntries js) BoundCtx.nil R D
  | _, w, [] => w
  | _, w, j :: js => (w.inlineEntry j).inlineEntries js

variable (g) in
/-- **A silent row**: its block makes no request. -/
def Silent (j : Fin blocks) : Prop := Flat.opFree (g.block j) = true

variable (g) in
/-- **A silent ranking**: silent rows jump only to silent rows of smaller rank. -/
def SilentRank (r : Fin blocks → Nat) : Prop :=
  ∀ j, Silent g j → ∀ t ∈ targets (g.block j), Silent g t → r t < r j

/-- The rows are listed in strictly decreasing rank. -/
def RanksDown (r : Fin blocks → Nat) (js : List (Fin blocks)) : Prop := js.Pairwise fun a b => r b < r a

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
