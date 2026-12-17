module

public import Silmaril.SSA.UniformTotal.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.ExampleLock.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Defs

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Pool.SameToken.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open scoped Pointwise ProdAlg

noncomputable section

abbrev T := thr ℕ
abbrev K : SSA.Std.sigD16.LTy := .arr (.base .val)

/-- The protected cell contains exactly v. The lock has level zero. -/
def protects (a : ℕ) (v : Val ℕ) : T.Fml := ⟨.pt a v, 0⟩

/-- Whole unheld lock and an obligation token. No heap cell is owned directly. -/
def input (ℓ a : ℕ) (o : Obs) (v : Val ℕ) : LPart ℕ (Heap ℕ) T.Fml :=
  (cell (Heap ℕ) ℓ (LCell.full false (protects a v)), o)

/-- One post for all inputs. The value returned must describe the
protected contents of the whole unheld lock at the original address. -/
def post (ℓ a : ℕ) (o : Obs) : PostL T K := fun x => {input ℓ a o x}

/-- One region independent of the protected value. -/
def region : CTm T [Ty.base SSA.Std.SBase.lck, Ty.base SSA.Std.SBase.loc] (Comp.all9BA _) K .reg :=
  .acquire (.var .z) (.op SSA.Std.SEOpD16.read (.var (.s .z))
    (.release (.var (.s .z)) (.app .stoup (.var .z))))

/-- Read between a single acquisition and release. -/
def probe (ℓ a : ℕ) : T.Tr ((model ℕ).lab K) :=
  acquireN ℓ (Tree.bind (Tree.thrF ((model ℕ).act SSA.Std.SEOpD16.read a))
    (fun v => releaseN ℓ (Tree.ret v)))

end
end SSA.Pool.SameToken.Example
