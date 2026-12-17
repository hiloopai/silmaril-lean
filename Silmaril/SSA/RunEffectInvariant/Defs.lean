module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.AxAgree.Defs
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaRules.Thms

/-! Neel Krishnaswami, *ssa-v2*, invariant safety §7.3 (G1)
and §7.8 at `91606423ed9193770e48350c67aa21fd6071f21c`.
Silmaril formalization of his example in the revised SC heap calculus. -/

@[expose] public section

namespace SSA.RunEffects.TotalInvariant

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

abbrev T := thr ℕ
abbrev Γ : Ctx SSA.Std.sigD16 := [.base .loc]
abbrev K : SSA.Std.sigD16.LTy := .arr .unit

/-- Both child annotations allow any value at the named address. -/
def wide : FmlIn T Γ := (BodyIn.ptAny (.var .z)).fml 0
def zero : FmlIn T Γ := cellF .z 0
/-- The obligation at infinity permits a total join at level zero. -/
def token : CAssn T Γ := Designated.Ref.obsA T Γ ⊤ ∅
def pre : CAssn T Γ := zero.assn.star token
/-- Preserve the exact cell without inspecting the lockset of the token. -/
def inv : CAssn T Γ := zero.assn.star (obsAny T Γ)
def post : LTyR T.parts Γ K := .arr .unit (wide.assn.star token).wk Fx.one

def done : CTm T Γ (Comp.all Γ) K .reg := .app .stoup .unit
/-- The child exits immediately. Its wrapper stops and deposits the cell. -/
def parallel : CTm T Γ (Comp.all Γ) K .reg := .fork wide wide done (.join (.var .z) done.wk)
def serial : CTm T Γ (Comp.all Γ) K .reg := .slet (.lam done.wk) done

def initialFx := Fx.nbOnly.both (Fx.one.both (Fx.none.both Fx.one))

abbrev Der := RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) (fun _ _ => True)

/-- The output and input of ro-inv with the empty frame. -/
def target : LTyR T.parts Γ K := ((post.and inv).star .emp).seq Fx.one
def start : CAssn T Γ := (pre.and inv).star .emp

def cell (l n : ℕ) : Part ℕ (Heap ℕ) T.Fml := SSA.Std.statePart (Heap.single l (.num n))

end
end SSA.RunEffects.TotalInvariant
