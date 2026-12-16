module

public import Silmaril.SSA.Refinement.UniformDer.Standard.Thms

/-!
# Forgetting a standard heap location

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.ForgetLocation

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

abbrev loc : sigD16.LTy := .arr (.base .loc)
abbrev void : sigD16.LTy := .arr .unit

/-- Every input, on every heap, with any tokens. -/
noncomputable def all (a : sigD16.Ty) : LTyR (thr ℕ).parts [] (.arr a) :=
  .arr a ⟨fun _ => Set.univ, fun _ _ _ _ => trivial⟩ Fx.one

noncomputable abbrev M := all (.base .loc)
noncomputable abbrev K := all .unit
noncomputable abbrev Label (l k : sigD16.LTy) := CTm (thr ℕ) [] (Comp.all9BA []) l (.lab k)

noncomputable def exit : Label void void := .stoup
noncomputable def erase : Label void loc := .lam (.app .stoup .unit)
noncomputable def repeatKey : Label (.prod void loc) loc := .snd .stoup
noncomputable def repeatUnit : Label (.prod void void) void := .snd .stoup
noncomputable abbrev left := repeatKey.ssubst (.pair (.fst .stoup) (erase.ssubst (.snd .stoup)))
noncomputable abbrev right := erase.ssubst repeatUnit
noncomputable abbrev loopL := CTm.fix exit repeatKey
noncomputable abbrev loopR := erase.ssubst (.fix exit repeatUnit)

noncomputable abbrev Der := CDer (specs ℕ) (eff ℕ) (ax ℕ)

end SSA.Designated.SC.Std.ForgetLocation
