module

public import Silmaril.SSA.Krishnaswami.Conc.MetaComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaNewInhale.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S7) `new-inhale` does not preserve typing from left to right
(notes/concurrent/theorems.md 6.1)

`new n. r = inhale n : Loc. emp; r`.  The rule `new` gives the body `n # Γ`; the rule `inhale` of
`emp` gives it nothing.  So a body that needs `n # Γ` is typed under `new` and not under `inhale`:

* `CDerOn.new_jump_fresh`: at the stoup `(n : Loc) ⇒ (n # Γ) ! φ`, the region `new n. k n` is typed at
  every precondition.
* `CDerOn.not_inhale_jump_fresh`: at that stoup, `inhale n : Loc. emp; k n` is not typed at `⊤`, if
  some location has a name of some environment of `Γ`.

The types of the stoup are found by generation: `GenLab.stoup_aux`, with `LTyR.PreLe`, the order of
the preconditions of two label types, which `sub`, `meet` and `∃` keep.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- The preconditions of `M` entail those of `L`. -/
def LTyR.PreLe : {l : S.LTy} → LTyR I Γ l → LTyR I Γ l → Prop
  | _, .arr _ P _, .arr _ Q _ => Q.Entails P
  | _, .prod L M, .prod L' M' => PreLe L L' ∧ PreLe M M'
  | _, .top, .top => True

theorem SubD.preLe : {l : S.LTy} → {L M : LTyR I Γ l} → SubD L M → L.PreLe M
  | _, _, _, .arr h _ => h
  | _, _, _, .prod h h' => ⟨h.preLe, h'.preLe⟩
  | _, _, _, .top => trivial

theorem LTyR.PreLe.trans : {l : S.LTy} → {L M N : LTyR I Γ l} → L.PreLe M → M.PreLe N →
    L.PreLe N
  | _, .arr _ _ _, .arr _ _ _, .arr _ _ _, h, h' => fun γ _ hw => h γ (h' γ hw)
  | _, .prod _ _, .prod _ _, .prod _ _, h, h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  | _, .top, .top, .top, _, _ => trivial

/-- What generation says of the stoup: its types have the preconditions of the label type of the
stoup, or stronger ones. -/
def StoupPre {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .stoup, M => L.PreLe M
  | _, _, _ => True

end Ref

end SSA
