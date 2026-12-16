module

public import Silmaril.SSA.RepresentationHavoc.Cache.Defs
import Silmaril.Proofs.SSA.RepresentationHavoc.Cache

/-! New positive and negative H2 tests using Neel Krishnaswami’s standard heap. -/

public section

namespace SSA.Ref.RepresentationHavoc.Cache

open SSA.Std Nom SepAlg
open scoped Pointwise
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}


/-- At a fixed address, the private cell can be uniquely removed. -/
theorem layout_precise (c : Loc Γ) : Precise (layout (𝔸 := 𝔸) c) :=
  Proofs.layout_precise c

/-- Reading a known value agrees with returning it directly. -/
theorem source (l : Loc Γ) (v : Value Γ) :
    EqReg (publicPost (𝔸 := 𝔸) l v) (load l) (.exit v) (pt l v) :=
  Proofs.source l v

/-- An ordinary read preserves the two footprints and the frame. -/
theorem load_tracks (l c : Loc Γ) (v : Value Γ) (γ : (model 𝔸).env Γ) :
    Tracks (model 𝔸) ((pt l v).sat γ) ((ptAny c).sat γ) ((publicPost l v).at γ)
      ((layout c).at γ) ((load l).den γ) ((load l).den γ) :=
  Proofs.load_tracks l c v γ

/-- Writing the private copy implements the identity on the public result. -/
theorem refresh_tracks (l c : Loc Γ) (v : Value Γ) (γ : (model 𝔸).env Γ) (x : Val 𝔸) :
    Tracks (model 𝔸) ((publicPost l v).at γ x) ((layout c).at γ x)
      ((publicPost l v).at γ) ((layout c).at γ) (Tree.ret x) ((refresh c).den γ x) :=
  Proofs.refresh_tracks l c v γ x

/-- Compose the load and refresh through the intermediate label. -/
theorem cached_implements (l c : Loc Γ) (v : Value Γ) :
    Implements (pt (𝔸 := 𝔸) l v) (ptAny c) (layout c) (load l) (cached l c) :=
  Proofs.cached_implements l c v

/-- The direct return leaves the private contents alone. -/
theorem direct_implements (l c : Loc Γ) (v : Value Γ) :
    Implements (pt (𝔸 := 𝔸) l v) (ptAny c) (layout c) (.exit v) (.exit v) :=
  Proofs.direct_implements l c v

/-- H2 for the two-cell representation, including partial typings at the joint postcondition. -/
theorem after_havoc (l c : Loc Γ) (v : Value Γ) :
    EqReg (represented (publicPost (𝔸 := 𝔸) l v) (layout c))
      ((cached l c).ssubst (eta (layout c))) ((RTm.exit v).ssubst (eta (layout c)))
      ((pt l v).star (ptAny c)) :=
  Proofs.after_havoc l c v

/-- A stale private copy witnesses failure of raw agreement in the empty frame. -/
theorem stale_distinguishes (l c : Loc Γ) (v : Value Γ) (γ : (model 𝔸).env Γ)
    (distinct : (model 𝔸).val c γ ≠ (model 𝔸).val l γ) (old : Val 𝔸)
    (stale : old ≠ (model 𝔸).val v γ) :
    ¬ AgreeReg (cached (𝔸 := 𝔸) l c) (.exit v) ((pt l v).star (ptAny c)) :=
  Proofs.stale_distinguishes l c v γ distinct old stale

/-- Unconditional negative test with distinct addresses and contents 0 and 1. -/
theorem counterexample :
    ¬ AgreeReg (cached (𝔸 := ℕ) data slot) (.exit zero) ((pt data zero).star (ptAny slot)) :=
  Proofs.counterexample

end SSA.Ref.RepresentationHavoc.Cache
