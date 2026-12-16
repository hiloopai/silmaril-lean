module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.RelabelX.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostMach.Thms
public import Silmaril.SSA.Krishnaswami599.RA.Atomic.World.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.ViewMono.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostWorld.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ S₁ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Ret k)] [∀ k, Nominal 𝔸 (S₁.Arg k)] [∀ k, Nominal 𝔸 (S₁.Ret k)]
  {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml]

/-! ## The clauses -/

variable (El W) in
/-- A clause at the kind `k` of `S₁`, as a clause at the kind `ιl k` of the actions with the ghost
operations: the same predicate. -/
def XCl.inl {k : S₁.Kind} (C : XCl 𝔸 S₁ Mem Fml k) :
    XCl 𝔸 (ghostSig 𝔸 S₁ El W) Mem Fml (.inl k) where
  holds := C.holds
  mono hK h := C.mono hK h
  grow h := C.grow h
  weaken hD h := C.weaken hD h
  frame hj h := C.frame hj h
  above hV h := C.above hV h

variable (El W) in
/-- The family `E` at the actions of `S₁`, and no clause at a ghost kind. -/
def XFam.ghost (E : XFam 𝔸 S₁ Mem Fml) : XFam 𝔸 (ghostSig 𝔸 S₁ El W) Mem Fml
  | .inl k => (E k).map (XCl.inl El W)
  | .inr _ => none

/-! ## The world -/

variable {MR₀ : Machine 𝔸 (S₁.withView 𝔸) Mem₀} {MR : Machine 𝔸 (S₁.withView 𝔸) Mem}

variable (El) in
/-- **The machine of the pool with the ghost step, beside the machine of the whole with the ghost
step.**  The ghost step of the pool reads `e₀` of its memory, and that of the whole reads `e₀` of
the memory of the pool: a ghost step reads nothing that the pool has not.  (W1) of the states `W`
is for "a ghost step leaves the memory". -/
def Beside.ghost (hW1 : NomSepAlg.W1 𝔸 W) (MB : Beside MR₀ MR) (e₀ : Mem₀ → W)
    (M₀ : Machine 𝔸 S₀ W) :
    Beside (ghostMach El MR₀ e₀ M₀) (ghostMach El MR (fun zm => e₀ (MB.mem zm)) M₀) where
  mem := MB.mem
  fault := by
    rintro ⟨k | γ, x⟩ zm h
    · exact MB.fault (a := (⟨k, x⟩ : (S₁.withView 𝔸).Act)) h
    · exact (ghostMach_ghost_ne_none MR₀ e₀ M₀).2
        ((ghostMach_ghost_ne_none MR (fun zm => e₀ (MB.mem zm)) M₀).1 h)
  step := by
    rintro ⟨k | γ, x⟩ zm B b m' h hB
    · exact MB.step (a := (⟨k, x⟩ : (S₁.withView 𝔸).Act)) h hB
    · obtain ⟨𝓟, V⟩ := x
      obtain ⟨b, V'⟩ := b
      obtain ⟨rfl, rfl, rfl, O, hO, hb⟩ := (ghostMach_actStep_ghost hW1 MR₀ e₀ M₀).1 h
      exact ⟨zm, (ghostMach_actStep_ghost hW1 MR (fun zm => e₀ (MB.mem zm)) M₀).2
        ⟨rfl, rfl, rfl, O, hO, hb⟩, rfl⟩

variable (El) in
/-- **The extension of the world, for the machines with the ghost step**: the same invariant.  An
action of `S₁` is as before.  A ghost kind has no clause, and a ghost step leaves the memory, so
it keeps the invariant. -/
def WExt.ghost (hW1 : NomSepAlg.W1 𝔸 W) {MB : Beside MR₀ MR} {E : XFam 𝔸 S₁ Mem Fml}
    (Wx : WExt MB E) (e₀ : Mem₀ → W) (M₀ : Machine 𝔸 S₀ W) :
    WExt (Beside.ghost El hW1 MB e₀ M₀) (XFam.ghost El W E) where
  Inv := Wx.Inv
  base := by
    intro k v V x zm zm' B b hE hI hs
    rcases k with k | γ
    · exact Wx.base (Option.map_eq_none_iff.1 hE) hI hs
    · obtain ⟨b, V'⟩ := b
      obtain ⟨-, -, rfl, -⟩ :=
        (ghostMach_actStep_ghost hW1 MR (fun zm => e₀ (MB.mem zm)) M₀).1 hs
      exact hI
  extra := by
    intro k C hC v D V p x G Gx z K hI hj1 hj2 hz hV hv hh
    rcases k with k | γ
    · obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.1 hC
      exact Wx.extra hC₀ hI hj1 hj2 hz hV hv hh
    · cases hC

end RAV

end SSA
