module

public import Silmaril.SSA.QuotientIteration.Bounded.Closure.Thms

/-! # Projection to the existing pool quotient and its safe arrows -/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.Bounded

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {s d : Finset 𝔸} {m : FsTree 𝔸 (thrSigF 𝔸 F S) X}
    {a : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y}
    {b : Y → FsTree 𝔸 (thrSigF 𝔸 F S) Z}

variable (H : Hypotheses M sem) {f : X → Comp M sem Y} {g : Y → Comp M sem Z}

def proj (h : Returns M sem s m) : Comp M sem X := ⟨toPool M sem m, s, m, h, rfl⟩

noncomputable def ret (x : X) : Comp M sem X :=
  proj ((Bound.ret (M := M) (sem := sem) ∅).returns x)

theorem Represents.lift (h : Represents f a) : Lift (fun x => (f x).val) a := by
  obtain ⟨⟨s, hs⟩, hp⟩ := h
  exact ⟨hs.adm, fun x => ⟨(hs.returns x).safe, hp x⟩⟩

theorem Comp.eligible (v : Comp M sem X) : Eligible v.val := by
  obtain ⟨_, _, h, eq⟩ := v.property
  exact ⟨_, h.safe, eq⟩

def arrow (f : X → Comp M sem Y) (h : Adm f) : Arrow M sem X Y :=
  ⟨fun x => (f x).val, h.imp fun _ a => a.lift⟩

/-- Default for a function outside the admissible domain. It is the class
of the silently divergent tree. -/
noncomputable def bottom : Comp M sem X :=
  proj (s := ∅) (m := ⟨⊥, ∅, fun π _ => Tree.smul_bot π⟩)
    (fun D p _ => Machine.safeD_bot _ _ D p)

/-- Use an existing safe arrow on its original classes once it has
a single supported lift with a bound. -/
def realize {k : Arrow M sem X Y} (ha : Lift k.run a) (bd : ∃ s, Bound M sem s a) (x : X) :
    Comp M sem Y :=
  ⟨k.run x, by obtain ⟨s, hs⟩ := bd; exact ⟨s ∪ supp x, a x, hs.returns x, (ha.2 x).2⟩⟩

theorem represents_realize {k : Arrow M sem X Y} (ha : Lift k.run a) (bd : ∃ s, Bound M sem s a) :
    Represents (realize ha bd) a :=
  ⟨bd, fun x => (ha.2 x).2⟩

theorem arrow_realize {k : Arrow M sem X Y} (ha : Lift k.run a) (bd : ∃ s, Bound M sem s a) :
    arrow (realize ha bd) ⟨_, represents_realize ha bd⟩ = k :=
  Arrow.ext (fun _ => rfl)

end Silmaril.SSA.QuotientIteration.Bounded
