module

public import Silmaril.SSA.Krishnaswami.Thread.TEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeNames.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEq.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- One unfolding of `≈_T`. -/
structure TEqFRev (R : TEqRel 𝔸 S W Fml X) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : Prop where
  /-- the names of the part are known -/
  part : supp p ⊆ D
  /-- the first tree is safe -/
  safe : M.SafeDRev sem Q Sp D c p
  /-- the second tree is safe -/
  safe' : M.SafeDRev sem Q Sp D c' p
  /-- the first segments agree along frames, with related ends -/
  seg : M.RelNom (fun G e e' h' => EndRel sem R Q Sp G e e' (h', p.2)) D (Tree.cut c)
    (Tree.cut c') p.1

/-- `≈_T`, equality at a type: the greatest relation with the clauses.  The thread trees `c` and
`c'` are equal at the part `p`, knowing `D`, for `Q` at `ret` and `Sp` at `stop`. -/
def TEqRev : TEqRel 𝔸 S W Fml X := fun Q Sp D c c' p =>
  ∃ R : TEqRel 𝔸 S W Fml X, R Q Sp D c c' p ∧
    ∀ Q Sp D c c' p, R Q Sp D c c' p → M.TEqFRev sem R Q Sp D c c' p

variable {M sem}

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem TEqFRev.mono {R R' : TEqRel 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c c' p, R Q Sp D c c' p → R' Q Sp D c c' p)
    (h : M.TEqFRev sem R Q Sp D c c' p) : M.TEqFRev sem R' Q Sp D c c' p :=
  ⟨h.part, h.safe, h.safe', h.seg.mono subset_rfl fun _ _ _ _ he => he.mono hR⟩

theorem TEqRev.unfold (h : M.TEqRev sem Q Sp D c c' p) :
    M.TEqFRev sem (M.TEqRev sem) Q Sp D c c' p := by
  obtain ⟨R, hR, hstep⟩ := h
  exact (hstep _ _ _ _ _ _ hR).mono fun Q Sp D c c' p h => ⟨R, h, hstep⟩

theorem TEqRev.fold (h : M.TEqFRev sem (M.TEqRev sem) Q Sp D c c' p) : M.TEqRev sem Q Sp D c c' p :=
  ⟨fun Q Sp D c c' p => M.TEqFRev sem (M.TEqRev sem) Q Sp D c c' p, h,
    fun _ _ _ _ _ _ h => h.mono fun _ _ _ _ _ _ h => h.unfold⟩

/-- Coinduction. -/
theorem TEqRev.coind (R : TEqRel 𝔸 S W Fml X)
    (hstep : ∀ Q Sp D c c' p, R Q Sp D c c' p →
      M.TEqFRev sem (fun Q Sp D c c' p => R Q Sp D c c' p ∨ M.TEqRev sem Q Sp D c c' p) Q Sp D c c' p)
    (h : R Q Sp D c c' p) : M.TEqRev sem Q Sp D c c' p :=
  ⟨fun Q Sp D c c' p => R Q Sp D c c' p ∨ M.TEqRev sem Q Sp D c c' p, Or.inl h,
    fun Q Sp D c c' p h => h.elim (hstep Q Sp D c c' p) fun h =>
      h.unfold.mono fun _ _ _ _ _ _ h => Or.inr h⟩

end Machine

end SSA
