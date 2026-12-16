module

public import Silmaril.SSA.ContextsComparison.Observed.Thms

/-!
# A loop in Neel Krishnaswami's parametric concurrent calculus

New countermodel for observational representation at the pinned region
contract. See `NOTICES/KrishnaswamiSSA` for provenance and revision.
-/

@[expose] public section

noncomputable section

namespace SSA.ContextsComparison.Opaque

open Ref Nom SepAlg SSA.Std
open scoped ProdAlg

/-- Two exclusive, nameless resources. Reuse the pin's algebra of exclusive
values. These two state components are separate from the logical token. -/
abbrev World := Obs × Obs
abbrev on : Obs := .obs ⊤ ∅
abbrev red : World := (on, .none)
abbrev blue : World := (.none, on)
abbrev both : World := (on, on)

/-- Keep the standard pure types, scheduler choice and all ghost operations. -/
abbrev I := (model ℤ).restate World
abbrev Piece := Part ℤ World Unit

local instance : SepAlg (Tok ℤ Unit) := (inferInstance : NomSepAlg ℤ (Tok ℤ Unit)).toSepAlg

def piece (w : World) : Piece := (w, emp)

theorem piece_fixed (π : FinPerm ℤ) (w : World) : π • piece w = piece w := by
  change (w, π • (emp : Tok ℤ Unit)) = (w, emp)
  rw [NomSepAlg.smul_emp]

/-- The one thread invariant is inhabited and precise. Neither half of
its resource is sufficient for a fork or a lock allocation. -/
@[reducible] def threads : ThrModel I where
  Fml := Unit
  sem _ := {piece both}
  sem_smul π _ _ h := by rw [Set.mem_singleton_iff] at h ⊢; rw [h, piece_fixed]
  lvl _ := 0
  lvl_smul _ _ := rfl
  tid := .tid
  tidN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  lck := .lck
  lckN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- Scheduler choice is enabled from the empty resource, with any frame.
The data instructions have empty preconditions. -/
def specs : Specs I where
  sp f :=
    { G := .unit
      pre := fun _ _ => {h | f = Std.SEOp.ch ∧ h = emp}
      post := fun _ _ _ => {emp}
      pre_smul := fun _ _ _ _ h => h
      post_smul := fun _ _ _ _ _ h => h }
  fresh _ := False
  ax _ _ _ _ := False

/-- The model adds no equations for regions. -/
abbrev noLaws : CAx threads := fun _ _ _ _ => False

abbrev other : Obs := .obs ⊤ {0}

/-- The same level, but different obligation sets. -/
def input (G : Ctx sig) : CAssn threads G where
  sat _ := {(piece red, on), (piece blue, other)}
  smul_mem π _ _ h := by
    rcases h with rfl | rfl
    · exact .inl (congrArg (fun p => (p, on)) (piece_fixed π red))
    · exact .inr (congrArg (fun p => (p, other)) (piece_fixed π blue))

abbrev flag : sig.Ty := .sum .unit .unit
abbrev args : Ctx sig := [flag]
abbrev exits : sig.LTy := .prod (.arr .unit) (.arr flag)
abbrev done : LTyR threads.parts [] (.arr .unit) := .arr .unit .top Fx.one
abbrev again : LTyR threads.parts [] (.arr flag) := .arr flag (input args) Fx.one
abbrev label : LTyR threads.parts args exits := (done.prod again).wk

/-- Two calls are necessary to return when the first advances and the
second exits. Changing either decision can make the loop silent. -/
def loop : CCtx threads args exits [] (.arr .unit) .reg :=
  .app (.fixR .stoup (.lam .hole)) (.inl .unit)

/-- One bit controls the jump from the left argument and one the jump from the right. -/
def region (advance exit : Bool) : CTm threads args exits .reg :=
  .case (.var .z)
    (.app (.snd .stoup) (if advance then .inr .unit else .inl .unit))
    (if exit then .app (.fst .stoup) .unit else .app (.snd .stoup) (.inr .unit))

abbrev Fills := Pool.Fill ℤ I.sig threads.Fml (regHoles I args exits)
abbrev contract := regTy label (input args)

/-- Exactly the pin's closed scheduler observation, with both resources
present. The external frame in the counterexample is blue. -/
abbrev closed {X : Type} [Nominal ℤ X] (c : threads.Tr X) :=
  I.Mt.withSched.out (run (St.init (Tree.forget c))) both

/-- The nonfaulting outcome set contains at least one return. -/
def HasExit {X : Type} [Nominal ℤ X] (c : threads.Tr X) : Prop :=
  ∃ O o, closed c = some O ∧ some o ∈ O

end SSA.ContextsComparison.Opaque
