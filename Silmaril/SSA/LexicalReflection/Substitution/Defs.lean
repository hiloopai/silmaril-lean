module

public import Silmaril.SSA.LexicalComparison.Paper.Thms
public import Silmaril.SSA.SSAReorder.Lexical.Thms
public import Silmaril.SSA.Krishnaswami.Ord.RegRen.Thms

/-!
# Composing lexical label substitutions

New syntax operations on Neel Krishnaswami's *ssa-v2*, `notes/ssa.md`
§§2.3, 5 point 3. See `NOTICES/KrishnaswamiSSA`. Each component
binds a value parameter, so changes of ambient variables are lifted.
-/

@[expose] public section

namespace SSA.LexicalReflection

open Rgn

variable {S : Sig} {Γ Δ K L M : Ctx S}

/-- Substitute ambient values under each label parameter. -/
def values (f : LSubst S Γ K L) (σ : Subst Γ Δ) : LSubst S Δ K L :=
  fun _ x => (f x).subst σ.lift

/-- Precompose with a map of labels. -/
def pre (ρ : Ren K L) (f : LSubst S Γ L M) : LSubst S Γ K M :=
  fun _ x => f (ρ x)

/-- Rename each component's exits. -/
def post (f : LSubst S Γ K L) (ρ : Ren L M) : LSubst S Γ K M :=
  fun _ x => (f x).lren ρ

/-- Substitute the second family in the first, in diagram order. -/
def compose (f : LSubst S Γ K L) (g : LSubst S Γ L M) : LSubst S Γ K M :=
  fun _ x => (f x).lsubst g.wk

end SSA.LexicalReflection
