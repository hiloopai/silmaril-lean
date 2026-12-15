module

public import Silmaril.SSA.IndexedKrishnaswami.Lex
public import Silmaril.SSA.IndexedKrishnaswami.Ord
public import Silmaril.SSA.IndexedKrishnaswami.Retract
import Silmaril.Proofs.SSA.IndexedKrishnaswami.RegionRetract

/-! # Exact recovery of native binary syntax from ordered quotation -/

@[expose] public section

namespace SSA.Indexed

open Silmaril.SSA.IndexedProducts (Split)
open SSA.EEC (VTy Stoup)

variable {S : Sig}

theorem Region.expand_quote (d : Dialect) {Γ L : Ctx S} :
    (t : Rgn S Γ L) → (Region.quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_quote_region d

def Region.split (d : Dialect) {Γ L : Ctx S} :
    Split (Region d S Γ L) (Rgn S Γ L) :=
  ⟨expand, quote d, expand_quote d⟩

theorem Atom.expand_quote (d : Dialect) {Γ : Ctx S} {A : S.Ty} :
    (t : SSA.Ord.Val S Γ A) → (Atom.quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_quote_atom d

def Atom.split (d : Dialect) {Γ : Ctx S} {A : S.Ty} :
    Split (Atom d S Γ A) (SSA.Ord.Val S Γ A) :=
  ⟨expand, quote d, expand_quote d⟩

theorem Exit.expand_quote (d : Dialect) {Γ J : Ctx S} :
    (t : SSA.Ord.Tmr S Γ J) → (Exit.quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_quote_exit d

def Exit.split (d : Dialect) {Γ J : Ctx S} :
    Split (Exit d S Γ J) (SSA.Ord.Tmr S Γ J) :=
  ⟨expand, quote d, expand_quote d⟩

theorem Block.expand_quote (d : Dialect) {Γ Δ J : Ctx S} :
    (t : SSA.Ord.Blk S Γ Δ J) → (Block.quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_quote_block d

def Block.split (d : Dialect) {Γ Δ J : Ctx S} :
    Split (Block d S Γ Δ J) (SSA.Ord.Blk S Γ Δ J) :=
  ⟨expand, quote d, expand_quote d⟩

end SSA.Indexed
