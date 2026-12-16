module

public import Silmaril.SSA.IndexedKrishnaswami.Institution
public import Silmaril.SSA.IndexedKrishnaswami.RegionRetract
public import Silmaril.SSA.CalculusInstitution.Ordinary

/-!
# Equations of indexed lexical and ordinary SSA programs

Neel Krishnaswami's ordinary SSA checks dominance separately from block
typing. The translations here preserve the entire interface and derivation.
-/

@[expose] public section

namespace SSA.Indexed

open Silmaril.SSA.CalculusInstitution Silmaril.SSA.IndexedProducts

variable {S : Sig} {Γ L : Ctx S} {d : Dialect}

/-- A complete flat program. The blocks may use indexed values and switches.
The scope, jump labels, bound telescope and dominance tree belong to the
native interface and cannot change when a spelling is expanded. -/
structure Flat (d : Dialect) (S : Sig) (Γ L : Ctx S) where
  iface : SSA.Ord.Iface S Γ L
  blk : ∀ n : iface.Node, Block d S (SSA.Ord.ent n ++ iface.use n) (iface.bnd n) (iface.jmp n)
  par : iface.KLab (fun _ => True) → Option (iface.KLab (fun _ => True))
  rooted : SSA.Ord.Flow.Rooted par
  der : iface.Der (fun _ => True) par Γ iface.inpName L iface.exitName none

def Flat.expand (p : Flat d S Γ L) : SSA.Ord.WfProg S Γ L :=
  ⟨p.iface, ⟨fun n => (p.blk n).expand⟩, p.par, p.rooted, p.der⟩

def Flat.quote (d : Dialect) (p : SSA.Ord.WfProg S Γ L) : Flat d S Γ L :=
  ⟨p.iface, fun n => Block.quote d (p.prog.blk n), p.par, p.rooted, p.der⟩

theorem Flat.expand_quote (d : Dialect) (p : SSA.Ord.WfProg S Γ L) : (quote d p).expand = p := by
  simp only [expand, quote, Block.expand_quote]

def Flat.split (d : Dialect) : Split (Flat d S Γ L) (SSA.Ord.WfProg S Γ L) :=
  ⟨expand, quote d, expand_quote d⟩

def trees (d : Dialect) : TermPresentation regions where
  Raw {S} j := Region d S j.1 j.2
  split _ := Region.split d

def programs (d : Dialect) : TermPresentation ordinary where
  Raw {S} j := Flat d S j.1 j.2
  split _ := Flat.split d

/-- Translate using the program's own derivation. -/
def Flat.region (p : Flat d S Γ L) : Region d S Γ L :=
  Region.quote d (p.der.reg p.expand.prog)

theorem Flat.expand_region (p : Flat d S Γ L) :
    p.region.expand = p.der.reg p.expand.prog := Region.expand_quote _ _

def Region.control (r : Region d S Γ L) : Control d S Γ (lty L) .reg :=
  Control.quote d r.expand.tr

theorem Region.expand_control (r : Region d S Γ L) :
    r.control.expand = r.expand.tr := Control.expand_quote _ _

end SSA.Indexed
