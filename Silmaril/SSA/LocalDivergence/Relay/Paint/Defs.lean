module

public import Silmaril.SSA.LocalDivergence.Relay.Sem.Thms

/-!
# Replacing a relay credential throughout a pool

The table and separation algebra are from Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open Pool

/-- Update values at their existing keys. -/
def mapEntries {V : Type} (f : ℤ → V → V) (m : FMap ℤ V) : FMap ℤ V where
  dom := m.dom
  val a := (m.val a).map (f a)
  hdom a := by rw [m.hdom]; cases m.val a <;> simp

def paintFormula (y : ℤ) (c : Credit) (a : ℤ) (f : Formula) : Formula :=
  if a = y then .credential c else f

def paintCell (y : ℤ) (c : Credit) (a : ℤ) (d : LCell Formula) : LCell Formula :=
  { d with fml := paintFormula y c a d.fml }

/-- Replace the formula of any share of lock `y`, retaining the share,
its held bit and all other components of the part. -/
def paint (y : ℤ) (c : Credit) (p : PartR) : PartR :=
  (p.1, p.2.1, mapEntries (paintCell y c) p.2.2.1, p.2.2.2)

def paintLockState (y : ℤ) (c : Credit) : LockE PartR → LockE PartR
  | .free r => .free (paint y c r)
  | .held => .held

def paintThreadState (y : ℤ) (c : Credit) : ThrE PartR → ThrE PartR
  | .running => .running
  | .stopped p => .stopped (paint y c p)

def paintLock (y : ℤ) (c : Credit) (a : ℤ) (e : Formula × LockE PartR) :
    Formula × LockE PartR :=
  (paintFormula y c a e.1, paintLockState y c e.2)

def paintThread (y : ℤ) (c : Credit) (e : Formula × ThrE PartR) : Formula × ThrE PartR :=
  (e.1, paintThreadState y c e.2)

/-- Change the formula at `y` and apply the same update to every stored part. -/
def tblPaint (y : ℤ) (c : Credit) (T : Tbl ℤ World Formula) : Tbl ℤ World Formula :=
  ⟨mapEntries (paintLock y c) T.lk, mapEntries (fun _ => paintThread y c) T.th⟩

/-- The resource correspondence leaves the choice of thread trees open. -/
structure Painted {X : Type} (y : ℤ) (c : Credit) (σ τ : Config X) : Prop where
  tbl : τ.toTbl = tblPaint y c σ.toTbl
  pool : ∀ t, (τ.pool.val t).map Prod.snd = (σ.pool.val t).map (fun e => paint y c e.2)
  tok : τ.tok = σ.tok
  rest : τ.rest = paint y c σ.rest
  out : ∀ t, τ.out.val t = (σ.out.val t).map (fun v => (v.1, paint y c v.2))

end SSA.LocalDivergence.Relay
