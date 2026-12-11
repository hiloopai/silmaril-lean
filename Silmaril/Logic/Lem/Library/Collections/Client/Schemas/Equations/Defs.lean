module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Literals
public import Silmaril.Logic.Lem.Recursion.Ranked.Equality

/-! # Comparing named closed collection terms using their installed equality -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Equations
open Core Elaboration Literals
variable {w : World} {a : Ty 0}

abbrev value (t : Closed w a) := @Term.value _ w.types _ _ w.runtime t Fin.elim0

def equation (op : Closed w (Recursion.Ranked.cmp a)) (x y : Closed w a) :=
  formula (lem_app% op [x, y])

def empty (u : Symbol w .empty) (a : Ty 0) (d : Closed w .bool) : Closed w (set a) :=
  .app ((ref u a).term rfl) d

def blank (k : Codec w) (a : Ty 0) : Closed w (set a) :=
  letI := w.types
  .app k.write (.lam (.bool false))

abbrev SetTerm (w : World) := Closed w (set .nat)
abbrev Items (w : World) := List (Closed w .nat)

def union (u : Symbol w .union) (d : Closed w .bool) (x y : SetTerm w) : SetTerm w :=
  lem_app% ((ref u .nat).term rfl) [d, x, y]

def insert (u : Symbol w .insert) (d : Closed w .bool) (x : Closed w .nat) (s : SetTerm w) : SetTerm w :=
  lem_app% ((ref u .nat).term rfl) [d, x, s]

def fromList (L : LogicLib w) (u : Symbol w .fromList) (d : Closed w .bool) (xs : Items w) : SetTerm w :=
  letI := w.types
  lem_app% ((ref u .nat).term rfl) [d, L.literal .nat xs]

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Equations
