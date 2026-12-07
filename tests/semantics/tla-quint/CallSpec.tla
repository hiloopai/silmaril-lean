------------------------------- MODULE CallSpec -------------------------------

EXTENDS Integers, Apalache

VARIABLE
  (*
    @type: Int;
  *)
  x

VARIABLE
  (*
    @type: Int;
  *)
  y

(*
  @type: ((Int, Int) => Bool);
*)
Start(a, b) == x = a /\ y = b

(*
  @type: ((Int, Int) => Bool);
*)
Step(u, v) == x = u /\ x' := v /\ y' := y

(*
  @type: ((Int) => Bool);
*)
Begin(a) == x' := a /\ y' := 0

(*
  @type: (() => Bool);
*)
spec == Start(0, 0) /\ [][Step(0, 1)]_<<x, y>>

(*
  @type: (() => Bool);
*)
swapped == Start(1, 0) /\ [][Step(1, 0)]_<<x, y>>

(*
  @type: (() => Bool);
*)
back == Start(0, 0) /\ [][Step(1, 0)]_<<x, y>>

(*
  @type: (() => Bool);
*)
narrow == Start(0, 0) /\ [][Step(0, 1)]_x

(*
  @type: (() => Bool);
*)
init0 == Start(0, 0)

(*
  @type: (() => Bool);
*)
next0 == Step(0, 1)

(*
  @type: (() => Bool);
*)
named == init0 /\ [][next0]_<<x, y>>

================================================================================
