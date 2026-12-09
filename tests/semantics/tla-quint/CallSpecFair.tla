-------------------------- MODULE CallSpecFair --------------------------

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
Reset == x = 1 /\ x' := 0 /\ y' := y

(*
  @type: (() => Bool);
*)
cycle == Step(0, 1) \/ Reset

(*
  @type: (() => Bool);
*)
fair == Start(0, 0) /\ [][Step(0, 1)]_<<x, y>> /\ WF_<<x, y>>(Step(0, 1))

(*
  @type: (() => Bool);
*)
strong == Start(0, 0) /\ [][Step(0, 1)]_<<x, y>> /\ SF_<<x, y>>(Step(0, 1))

(*
  @type: (() => Bool);
*)
both == Start(0, 0) /\ [][cycle]_<<x, y>> /\ WF_<<x, y>>(Step(0, 1)) /\ SF_x(Reset)

(*
  @type: (() => Bool);
*)
bullets ==
  /\ Start(0, 0)
  /\ [][Step(0, 1)]_<<x, y>>
  /\ WF_<<x, y>>(Step(0, 1))

==========================================================================
