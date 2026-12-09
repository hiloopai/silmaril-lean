---- MODULE TLCSource ----
EXTENDS Naturals, TLC

F == 1 :> 10 @@ 2 :> 20
G == 2 :> 30 @@ 3 :> 40
Both == F @@ G
Shared == Both[2] = 20
LeftOnly == Both[1] = 10
RightOnly == Both[3] = 40
Keys == DOMAIN Both = {1, 2, 3}
Flipped == (G @@ F)[2] = 30
EmptyLeft == [k \in {} |-> 0] @@ F = F
Grouped == (F @@ G) @@ 4 :> 50 = F @@ (G @@ 4 :> 50)
OutOfDomain == Both[4]
NonFunction == TRUE @@ F

VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
