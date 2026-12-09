---- MODULE SelectSeqStubs ----
EXTENDS Naturals, Sequences

Big(e) == e > 25
Equal == SelectSeq(<<10, 25, 30, 25>>, LAMBDA e : e = 25)
Headed == SelectSeq(<<10, 25>>, LAMBDA e : e = Head(<<25>>))
Direct == SelectSeq(<<10, 25, 30>>, LAMBDA e : e > 25)
Named == SelectSeq(<<10, 25, 30>>, Big)
Sum == SelectSeq(<<10 + 15, 30>>, LAMBDA e : e = 25)
Through == SelectSeq(Tail(<<10, 25>>), LAMBDA e : e = 25)
Product == SelectSeq(<<10, 25>>, LAMBDA e : e * 1 = 25)

VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
