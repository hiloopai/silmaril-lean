# Guarded Sail bulk loops under TSO and RA

The interface for [RangeCSL](../../../../../SSA/RangeCSL/README.md) uses
a predicate on absolute byte addresses. `Covers` requires it to include
the destination and any source, which may alias for a move. `Agree`
compares two partial heaps on that set. The intended observations are
the destination reply and the protected contents at return.

The loop issues ordinary requests through Sail's existing handlers.
For TSO, the protected view includes the issuer's pending writes until
drainage. For RA, the issuer must know the latest modification timestamps
on the protected bytes. Other threads may act on disjoint locations.
These are endpoint properties without any guarantee of indivisibility.
