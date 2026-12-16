\ Euclid's algorithm for nonnegative inputs. Leave the GCD on the stack.
: gcd ( a b -- g )
  begin dup while
    swap over mod
  repeat
  drop
;

1071 462 gcd
