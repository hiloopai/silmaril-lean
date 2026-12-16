// Compile the declarations with debug data, then compile the ABI probe without it.
#ifdef ALIGNED
#define ALIGN alignas(16)
#else
#define ALIGN
#endif

struct Hidden;
struct ALIGN Node {
  struct Pair { unsigned a, b; };
  struct Twin { unsigned a, b; };
  using Link = const Node *;
  Pair value;
  Link next;
  volatile Hidden *other;
  Twin *peer;
};

#ifndef PROBE
Node root;
Node::Twin twin;
double unrelated;
#else
#include <stddef.h>
#include <stdio.h>

static_assert(__is_same(decltype(Node::next), const Node *), "qualified back edge");
static_assert(__is_same(decltype(Node::other), volatile Hidden *), "opaque referent");
static_assert(__is_same(decltype(Node::peer), Node::Twin *), "nominal pointee");
static_assert(!__is_same(Node::Twin, Node::Pair), "distinct nominal types");

static void fact(size_t n) { printf("%zu\n", n); }

template <class T> static void layout() {
  fact(sizeof(T));
  fact(alignof(T));
}

int main() {
  layout<unsigned>();
  layout<Node>();
  layout<Node::Pair>();
  layout<Node::Twin>();
  layout<Node::Link>();
  layout<decltype(Node::other)>();
  layout<decltype(Node::peer)>();
  fact(offsetof(Node, value));
  fact(offsetof(Node, next));
  fact(offsetof(Node, other));
  fact(offsetof(Node, peer));
  fact(offsetof(Node::Pair, a));
  fact(offsetof(Node::Pair, b));
  fact(offsetof(Node::Twin, a));
  fact(offsetof(Node::Twin, b));
}
#endif
