# Gelfond–Schneider AFP entry

This entry contains three sessions, each in its own directory. The single
[`ROOT`](ROOT) declares them in dependency order:

1. [`Bounded_Integer_Kernels`](Bounded_Integer_Kernels/Integer_Kernel_Bounds.thy) proves bounded integer kernel results also used by Roth.
2. [`Finite_Embedding_Bounds`](Finite_Embedding_Bounds/README.md) lifts those bounds through finite families of complex embeddings.
3. [`Gelfond_Schneider`](Gelfond_Schneider/README.md) proves the transcendence theorem.

The theories and documents were moved from the three staged entry directories;
no theory was copied. The session and qualified theory names remain the same.
From `Auto-Proofs`, build the complete entry with:

```sh
/Applications/Isabelle2026.app/bin/isabelle build \
  -d /Users/lawrpau/isabelle/afp/devel/thys \
  -o document=pdf -D AFP_Staging/Gelfond_Schneider
```

Roth uses the `Bounded_Integer_Kernels` session. Register this entry directory
(or the enclosing `AFP_Staging/ROOTS`) when building Roth locally.
