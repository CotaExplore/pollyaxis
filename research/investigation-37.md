# Argument inference

[Pollyaxis research](README.md) · Investigation 37

A call may supply enough evidence to infer a generic argument. Several compatible possibilities need separate treatment.

[Related engine code](../src/lib/pollyaxis/static-checker.ts)

Specification sections listing this investigation in Appendix A.1 — [8](../specification/README.md#section-8), [12](../specification/README.md#section-12), [13](../specification/README.md#section-13), [14](../specification/README.md#section-14).

## Sources cited for this investigation

- Dunfield, J. and Krishnaswami, N. R. (2019), “Bidirectional Typing”. https://arxiv.org/abs/1908.05839
- Pierce, B. C. and Turner, D. N. (2000), “Local Type Inference”, *ACM Transactions on Programming Languages and Systems* 22(1). https://doi.org/10.1145/345099.345100
- GHC User’s Guide, *Visible type application*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/type_applications.html
- Rust Reference, *Generic parameters*. https://doc.rust-lang.org/reference/items/generics.html
- Agda, *Implicit Arguments*. https://agda.readthedocs.io/en/latest/language/implicit-arguments.html
