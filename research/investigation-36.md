# Parameter kinds

[Pollyaxis research](README.md) · Investigation 36

A type, an axis and a structure play different roles in a generic declaration. An argument must fit its parameter’s kind.

[Related engine code](../src/lib/pollyaxis/types.ts)

Specification sections listing this investigation in Appendix A.1 — [3](../specification/README.md#section-3), [5](../specification/README.md#section-5), [12](../specification/README.md#section-12), [13](../specification/README.md#section-13), [14](../specification/README.md#section-14).

## Sources cited for this investigation

- GHC User’s Guide, *Explicitly-kinded quantification*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/kind_signatures.html
- GHC User’s Guide, *Kind polymorphism*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/poly_kinds.html
- Rust Reference, *Generic parameters*. https://doc.rust-lang.org/reference/items/generics.html
- Dunfield, J. and Krishnaswami, N. R. (2019), “Bidirectional Typing”. https://arxiv.org/abs/1908.05839
- Agda, *Implicit Arguments*. https://agda.readthedocs.io/en/latest/language/implicit-arguments.html
- Lean Language Reference, *Universes*. https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/
- GHC User’s Guide, *Datatype promotion (DataKinds)*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/data_kinds.html
- JAX, *Shape polymorphism*. https://docs.jax.dev/en/latest/export/shape_poly.html
- Futhark Language Reference, *Size Types*. https://github.com/diku-dk/futhark/blob/master/docs/language-reference.rst
- Pierce, B. C. (2002), *Types and Programming Languages*. https://www.cis.upenn.edu/~bcpierce/tapl/
- Dreyer, D. (2005), *Understanding and Evolving the ML Module System*. PhD thesis, Carnegie Mellon University. https://www.cs.cmu.edu/~dreyer/thesis.pdf
- Kennedy, A. J. (1996), *Programming Languages and Dimensions*. PhD thesis, University of Cambridge. https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-391.pdf
- Lean 4 Language Reference. https://lean-lang.org/doc/reference/latest/
