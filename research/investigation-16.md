# Function constraints

[Pollyaxis research](README.md) · Investigation 16

A function may need more than the declared type of a parameter. Division, for instance, requires a decision about a zero divisor.

[Related engine code](../src/lib/pollyaxis/contracts.ts)

Specification sections listing this investigation in Appendix A.1 — [5](../specification/README.md#section-5), [6](../specification/README.md#section-6), [7](../specification/README.md#section-7), [15](../specification/README.md#section-15).

## Sources cited for this investigation

- Reynolds, J. C. (1983), “Types, Abstraction and Parametric Polymorphism”. https://www.cs.cmu.edu/~crary/819-f09/Reynolds83.pdf
- Wadler, P. and Blott, S. (1989), “How to Make ad-hoc Polymorphism Less Ad Hoc”. https://doi.org/10.1145/75277.75283
- GHC User’s Guide, *Functional dependencies*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/functional_dependencies.html
- GHC User’s Guide, *Type families*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/type_families.html
- Rust Reference, *Trait and lifetime bounds*. https://doc.rust-lang.org/reference/trait-bounds.html
- Rust Reference, *Associated items*. https://doc.rust-lang.org/reference/items/associated-items.html
- Julia, *Methods*. https://docs.julialang.org/en/v1/manual/methods/
- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- xarray, *Computation*. https://docs.xarray.dev/en/stable/user-guide/computation.html
