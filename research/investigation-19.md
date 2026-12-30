# Scope and parsing

[Pollyaxis research](README.md) · Investigation 19

An operator in one module can only affect an expression where its declaration is available.

[Related engine code](../src/lib/pollyaxis/syntax-environment.ts)

Specification sections listing this investigation in Appendix A.1 — [3](../specification/README.md#section-3), [4](../specification/README.md#section-4), [8](../specification/README.md#section-8), [11](../specification/README.md#section-11), [14](../specification/README.md#section-14).

## Sources cited for this investigation

- Swift, *Advanced Operators*. https://docs.swift.org/latest/documentation/the-swift-programming-language/advancedoperators/
- Haskell 2010 Report, *Fixity Declarations*. https://www.haskell.org/onlinereport/haskell2010/haskellch4.html#x10-820004.4.2
- Rust Reference, *Operator expressions*. https://doc.rust-lang.org/reference/expressions/operator-expr.html
- Rust Reference, *Implementations*. https://doc.rust-lang.org/reference/items/implementations.html
- Julia, *Methods*. https://docs.julialang.org/en/v1/manual/methods/
- Scala 3 Reference, *Operators*. https://docs.scala-lang.org/scala3/reference/changed-features/operators.html
