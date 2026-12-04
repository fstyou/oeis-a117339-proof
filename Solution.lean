module

public import A117339.Alignment

public section

namespace OMA.S_oeis_a117339

/-- Every orbit started at a positive pair eventually repeats with a positive period. -/
theorem main :
    ∀ first second : ℕ, 0 < first → 0 < second →
      ∃ start period : ℕ, 0 < period ∧
        ∀ n ≥ start, term first second (n + period) = term first second n :=
  A117339Conditional.periodic_of_polynomial_logarithms
    A117339Separation.polynomialLogSmoothBound_of_baker

end OMA.S_oeis_a117339
