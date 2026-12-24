# Do the tiers catch model misformalizations?

Written before any model output existed.

Two models (gpt-oss-20b, Llama-3.1-8B-Instruct) formalize the 64 problems in
`problems.txt`, 8 samples each at temperature 1. Every reference passes diamond.

Ground truth is `#compare`: a statement is faithful when its hypotheses and its
conclusion match the reference at every grid point. The tiers never see the
reference. Rates use distinct statements per problem; sample rates are reported
beside them. Statements outside the decidable fragment are counted, not graded.

| Bar | Pass |
|---|---|
| Compiling is not enough | ≥ 5% of compiled, gradeable samples are unfaithful |
| Gold | ≥ 90% of gold failures are unfaithful, and gold catches ≥ 50% of the unfaithful |
| Diamond | among gold passes, the unfaithful rate is ≥ 20 points higher for diamond failures than diamond passes, 95% bootstrap interval over problems above 0 |

The experiment passes when all three hold. Under 20 distinct unfaithful
statements it is inconclusive.
