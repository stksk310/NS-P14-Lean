# NS-P14 · R06 in progress

This checkpoint contains the inverse and stability results. Both sections use the notation of [R05](../R05/). The combined paper, higher-dimensional results and full test suite are in progress.

Run python3 -B decode.py 7 b1=24 b4=119 to detect the full interval and recover its multiplicity class. For a noisy full progression add --metric max to minimize the largest normalized discrepancy.

Run python3 -B scores.py L B_at_1 B_at_2 for the asymptotic two-reading estimator. This has no general finite-length guarantee.
