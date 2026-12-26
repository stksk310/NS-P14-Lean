# NS-P14 · R05 working notes

This checkpoint explores candidate formulas for weighted Betti gaps after R04. Proofs and checks are in progress. The programs evaluate the proposed formulas and cannot validate their hypotheses independently.

- Run `python3 -B envelope.py 7 --z 1` to evaluate the minimum candidate total gap. Use `--weights 1 0 2 0 0 1` for nonnegative rank weights or `--m 12` to specify a short progression. The default retains both endpoints. Use `--free` to drop the right endpoint requirement.
- Run `python3 -B phases.py 7` with SymPy to isolate the positive parameters where the optimal candidate changes. The labels E and I refer to a deletion at index 1 or 2 respectively. The integer is the representative D of 1−m modulo v in {1,…,v}. X1 and X2 refer to two exceptional double deletions at v = 5.

[R04 and its two companion notes](../R04/)
