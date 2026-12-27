# NS-P14 · R06 in progress

The four new sections extend [R05](../R05/) to inverse questions, sharp stability thresholds, projective monomial curves and higher dimension. The integrated manuscript and source archive are in preparation.

Run python3 -B decode.py 7 b1=24 b4=119 to detect the full interval and recover its multiplicity class. For a noisy full progression add --metric max to minimize the largest normalized discrepancy.

Run python3 -B scores.py L B_at_1 B_at_2 for the asymptotic omission count and residue estimates. The first estimate uses the sharp threshold for the two readings. The residue estimate uses a nearest point on the limiting triangle.

Run python3 -B extremal.py 3 2 3 for the sharp universal bound. The maximizing construction in this larger class of rings allows nilpotents.
