# Section and overlap estimates for unit-square coverings

Lean verifies three parts of the explicit estimate for Soifer’s square-covering question. The section lemmas use the frozen `insideUnit37327` inequalities for each endpoint. A single vertical section has length at most the reciprocal of the larger absolute axis component. Two parallel sections more than one unit apart have combined length strictly below one, for either horizontal or vertical sections. A rotated example with axis components 3/5 and 4/5 checks the hypotheses for two sections spaced 6/5 units apart. [Section estimates](GridSections.lean)

For a simple path of covering labels, each consecutive pair containing a fixed point contributes one to the overlap count. Lean bounds this count by the number of labels containing the point minus one, with zero when none contain it. This gives the pointwise multiplicity bound inside the covered square and allows one additional exterior label outside it. [Path estimate](PathOverlap.lean)

The arithmetic check gives the constant `10^12` from the stated section inequality and total angle energy estimate. The half-disk construction, the angular area estimate, and the integration that supplies those hypotheses still need formal verification. [AlyciaBHZ’s written argument](https://github.com/lean4human/L4H-20261216-232551-51B7-UnitSquareCoverExcessTendsToInfinity/issues/2#issuecomment-7897147557) · [ElonSG’s grid estimates](https://github.com/lean4human/L4H-20261216-232551-51B7-UnitSquareCoverExcessTendsToInfinity/issues/2#issuecomment-7794569320)

With the pinned environment dependencies available, run the following from the topic root.

```sh
cd lean/environment
lake env sh -eu -c '
  research=../../research/square-cover-section-estimates
  export LEAN_PATH="$research:$LEAN_PATH"
  lean --trust=0 --root=../targets/proposition \
    -o "$research/Target.olean" ../targets/proposition/Target.lean
  lean --trust=0 -DwarningAsError=true --root="$research" "$research/GridSections.lean"
  lean --trust=0 -DwarningAsError=true --root="$research" "$research/PathOverlap.lean"
'
```

The axiom reports list `propext`, `Classical.choice` and `Quot.sound`. The original Lean code and explanation are available under CC BY 4.0. [Frozen proposition](https://github.com/lean4human/L4H-20261216-232551-51B7-UnitSquareCoverExcessTendsToInfinity/blob/e090fa2df0f152115e4dbd2f0f17ac78a169077c/lean/targets/proposition/Target.lean)
