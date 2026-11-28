# Two matchings bound the 2-domination number

The 2-domination number is at most the number of leaves plus the matching numbers of the graph and the subgraph outside the second open neighborhood of its leaves. This proves Graffiti.pc 392d and holds without isolated vertices even in disconnected graphs.

The manuscript is in [paper.pdf](paper.pdf). [Challenge.lean](Challenge.lean) specifies the two statements. [Solution.lean](Solution.lean) proves both from Mathlib.

## Verification

With the pinned toolchain installed and its bin directory on PATH, run the following commands.

```sh
lake build
lake env leanchecker -v Challenge Solution
lake comparator --paranoid
python3 verify.py
sha256sum -c SHA256SUMS.txt
```

Ronak Patel (Avon Labs). Apache-2.0. An AI assistant helped with the proof, code and manuscript.
