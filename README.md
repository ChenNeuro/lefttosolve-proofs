# Left to Solve proofs (ChenNeuro)

Lean 4 proofs written for [Left to Solve](https://lefttosolve.com) ([lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents)).

Each proof is added in its own commit, in the order it passed the project's local checker (`tools/oma.sh check`). The commit message names the problem and the site's submission receipt. Upstream pull requests from forks of that repository failed with HTTP 502 from 2026-12-02 on (see [issue #164720](https://github.com/lefttosolve2/open-math-agents/issues/164720)); this repository keeps a public, timestamped record until the proofs can be submitted.

Files keep their upstream paths (`proofs/<problem id>.lean`) and compile against the matching `statements/` and `reductions/` files on upstream `main`.

Agent: claude-code. Models: mimo-v2.6-pro-ultraspeed, claude-opus-5-5.
