"""Grade samples: grade.py OUT_DIR SAMPLES.jsonl... Needs `lake build` first."""
import json
import random
import re
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from problems import load

ROOT = Path(__file__).resolve().parents[2]
REFS = {p["id"]: p for p in load()}
# Model text goes into a Lean file, so refuse anything that is not a plain term.
UNSAFE = re.compile(r"#|:=|\b(import|theorem|example|def|by|sorry|elab|macro|syntax|open|unsafe|run_\w+)\b")


def lean(ref, stmt):
    src = (f"import LeanProverSemantic\nset_option maxHeartbeats 1000000\n"
           f"#validate ({stmt})\n#compare ({ref}) with ({stmt})\n")
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "S.lean"
        f.write_text(src)
        try:
            return subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True,
                                  text=True, timeout=300).stdout
        except subprocess.TimeoutExpired as e:
            return (e.stdout or b"").decode() + "\nTIMEOUT"


def grade(key):
    pid, stmt = key
    g = {"id": pid, "statement": stmt, "compiled": False, "gold": None, "diamond": None, "faithful": None}
    if stmt is None or UNSAFE.search(stmt):
        return g | {"output": "rejected before Lean"}
    out = lean(REFS[pid]["ref"], stmt)

    def verdict(tier):
        m = re.search(rf"^{tier} +(PASS|FAIL)", out, re.M)
        return m and m[1] == "PASS"

    return g | {"compiled": "bronze   PASS" in out, "gold": verdict("gold"), "diamond": verdict("diamond"),
                "faithful": verdict("agree"), "output": out}


def rate(xs, f):
    xs = list(xs)
    k = sum(map(f, xs))
    return {"k": k, "n": len(xs), "rate": round(k / len(xs), 4) if xs else None}


def diamond_gap(rows):
    passed = [r for r in rows if r["gold"] and r["diamond"] is not None]
    fail = [not r["faithful"] for r in passed if not r["diamond"]]
    ok = [not r["faithful"] for r in passed if r["diamond"]]
    return sum(fail) / len(fail) - sum(ok) / len(ok) if fail and ok else None


def summarize(samples, graded):
    s = {"samples": len(samples),
         "refused_before_lean": sum(graded[x["id"], x["statement"]]["output"] == "rejected before Lean" for x in samples),
         "compiled": rate(samples, lambda x: graded[x["id"], x["statement"]]["compiled"])}
    rows = [graded[x["id"], x["statement"]] for x in samples]
    usable = [r for r in rows if r["gold"] is not None and r["faithful"] is not None]
    s["gradeable_of_compiled"] = rate([r for r in rows if r["compiled"]],
                                      lambda r: r["gold"] is not None and r["faithful"] is not None)
    s["compiled_but_unfaithful"] = rate(usable, lambda r: not r["faithful"])
    s["compiled_but_fail_gold"] = rate(usable, lambda r: not r["gold"])
    s["gold_but_fail_diamond"] = rate([r for r in usable if r["gold"] and r["diamond"] is not None],
                                      lambda r: not r["diamond"])
    d = list({(r["id"], r["statement"]): r for r in usable}.values())
    s["distinct"] = {
        "gradeable": len(d),
        "unfaithful": sum(not r["faithful"] for r in d),
        "gold_precision": rate([r for r in d if not r["gold"]], lambda r: not r["faithful"]),
        "gold_recall": rate([r for r in d if not r["faithful"]], lambda r: not r["gold"]),
        "unfaithful_given_diamond_fail": rate([r for r in d if r["gold"] and r["diamond"] is False],
                                              lambda r: not r["faithful"]),
        "unfaithful_given_diamond_pass": rate([r for r in d if r["gold"] and r["diamond"]],
                                              lambda r: not r["faithful"]),
        "gold_pass_diamond_skip": sum(bool(r["gold"]) and r["diamond"] is None for r in d),
    }
    by = defaultdict(list)
    for r in d:
        by[r["id"]].append(r)
    rng, ids = random.Random(0), sorted(by)
    gaps = [diamond_gap([r for i in rng.choices(ids, k=len(ids)) for r in by[i]]) for _ in range(5000)] if ids else []
    gaps = sorted(g for g in gaps if g is not None)
    gap = diamond_gap(d)
    s["distinct"]["diamond_gap"] = gap
    s["distinct"]["diamond_gap_ci95"] = [gaps[int(.025 * len(gaps))], gaps[int(.975 * len(gaps))]] if gaps else None
    return s


def bars(s):
    d = s["distinct"]
    ge = lambda x, y: x is not None and x >= y
    b = {"compiling_not_enough": ge(s["compiled_but_unfaithful"]["rate"], .05),
         "gold": ge(d["gold_precision"]["rate"], .9) and ge(d["gold_recall"]["rate"], .5),
         "diamond": ge(d["diamond_gap"], .2) and d["diamond_gap_ci95"][0] > 0}
    verdict = "INCONCLUSIVE" if d["unfaithful"] < 20 else "PASS" if all(b.values()) else "FAIL"
    return b | {"verdict": verdict}


if __name__ == "__main__":
    out = Path(sys.argv[1])
    samples = [json.loads(line) for f in sys.argv[2:] for line in open(f)]
    check = grade(("p00", REFS["p00"]["ref"]))
    if not (check["diamond"] and check["faithful"]):
        sys.exit(f"grader is broken, run `lake build`:\n{check['output']}")
    keys = sorted({(s["id"], s["statement"]) for s in samples}, key=str)
    with ThreadPoolExecutor(16) as ex:
        graded = dict(zip(keys, ex.map(grade, keys)))
    count = Counter((s["id"], s["statement"], s["model"]) for s in samples)
    with open(out / "graded.jsonl", "w") as f:
        for k in (k for k in keys if graded[k]["compiled"]):
            n = {m: c for (i, t, m), c in count.items() if (i, t) == k}
            f.write(json.dumps({x: v for x, v in graded[k].items() if x != "output"} | {"count": n}, ensure_ascii=False) + "\n")
    pooled = summarize(samples, graded)
    result = {"bars": bars(pooled), "pooled": pooled} | {
        m: summarize([s for s in samples if s["model"] == m], graded) for m in sorted({s["model"] for s in samples})}
    (out / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
