"""Sample formalizations with vLLM: generate.py MODEL OUT.jsonl"""
import json
import re
import sys

from problems import load
from vllm import LLM, SamplingParams

PROMPT = """Translate this statement into a Lean 4 proposition.

{informal}

Use core Lean 4 only, no Mathlib. Name the variables exactly: {names}. Declare each variable as `Nat` or `Int`. Write one closed proposition starting with `∀`, with no `theorem` keyword, no proof and no `∃`. Put it in a ```lean code block."""


def extract(text):
    if "<|channel|>" in text:
        text = text.split("<|channel|>final<|message|>", 1)[1] if "<|channel|>final<|message|>" in text else ""
    blocks = re.findall(r"```(?:lean4?)?\s*\n(.*?)```", text, re.S)
    return " ".join(blocks[-1].split()) if blocks else None


if __name__ == "__main__":
    model, out = sys.argv[1:]
    problems = load()
    llm = LLM(model, max_model_len=8192, gpu_memory_utilization=0.9, seed=0)
    chats = [[{"role": "user", "content": PROMPT.format(informal=p["informal"], names=", ".join(p["names"]))}]
             for p in problems]
    params = SamplingParams(n=8, temperature=1.0, max_tokens=6000, seed=0, skip_special_tokens=False)
    with open(out, "w") as f:
        for p, r in zip(problems, llm.chat(chats, params)):
            for i, o in enumerate(r.outputs):
                f.write(json.dumps({"model": model, "id": p["id"], "sample": i, "statement": extract(o.text),
                                    "finish": o.finish_reason, "raw": o.text}, ensure_ascii=False) + "\n")
