"""Validate paired Lean exports before they enter the browser, figures and paper."""

from __future__ import annotations


def comparisons(domain: dict) -> list[dict]:
    """Pair by shared labels, goal and inputs. Verify both separator lists against full trials."""
    rows = {r["id"]: r for r in domain["readings"]}
    if len(rows) != len(domain["readings"]):
        raise ValueError("duplicate reading ID")
    result = []
    used = set()
    for item in domain["comparisons"]:
        a, b = item["left"], item["right"]
        if a == b or {a, b} & used or not {a, b} <= rows.keys():
            raise ValueError("unknown or repeated comparison")
        used.update((a, b))
        l, r = rows[a], rows[b]
        if any(l[k] != r[k] for k in ("labels", "seeds", "goal")):
            raise ValueError("unaligned comparison")
        seeds = set(l["seeds"])
        if len(seeds) != len(l["seeds"]):
            raise ValueError("duplicate comparison input")
        profile = []
        for row in (l, r):
            table = {}
            for p in row["profiles"]:
                key = frozenset(p["facts"])
                model = p["model"]
                if (len(key) != len(p["facts"]) or not key <= seeds or key in table
                        or len(model) != len(l["labels"]) or any(type(x) is not bool for x in model)):
                    raise ValueError("invalid comparison profile")
                table[key] = model[row["goal"]]
            if len(table) != 2 ** len(seeds):
                raise ValueError("incomplete comparison")
            profile.append(table)
        left, right = profile
        counts = {"neither": 0, "leftOnly": 0, "rightOnly": 0, "both": 0}
        for xs, yes in left.items():
            other = right[xs]
            counts[("neither", "leftOnly", "rightOnly", "both")[int(yes) + 2 * int(other)]] += 1
        for src, dst, direction in ((left, right, "forward"), (right, left, "backward")):
            side = item[direction]
            diff = {xs for xs, yes in src.items() if yes and not dst[xs]}
            minimal = {xs for xs in diff if not any(t < xs for t in diff)}
            observed = [frozenset(s) for s in side["only"]]
            if (minimal != set(observed) or len(observed) != len(minimal)
                    or any(len(set(s)) != len(s) for s in side["only"])
                    or type(side["all"]) is not bool or (diff and side["all"])):
                raise ValueError("inconsistent separation certificate")
        result.append({**item, "counts": counts})
    return result
