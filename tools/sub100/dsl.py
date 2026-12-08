"""Tiny DSL + simulator for 2-symbol TMs (sub100). Design by Claude under Alon Yuval's direction."""
R, L = 1, -1


class TM:
    def __init__(self):
        self.M = {}

    def st(self, name, on0, on1):
        assert name not in self.M, name
        self.M[name] = {0: on0, 1: on1}

    def check(self, start):
        bad = []
        for q, tr in self.M.items():
            for s, t in tr.items():
                if t is None:
                    continue
                if t[2] not in self.M and t[2] not in ('HALT',):
                    bad.append((q, s, t[2]))
        reach = {start}; todo = [start]
        while todo:
            q = todo.pop()
            for t in self.M[q].values():
                if t and t[2] in self.M and t[2] not in reach:
                    reach.add(t[2]); todo.append(t[2])
        return bad, set(self.M) - reach

    def run(self, start, steps, tape=None, head=0, hook=None):
        tape = {} if tape is None else tape
        q = start
        for i in range(steps):
            s = tape.get(head, 0)
            t = self.M[q][s]
            if t is None:
                return q, head, tape, i, 'undef'
            w, m, nq = t
            tape[head] = w; head += m
            if hook:
                hook(i, nq, head, tape)
            q = nq
            if q == 'HALT':
                return q, head, tape, i, 'halt'
        return q, head, tape, steps, 'limit'
