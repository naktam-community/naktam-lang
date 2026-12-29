//! Execution of replayed recursor layouts. Ordinary constructors use the
//! field schedule below; compact literals have stack-safe implementations.
use super::*;

impl<'p> Machine<'p> {
    pub(super) fn eliminate(
        &mut self,
        rec: &Recursor,
        handlers: &[Value<'p>],
        value: Value<'p>,
    ) -> Result<Value<'p>> {
        // Bootstrap checks the literal constructor telescopes. Require their
        // identities here, not just a two-branch handler and a compact value.
        match (value, handlers, rec.branches.as_slice()) {
            (Nat(n), [base, step], [(zero, _), (succ, _)])
                if zero == compact::ZERO && succ == compact::SUCC =>
            {
                self.eliminate_nat(rec.kind, base, step, n)
            }
            (Seq(xs), [base, step], [(nil, _), (cons, _)])
                if nil == compact::NIL && cons == compact::CONS =>
            {
                self.eliminate_list(rec.kind, base, step, &xs)
            }
            (v, _, _) => self.eliminate_tree(rec, handlers, v),
        }
    }

    // A direct child belongs to the same family. Folds replace each child
    // in place; recursors append hypotheses after all the original fields.
    fn eliminate_tree(
        &mut self,
        rec: &Recursor,
        handlers: &[Value<'p>],
        value: Value<'p>,
    ) -> Result<Value<'p>> {
        let Ctor(k, 0, fields) = value else {
            bail!("recursor expects a constructor")
        };
        let Some((index, (_, recursive))) = rec.branches.iter().enumerate().find(|(_, b)| b.0 == k)
        else {
            bail!("invalid recursor branch")
        };
        let mut handler = self.force(&handlers[index])?;
        let mut hypotheses = vec![];
        let mut j = 0;
        for field in Arc::unwrap_or_clone(fields)
            .into_iter()
            .skip(rec.implicit - 1)
        {
            if let Implicit(hidden) = field {
                handler = self.apply(handler, *hidden)?;
                continue;
            }
            if recursive.contains(&j) {
                if rec.kind == Elimination::Rec {
                    handler = self.apply(handler, field.clone())?;
                    hypotheses.push(field)
                } else {
                    let child = self.eliminate_tree(rec, handlers, field)?;
                    handler = self.apply(handler, child)?
                }
            } else {
                handler = self.apply(handler, field)?
            }
            j += 1;
        }
        for field in hypotheses {
            let ih = if handler.discards_hypothesis(0) {
                Erased
            } else {
                self.eliminate_tree(rec, handlers, field)?
            };
            handler = self.apply(handler, ih)?
        }
        Ok(match handler {
            Closure(env, binder, body) if binder.discards(0) => Discard(env, binder, body),
            other => other,
        })
    }

    fn eliminate_nat(
        &mut self,
        kind: Elimination,
        base: &Value<'p>,
        step: &Value<'p>,
        k: BigUint,
    ) -> Result<Value<'p>> {
        if k == BigUint::default() {
            return self.force(base);
        }
        let step = self.force(step)?;
        if kind == Elimination::Rec && step.discards_hypothesis(1) {
            let f = self.apply(step, Nat(k - 1u8))?;
            return self.apply(f, Erased);
        }
        let mut acc = self.force(base)?;
        let mut i = BigUint::default();
        while i < k {
            let mut f = step.clone();
            if kind == Elimination::Rec {
                f = self.apply(f, Nat(i.clone()))?;
            }
            acc = self.apply(f, acc)?;
            i += 1u8;
        }
        Ok(acc)
    }

    fn eliminate_list(
        &mut self,
        kind: Elimination,
        base: &Value<'p>,
        step: &Value<'p>,
        xs: &VecDeque<Value<'p>>,
    ) -> Result<Value<'p>> {
        let Some(head) = xs.front() else {
            return self.force(base);
        };
        let step = self.force(step)?;
        if kind == Elimination::Rec && step.discards_hypothesis(2) {
            let f = self.apply(step, head.clone())?;
            let tail = Seq(Arc::new(xs.iter().skip(1).cloned().collect()));
            let f = self.apply(f, tail)?;
            return self.apply(f, Erased);
        }
        let mut acc = self.force(base)?;
        let mut tail = Arc::new(VecDeque::new());
        for x in xs.iter().rev() {
            let mut f = self.apply(step.clone(), x.clone())?;
            if kind == Elimination::Rec {
                f = self.apply(f, Seq(tail.clone()))?;
            }
            acc = self.apply(f, acc)?;
            if kind == Elimination::Rec {
                Arc::make_mut(&mut tail).push_front(x.clone());
            }
        }
        Ok(acc)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_branches_alone_do_not_authorize_a_literal_loop() {
        let mut machine = Machine::default();
        let other = Recursor {
            branches: vec![("End".into(), vec![]), ("Next".into(), vec![0])],
            implicit: 1,
            indices: 0,
            kind: Elimination::Rec,
        };
        for input in [Nat(0u8.into()), Seq(Arc::default())] {
            assert!(machine.eliminate(&other, &[Erased, Erased], input).is_err());
        }
    }
}
