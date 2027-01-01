use super::*;
// Expose reads, but require every assignment (even a replacement) to
// invalidate both reduction modes before it changes a solution.
#[derive(Default)]
pub(super) struct Solutions(BTreeMap<Id, Term>);
impl std::ops::Deref for Solutions {
    type Target = BTreeMap<Id, Term>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl Checker {
    pub(super) fn assign(&mut self, id: Id, value: Term) {
        self.invalidate_reductions();
        self.solutions.0.insert(id, value);
    }

    // Called after installing a signed name, before lowering or publishing
    // the body. Data declarations mutate the global context and stay out.
    pub(super) fn in_declaration(
        &mut self,
        check: impl FnOnce(&mut Self) -> Result<Judgment>,
    ) -> Result<Judgment> {
        self.state.header_reductions = Some(Default::default());
        let result = check(self).and_then(|judgment| {
            self.finish_dictionaries()?;
            Ok(judgment)
        });
        self.state.header_reductions = None;
        result
    }
}

impl Normalize for Checker {
    fn global_type(&self, name: &str) -> Option<&Term> {
        self.globals.get(name).map(|b| &b.ty)
    }
    fn solution(&self, id: &Id) -> Option<&Term> {
        self.solutions.get(id)
    }
    fn match_pattern(&self, arms: &[(Pattern, Term)], x: &Term) -> Option<Term> {
        self.select(arms, x)
    }
    fn equation(&self, name: &str, args: &[Term]) -> Option<Term> {
        self.rewrite(name, args)
    }
    fn law_cache(&self) -> &RefCell<BTreeMap<String, Term>> {
        &self.simplified_text_lists
    }
    fn has_rewrites(&self) -> bool {
        !self.arithmetic_laws.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn header_reuse_invalidates_missing_and_replaced_solutions_in_both_modes() {
        let mut s = Checker::default();
        s.prelude();
        assert!(s.has_rewrites());
        s.define("Alias".into(), c("head"));
        let term = c("Alias").app(Meta(17));
        let result = s.in_declaration(|s| {
            for v in [Meta(17), c("first"), c("second")] {
                if !matches!(v, Meta(_)) {
                    s.assign(17, v.clone());
                }
                let expected = c("head").app(v);
                assert_eq!(s.nf(&term), expected);
                assert_eq!(s.simplify(&term), expected);
            }
            Err(Diagnostic::new(None, "interrupted"))
        });
        assert!(result.is_err());
        assert!(s.header_reductions.is_none());
        s.define("Alias".into(), c("changed"));
        assert_eq!(s.nf(&term), c("changed").app(c("second")));
    }

    #[test]
    fn header_results_with_laws_never_supply_computation_or_the_reverse() {
        let mut s = Checker::default();
        s.prelude();
        s.define("Alias".into(), c("head"));
        let x = Local(s.id(), "x".into());
        let diff = call("-", [x.clone(), x]);
        let term = c("Alias").app(diff.clone());
        let compute = c("head").app(diff);
        let laws = c("head").app(Nat(0u8.into()));
        for laws_first in [false, true] {
            s.in_declaration(|s| {
                if laws_first {
                    assert_eq!(s.simplify(&term), laws);
                }
                assert_eq!(s.nf(&term), compute);
                assert_eq!(s.simplify(&term), laws);
                assert_eq!(s.nf(&term), compute);
                Ok((c("x"), c("Nat")))
            })
            .unwrap();
            assert!(s.header_reductions.is_none());
        }
    }

    #[test]
    fn zonking_a_block_resolves_both_sides_without_reducing_the_application() {
        let mut env = Checker::default();
        env.assign(1, c("f").app(c("a")));
        env.assign(2, c("b"));
        let block = |f: Term, x| {
            let body = f.app(Local(3, "x".into()));
            Lam(3, "x".into(), Box::new(body)).app(x)
        };
        let expected = block(c("f").app(c("a")), c("b"));
        assert_eq!(env.zonk(&block(Meta(1), Meta(2))), expected);
        assert_eq!(env.zonk(&expected), expected);
        // A meta-free malformed application must not be repaired by zonk.
        let malformed = App(
            std::sync::Arc::new(Lam(3, "x".into(), Box::new(c("b")))),
            vec![].into(),
        );
        assert_eq!(env.zonk(&malformed), malformed);
    }

    #[test]
    fn comparison_callbacks_and_manifest_caches_keep_the_callers_mode() {
        let mut base = Checker::default();
        base.prelude();
        let program = bundled(r#"tools = listCons "cc" ["ld"]"#).unwrap();
        let env = base.checked_library(&program).unwrap();
        let tools = c("tools");
        assert!(matches!(env.simplify(&tools), List(_)));
        assert!(env.simplified_text_lists.borrow().contains_key("tools"));
        assert!(!env.text_lists.borrow().contains_key("tools"));
        assert_eq!(env.nf(&tools), env.simplify(&tools));
        assert!(env.text_lists.borrow().contains_key("tools"));

        let x = Local(env.id(), "x".into());
        let test = call(
            naktam_core::compact::LIST_COMPARE,
            [
                c("Nat"),
                env.nf(&c("#cmp.nat")),
                List(vec![x.clone()]),
                List(vec![x]),
            ],
        );
        assert_eq!(env.simplify(&test), c("True"));
        assert_eq!(env.nf(&test), test);
        let empty = bundled("").unwrap();
        let replay = env
            .kernel()
            .recheck_library(&env.submission(&empty))
            .unwrap();
        assert_eq!(replay.nf(&test), test);
    }
}
