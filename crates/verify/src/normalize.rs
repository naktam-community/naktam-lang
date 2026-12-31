use super::*;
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
    fn zonking_a_block_resolves_both_sides_without_reducing_the_application() {
        let mut env = Checker::default();
        env.solutions.insert(1, c("f").app(c("a")));
        env.solutions.insert(2, c("b"));
        let block = |f: Term, x| {
            let body = f.app(Local(3, "x".into()));
            Lam(3, "x".into(), Box::new(body)).app(x)
        };
        let expected = block(c("f").app(c("a")), c("b"));
        assert_eq!(env.zonk(&block(Meta(1), Meta(2))), expected);
        assert_eq!(env.zonk(&expected), expected);
        // A meta-free malformed application must not be repaired by zonk.
        let malformed = App(
            Box::new(Lam(3, "x".into(), Box::new(c("b")))),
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
