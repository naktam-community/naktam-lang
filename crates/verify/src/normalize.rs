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
