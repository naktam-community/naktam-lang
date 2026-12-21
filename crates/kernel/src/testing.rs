//! Test-only observations for forged submissions and reference comparisons.
//! Not linked by the normal verification or execution dependency.
use super::*;

pub fn highest(t: &Term) -> Id {
    super::highest(t)
}

pub trait Probe {
    fn environment(&mut self) -> &mut Environment;
    fn into_environment(self) -> Environment;
    fn locals_empty(&self) -> bool;
    fn bind(&mut self, name: &str, domain: &Term) -> (Id, Term);
    fn classifier(&mut self, ty: &Term) -> Checked<()>;
    fn check(&mut self, term: &Term, ty: &Term) -> Checked<()>;
    fn infer(&mut self, term: &Term) -> Checked<Term>;
    fn reserve(&self, largest: Id) -> Checked<()>;
}

impl Probe for Kernel {
    fn environment(&mut self) -> &mut Environment {
        &mut self.env
    }
    fn into_environment(self) -> Environment {
        self.env
    }
    fn locals_empty(&self) -> bool {
        self.locals.is_empty()
    }
    fn bind(&mut self, name: &str, domain: &Term) -> (Id, Term) {
        self.bind(name, domain)
    }
    fn classifier(&mut self, ty: &Term) -> Checked<()> {
        self.classifier(ty)
    }
    fn check(&mut self, term: &Term, ty: &Term) -> Checked<()> {
        self.check(term, ty)
    }
    fn infer(&mut self, term: &Term) -> Checked<Term> {
        self.infer(term)
    }
    fn reserve(&self, largest: Id) -> Checked<()> {
        self.reserve(largest)
    }
}
