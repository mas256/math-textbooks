//! Recurrence problems made on the spot.
//!
//! The id is family-variant-number, with the codes of recurrence/ids.json. The
//! numbers up to 999 are the problems of the web site's bank; from 1000 on, the
//! number is the seed from which the engine draws the coefficients, so an id
//! gives the same problem on every computer with the same version of the engine.
use rand::{seq::SliceRandom, Rng};
use recurrence_lab::{
    bank::page_record,
    finite_check::{exact_checks, CHECKED_TERMS},
    generator,
    selection::{self, SelectionRecord, VariantDescriptor},
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    sync::OnceLock,
};

const NUMBERS: std::ops::RangeInclusive<u64> = 1000..=999_999;

struct Kind {
    code: String,
    variant: VariantDescriptor,
}

fn kinds() -> &'static [Kind] {
    static CELL: OnceLock<Vec<Kind>> = OnceLock::new();
    CELL.get_or_init(|| {
        let ids: Value = serde_json::from_str(include_str!("../../recurrence/ids.json")).expect("ids.json");
        selection::catalog()
            .into_iter()
            .filter_map(|variant| Some(Kind { code: ids["variants"][&variant.id]["code"].as_str()?.into(), variant }))
            .collect()
    })
}

/// The problem of a kind with this number, as the page shows it.
fn problem(kind: &Kind, number: u64) -> Result<Value, String> {
    let v = &kind.variant;
    // The engine takes the variant used least so far: count each of the others once.
    let others: Vec<_> = kinds()
        .iter()
        .map(|k| &k.variant)
        .filter(|o| o.family == v.family && o.level == v.level && o.id != v.id)
        .map(|o| SelectionRecord { id: String::new(), family: o.family.clone(), variant: o.id.clone() })
        .collect();
    let problem = selection::generate(v.level, Some(&v.family), number, &others, &[], "standard", 24)?;
    if problem.variant.as_ref().map(|found| &found.id) != Some(&v.id) {
        return Err("この番号の問題はありません。".into());
    }
    let mut record = page_record(&problem, &exact_checks(&problem)?)?;
    record["id"] = format!("{}-{number}", kind.code).into();
    Ok(record)
}

fn find(id: &str) -> Result<Value, String> {
    let none = || "この番号の問題はありません。".to_string();
    let (code, number) = id.rsplit_once('-').ok_or_else(none)?;
    // One way to write each number: no sign, no leading zero.
    let number = number.parse().ok().filter(|n: &u64| n.to_string() == number && NUMBERS.contains(n)).ok_or_else(none)?;
    problem(kinds().iter().find(|k| k.code == code).ok_or_else(none)?, number)
}

/// Prefer the patterns, and then the variants, given least so far.
fn generate(level: u8, family: Option<&str>, history: &[Value]) -> Result<Value, String> {
    let text = |h: &Value, key: &str| h[key].as_str().unwrap_or("").to_string();
    let (mut patterns, mut variants) = (HashMap::new(), HashMap::new());
    let by_id: HashMap<_, _> = kinds().iter().map(|k| (k.variant.id.as_str(), k)).collect();
    for id in history.iter().map(|h| text(h, "variant")) {
        if let Some(k) = by_id.get(id.as_str()).filter(|k| k.variant.level == level) {
            *patterns.entry(k.variant.pattern.as_str()).or_insert(0) += 1;
            *variants.entry(k.variant.id.as_str()).or_insert(0) += 1;
        }
    }
    let seen: HashSet<_> = history.iter().map(|h| text(h, "hash")).collect();
    let mut rng = rand::thread_rng();
    let mut candidates: Vec<_> = kinds()
        .iter()
        .filter(|k| k.variant.level == level && family.is_none_or(|f| f == k.variant.family))
        .collect();
    candidates.shuffle(&mut rng);
    let used = |map: &HashMap<&str, i32>, key: &str| map.get(key).copied().unwrap_or(0);
    candidates.sort_by_key(|k| (used(&patterns, &k.variant.pattern), used(&variants, &k.variant.id)));
    let mut repeat = None;
    for kind in candidates {
        // A kind with few problems may have none left that is new.
        for _ in 0..30 {
            match problem(kind, rng.gen_range(NUMBERS)) {
                Ok(p) if seen.contains(p["problem_hash"].as_str().unwrap_or("")) => repeat = repeat.or(Some(p)),
                Ok(p) => return Ok(p),
                Err(_) => {}
            }
        }
    }
    repeat.ok_or_else(|| "この組合せの問題を作れませんでした。".into())
}

fn catalog() -> Value {
    let mut count: BTreeMap<&str, BTreeMap<u8, usize>> = BTreeMap::new();
    for k in kinds() {
        *count.entry(&k.variant.family).or_default().entry(k.variant.level).or_default() += 1;
    }
    let families: Vec<_> = generator::family_catalog()
        .into_iter()
        .filter_map(|f| Some(json!({"id": f.id, "label": f.label, "variants": count.get(f.id.as_str())?})))
        .collect();
    json!({"families": families, "checked_terms": CHECKED_TERMS})
}

pub fn call(body: &[u8]) -> Result<Value, String> {
    let request: Value = serde_json::from_slice(body).map_err(|e| e.to_string())?;
    match request["op"].as_str() {
        Some("catalog") => Ok(catalog()),
        Some("find") => find(request["id"].as_str().unwrap_or("")),
        Some("generate") => {
            let level = request["level"].as_u64().filter(|l| (1..=5).contains(l)).ok_or("難易度は1から5です。")?;
            generate(level as u8, request["family"].as_str(), request["history"].as_array().map_or(&[], |h| h))
        }
        _ => Err("未知の操作です。".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_kind_has_a_code_and_gives_the_same_problem_for_its_number() {
        assert_eq!(kinds().len(), selection::catalog().len(), "run recurrence/scripts/ids.py --variants");
        for kind in kinds() {
            for number in [1000, 4821, 999_999] {
                let p = problem(kind, number).unwrap_or_else(|e| panic!("{} {number}: {e}", kind.variant.id));
                assert_eq!(p["variant"]["id"], kind.variant.id);
                assert_eq!(p["level"], kind.variant.level);
                assert_eq!(p["finite_check"]["checked_terms"], CHECKED_TERMS);
                assert_eq!(find(p["id"].as_str().unwrap()).unwrap(), p);
            }
        }
        let code = &kinds()[0].code;
        for id in ["", "x", "99-99-1000", &format!("{code}-999"), &format!("{code}-01000"), &format!("{code}-+1000")] {
            assert!(find(id).is_err(), "{id}");
        }
    }

    #[test]
    fn problems_do_not_repeat_and_every_kind_comes_up() {
        for level in 1..=5u8 {
            let kinds: HashSet<_> = kinds().iter().filter(|k| k.variant.level == level).map(|k| k.variant.id.clone()).collect();
            let (mut history, mut hashes, mut came) = (vec![], HashSet::new(), HashSet::new());
            for _ in 0..150 {
                let p = generate(level, None, &history).unwrap();
                assert_eq!(p["level"], level);
                assert!(hashes.insert(p["problem_hash"].to_string()), "repeat at level {level}");
                came.insert(p["variant"]["id"].as_str().unwrap().to_string());
                history.push(json!({"hash": p["problem_hash"], "variant": p["variant"]["id"]}));
            }
            assert_eq!(came, kinds, "level {level}");
        }
        // one problem only: it has to repeat
        let p = generate(1, Some("cases_reset"), &[]).unwrap();
        assert_eq!(p["family"], "cases_reset");
        assert!(generate(5, Some("cases_reset"), &[]).is_err());
    }
}
