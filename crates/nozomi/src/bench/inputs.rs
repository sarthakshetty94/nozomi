//! Flagship benchmark metadata and deterministic fixed-seed input generators.
//!
//! Large inputs are generated on demand into `target/bench/inputs/` from fixed
//! seeds so nothing large is committed, and every rival reads the exact same file.
//! Only the four JSON files that everybody measures with are downloaded.

use std::fmt::Write as _;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The program that writes a DNA for its own race.
#[allow(dead_code)]
#[path = "../../../../benches/fasta.rs"]
mod fasta;

/// Bump when any input generator changes so cached files are rebuilt.
const INPUT_VERSION: &str = "flagship-v3";

#[derive(Clone, Copy)]
pub struct Flagship {
    pub name: &'static str,
    pub input_file: Option<&'static str>,
    /// What a reader has to know to judge the numbers.
    pub caveats: &'static str,
    /// The same about the libraries and tools, which aren't published.
    pub libraries: &'static str,
}

pub const FLAGSHIP: &[Flagship] = &[
    Flagship {
        name: "log_search",
        input_file: Some("log_search.log"),
        caveats: "All read the whole file, go through its lines, and print those with the text. All use one thread.",
        libraries: "`ripgrep` is a whole tool that can do much more.",
    },
    Flagship {
        name: "json_filter",
        input_file: Some("json_filter.ndjson"),
        caveats: "Go and Python come with JSON. Rust and C++ don't, so they aren't here. Go reads only the four fields that count. Nozomi and Python read all of them.",
        libraries: "`jq` is a whole tool with a language of its own. `serde_json` and `simdjson` read only the four fields that count.",
    },
    Flagship {
        name: "word_freq",
        input_file: Some("word_freq.txt"),
        caveats: "All read the file, make it lower case, count, and print the first 20. Words that are equally common are in the order of the alphabet. C++ only makes the letters from A to Z lower case, which is all that the file has.",
        libraries: "",
    },
    Flagship {
        name: "csv_stats",
        input_file: Some("csv_stats.csv"),
        caveats: "All read the same file, and add up whole cents for each region and category.",
        libraries: "",
    },
    Flagship {
        name: "binary_hash",
        input_file: Some("binary_hash.bin"),
        caveats: "Nozomi checks every sum for overflow. Rust, C++ and Go don't.",
        libraries: "",
    },
    Flagship {
        name: "table_totals",
        input_file: None,
        caveats: "All make the same table with a million orders, and go through it again for each question. Nozomi checks every sum and count for overflow. Rust, C++ and Go don't, and in Python whole numbers have no limit.",
        libraries: "",
    },
    Flagship {
        name: "http_echo",
        input_file: None,
        caveats: "The server and its clients are in one program, and understand only as much HTTP as this test needs. All have the same connections and requests. Nozomi and Go have light tasks on all processors. Rust and C++ come without them, so they have a thread for each connection. Such a thread waits for its own connection, while light tasks ask the system which of many has something new, and that takes more of the system's time. Python has tasks on one processor.",
        libraries: "`hyper` is a whole HTTP server.",
    },
    Flagship {
        name: "graph_arena",
        input_file: None,
        caveats: "All keep the 300,000 things in one list, and take the same walks. All but Python keep the names in one text.",
        libraries: "",
    },
    Flagship {
        name: "read_floats",
        input_file: Some("read_floats.txt"),
        caveats: "Half of the numbers are places on a map, such as `-122.4194155`, and half have all 17 digits. All keep every number, and then compute one number from all of their bits, so that a single wrong bit shows. C++ finds the end of a line while it reads the number, and the others look for it first. For Python, that check takes about as long as the reading.",
        libraries: "",
    },
    Flagship {
        name: "write_floats",
        input_file: None,
        caveats: "The same numbers as in `read_floats`. All make them first, and then write the shortest text that reads back the same. For Python, making them takes about a third of the time.",
        libraries: "",
    },
    Flagship {
        name: "fasta",
        input_file: None,
        caveats: "From the Benchmarks Game, with a smaller size. All work out one random number after the other, find its letter in a list, and write lines of 60 letters.",
        libraries: "",
    },
    Flagship {
        name: "k_nucleotide",
        input_file: Some("k_nucleotide.txt"),
        caveats: "From the Benchmarks Game, with a smaller input. All pack a part into one number, count with the map that their language comes with, and use one thread. Rust has a hash function of its own in the program, since the one it comes with takes about three times as long here. Nozomi's map also keeps the order of its keys, and every count is checked for overflow. Rust's does neither.",
        libraries: "",
    },
    Flagship {
        name: "mandelbrot",
        input_file: None,
        caveats: "From the Benchmarks Game, with a smaller picture. All use every processor. Nozomi, Rust, C++ and Go take eight points at once. Python takes one after the other, which is faster there, and has processes instead of threads, so its memory is that of the first one. Nozomi and Rust say where to multiply and add in one step, C++ and Go do that by themselves, and Python doesn't.",
        libraries: "",
    },
    Flagship {
        name: "reverse_complement",
        input_file: Some("reverse_complement.txt"),
        caveats: "From the Benchmarks Game, with a smaller input. All read the whole file, join the lines of a sequence, and write it backwards with other letters. All use one thread.",
        libraries: "",
    },
    Flagship {
        name: "spectral_norm",
        input_file: None,
        caveats: "From the Benchmarks Game, with a smaller size. All work out each cell of the matrix again when they need it, one after the other, and use one thread.",
        libraries: "",
    },
];

/// One program, `benches/json_files.nz`, reads and writes all of these.
struct JsonFile {
    name: &'static str,
    file: &'static str,
    /// How often, so that it takes long enough to measure.
    rounds: u32,
}

const JSON_PROGRAM: &str = "json_files";
const JSON_FILES: &[JsonFile] = &[
    JsonFile { name: "json_canada", file: "canada.json", rounds: 20 },
    JsonFile { name: "json_citm", file: "citm_catalog.json", rounds: 60 },
    JsonFile { name: "json_gsoc", file: "gsoc-2018.json", rounds: 60 },
    JsonFile { name: "json_twitter", file: "twitter.json", rounds: 200 },
];
/// Downloads them, and checks that they are the ones we know.
const JSON_SCRIPT: &str = "benches/inputs/json_files.py";

/// The file in `benches` that a benchmark runs, without its ending.
pub fn program(name: &str) -> &str {
    if JSON_FILES.iter().any(|f| f.name == name) {
        JSON_PROGRAM
    } else {
        name
    }
}

/// The benchmarks that run this program of `benches`.
pub fn benchmarks(program: String) -> Vec<String> {
    match program.as_str() {
        JSON_PROGRAM => JSON_FILES.iter().map(|f| f.name.to_string()).collect(),
        _ => vec![program],
    }
}

/// What the programs of a benchmark get.
#[derive(Default)]
pub struct Input {
    pub path: Option<PathBuf>,
    pub args: Vec<String>,
    /// How much of its file it reads in all, where the speed is known by its MB/s.
    pub bytes: Option<u64>,
}

impl Input {
    /// `folder` keeps the files for the next time.
    pub fn of(name: &str, folder: &Path) -> Result<Input, String> {
        let Some(json) = JSON_FILES.iter().find(|f| f.name == name) else {
            let path = ensure_input(name, folder)?;
            let args = path.iter().map(|p| p.to_string_lossy().into_owned()).collect();
            return Ok(Input { path, args, bytes: None });
        };
        super::run(Command::new("python3").arg(JSON_SCRIPT).arg(folder).arg(json.file))
            .map_err(|e| format!("cannot get `{}`:\n{e}", json.file))?;
        let path = folder.join(json.file);
        let size = std::fs::metadata(&path).map_err(|e| e.to_string())?.len();
        let args = vec![path.to_string_lossy().into_owned(), json.rounds.to_string()];
        Ok(Input { path: Some(path), args, bytes: Some(size * u64::from(json.rounds)) })
    }
}

pub fn find(name: &str) -> Option<&'static Flagship> {
    FLAGSHIP.iter().find(|f| f.name == name)
}

/// Ensures the deterministic input file for `name` exists in `dir`.
fn ensure_input(name: &str, dir: &Path) -> Result<Option<PathBuf>, String> {
    let Some(spec) = find(name) else { return Ok(None) };
    let Some(file_name) = spec.input_file else { return Ok(None) };
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let path = dir.join(file_name);
    let stamp = dir.join(format!("{file_name}.stamp"));

    if path.exists() && std::fs::read_to_string(&stamp).ok().as_deref() == Some(INPUT_VERSION) {
        return Ok(Some(path));
    }

    let tmp = dir.join(format!("{file_name}.tmp.{}", std::process::id()));
    let mut file = std::io::BufWriter::new(std::fs::File::create(&tmp).map_err(|e| e.to_string())?);

    match name {
        "log_search" => write_logs(&mut file).map_err(|e| e.to_string())?,
        "json_filter" => write_ndjson(&mut file).map_err(|e| e.to_string())?,
        "word_freq" => write_words(&mut file).map_err(|e| e.to_string())?,
        "csv_stats" => write_csv(&mut file).map_err(|e| e.to_string())?,
        "read_floats" => write_floats(&mut file).map_err(|e| e.to_string())?,
        "binary_hash" => write_binary(&mut file).map_err(|e| e.to_string())?,
        "k_nucleotide" => fasta::write(&mut file, 500_000).map_err(|e| e.to_string())?,
        "reverse_complement" => fasta::write(&mut file, 2_500_000).map_err(|e| e.to_string())?,
        _ => return Ok(None),
    }

    file.flush().map_err(|e| e.to_string())?;
    drop(file);
    std::fs::rename(&tmp, &path).map_err(|e| e.to_string())?;
    std::fs::write(&stamp, INPUT_VERSION).map_err(|e| e.to_string())?;
    Ok(Some(path))
}

pub struct Rng(pub u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }

    pub fn below(&mut self, bound: usize) -> usize {
        ((self.next() >> 16) as usize) % bound
    }
}

/// 300,000 structured server log lines (~25 MB); ~1,500 match `ERROR: upstream timeout`.
fn write_logs(out: &mut impl Write) -> std::io::Result<()> {
    let services = ["gateway", "payments", "auth", "search", "billing", "orders", "cache", "mailer"];
    let paths = ["/api/v1/orders", "/api/v1/items", "/api/v1/users", "/health", "/api/v1/checkout", "/api/v1/search"];
    let mut rng = Rng(12601);
    let mut buf = String::with_capacity(1 << 16);

    for i in 0..300_000u32 {
        let svc = services[rng.below(services.len())];
        let path = paths[rng.below(paths.len())];
        let ms = rng.below(450) + 1;
        let pick = rng.below(200);
        let sec = i % 60;
        let min = (i / 60) % 60;
        let hour = (i / 3600) % 24;

        if pick == 0 {
            let _ = writeln!(
                buf,
                "2026-12-26T{hour:02}:{min:02}:{sec:02}Z {svc} req={i} path={path} status=504 ms={ms} ERROR: upstream timeout"
            );
        } else if pick < 12 {
            let _ = writeln!(
                buf,
                "2026-12-26T{hour:02}:{min:02}:{sec:02}Z {svc} req={i} path={path} status=429 ms={ms} WARN: rate limit hit"
            );
        } else {
            let _ = writeln!(
                buf,
                "2026-12-26T{hour:02}:{min:02}:{sec:02}Z {svc} req={i} path={path} status=200 ms={ms} INFO: request served"
            );
        }

        if buf.len() >= 1 << 15 {
            out.write_all(buf.as_bytes())?;
            buf.clear();
        }
    }

    out.write_all(buf.as_bytes())
}

/// 50,000 NDJSON event records (~5 MB).
fn write_ndjson(out: &mut impl Write) -> std::io::Result<()> {
    let services = ["gateway", "payments", "auth", "search", "billing", "orders"];
    let regions = ["eu-west", "eu-central", "us-east", "us-west", "ap-east"];
    let levels = ["info", "info", "info", "warn", "error"];
    let mut rng = Rng(12602);
    let mut buf = String::with_capacity(1 << 16);

    for i in 0..50_000u32 {
        let svc = services[rng.below(services.len())];
        let region = regions[rng.below(regions.len())];
        let level = levels[rng.below(levels.len())];
        let latency = rng.below(600) + 5;
        let ok = level != "error";
        let retries = rng.below(4);
        let _ = writeln!(
            buf,
            "{{\"id\":{i},\"service\":\"{svc}\",\"region\":\"{region}\",\"level\":\"{level}\",\"latency_ms\":{latency},\"retries\":{retries},\"ok\":{ok}}}"
        );

        if buf.len() >= 1 << 15 {
            out.write_all(buf.as_bytes())?;
            buf.clear();
        }
    }

    out.write_all(buf.as_bytes())
}

/// 1,500,000 words (~10 MB) with a Zipf-like distribution and mixed case.
fn write_words(out: &mut impl Write) -> std::io::Result<()> {
    let letters = b"etaoinshrdlucmfwypvbgkjqxz";
    let mut rng = Rng(12603);
    let mut vocab = Vec::with_capacity(20_000);

    for _ in 0..20_000 {
        let len = 3 + rng.below(7);
        let mut word = String::with_capacity(len);

        for _ in 0..len {
            word.push(letters[rng.below(12)] as char);
        }

        vocab.push(word);
    }

    let mut buf = String::with_capacity(1 << 16);

    for i in 0..1_500_000usize {
        let u = ((rng.next() >> 11) as f64) / ((1u64 << 53) as f64);
        let index = ((vocab.len() as f64) * u * u * u * u) as usize;
        let word = &vocab[index.min(vocab.len() - 1)];

        if i % 7 == 0 {
            let mut chars = word.chars();

            if let Some(first) = chars.next() {
                buf.push(first.to_ascii_uppercase());
                buf.push_str(chars.as_str());
            }
        } else {
            buf.push_str(word);
        }

        buf.push(if i % 12 == 11 { '\n' } else { ' ' });

        if buf.len() >= 1 << 15 {
            out.write_all(buf.as_bytes())?;
            buf.clear();
        }
    }

    out.write_all(buf.as_bytes())
}

/// 250,000 CSV order rows (~12 MB) with exact integer quantities and prices.
fn write_csv(out: &mut impl Write) -> std::io::Result<()> {
    let regions = ["eu-west", "eu-central", "us-east", "us-west", "ap-south"];
    let categories = ["books", "electronics", "clothing", "home", "sports", "tools"];
    let discounts = [0u32, 250, 500, 1000, 1500, 2000];
    let mut rng = Rng(12604);
    let mut buf = String::with_capacity(1 << 16);
    buf.push_str("timestamp,region,category,units,price_cents,discount_bps\n");

    for i in 0..250_000u64 {
        let ts = 1_700_000_000 + i * 3;
        let region = regions[rng.below(regions.len())];
        let category = categories[rng.below(categories.len())];
        let units = 1 + rng.below(25);
        let price_cents = 199 + rng.below(45_000);
        let discount_bps = discounts[rng.below(discounts.len())];
        let _ = writeln!(buf, "{ts},{region},{category},{units},{price_cents},{discount_bps}");

        if buf.len() >= 1 << 15 {
            out.write_all(buf.as_bytes())?;
            buf.clear();
        }
    }

    out.write_all(buf.as_bytes())
}

/// The million numbers of `write_floats.nz`, one on each line (~16 MB): places on a map,
/// then numbers with all 17 digits.
fn write_floats(out: &mut impl Write) -> std::io::Result<()> {
    let half = 500_000;
    let mut rng = Rng(157);

    for i in 0..half * 2 {
        let random = rng.next();
        let sign = if i % 2 == 0 { "-" } else { "" };

        if i < half {
            let number = 10_000_001 + (random >> 20) % 1_790_000_000;
            writeln!(out, "{sign}{}.{:07}", number / 10_000_000, number % 10_000_000)?;
        } else {
            let number = (35_184_372_088_833 + (random >> 11) % 8_972_000_000_000_000) as f64 / 35_184_372_088_832.0;
            let before = if number < 10.0 {
                1
            } else if number < 100.0 {
                2
            } else {
                3
            };
            writeln!(out, "{sign}{number:.*}", 17 - before)?;
        }
    }

    Ok(())
}

/// 16 MB deterministic binary payload mixing repeated runs, patterned records,
/// and pseudo-random bytes for checksum + compression benchmarking.
fn write_binary(out: &mut impl Write) -> std::io::Result<()> {
    let total = 16 * 1024 * 1024;
    let mut rng = Rng(12605);
    let mut buf = Vec::with_capacity(1 << 16);
    let mut written = 0usize;

    while written < total {
        let kind = rng.below(5);
        let remaining = total - written;

        match kind {
            0 | 1 => {
                // Repeated byte run (RLE-friendly).
                let byte = (rng.next() >> 24) as u8;
                let len = (4 + rng.below(48)).min(remaining);
                buf.resize(buf.len() + len, byte);
                written += len;
            }
            2 => {
                // Short patterned record (periodic bytes).
                let base = (rng.next() >> 16) as u8;
                let len = (16 + rng.below(64)).min(remaining);

                for k in 0..len {
                    buf.push(base.wrapping_add((k & 7) as u8));
                }

                written += len;
            }
            _ => {
                // Pseudo-random literal bytes.
                let len = (8 + rng.below(40)).min(remaining);

                for _ in 0..len {
                    buf.push((rng.next() >> 32) as u8);
                }

                written += len;
            }
        }

        if buf.len() >= 1 << 15 {
            out.write_all(&buf)?;
            buf.clear();
        }
    }

    out.write_all(&buf)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bench::sha256::sha256;

    #[test]
    fn generators_are_deterministic() {
        let mut a = Vec::new();
        let mut b = Vec::new();
        write_ndjson(&mut a).unwrap();
        write_ndjson(&mut b).unwrap();
        assert_eq!(sha256(&a), sha256(&b));
        assert!(a.len() > 500_000);
    }

    /// It isn't run here: a test downloads nothing.
    #[test]
    fn the_script_knows_every_json_file() {
        let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/../../");
        let script = std::fs::read_to_string(Path::new(folder).join(JSON_SCRIPT)).unwrap();
        assert!(JSON_FILES.iter().all(|f| script.contains(&format!("\"{}\": \"", f.file))));
        assert_eq!(benchmarks(JSON_PROGRAM.into()).len(), JSON_FILES.len());
        assert!(benchmarks(JSON_PROGRAM.into()).iter().all(|name| program(name) == JSON_PROGRAM));
        assert_eq!((benchmarks("json".into()), program("json")), (vec!["json".to_string()], "json"));
    }
}
