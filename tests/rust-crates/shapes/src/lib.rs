//! A crate with every kind of signature `use Rust.…` should understand. The
//! tests use it, because crates from crates.io would need the network.

use std::borrow::Cow;
use std::collections::HashMap;
use std::fmt;
use std::path::{Path, PathBuf};
use std::str::FromStr;

pub use shapes_base::*;

pub mod grids;
pub mod lent;
mod hidden;
pub use hidden::{Hidden, twice as double};

pub mod text {
    pub fn shout(text: &str) -> String {
        text.to_uppercase()
    }
    pub fn first_word(text: &str) -> &str {
        text.split(' ').next().unwrap_or("")
    }
    pub fn own(text: String) -> usize {
        text.capacity().min(text.len())
    }
    pub fn any(text: impl Into<String>, more: impl AsRef<str>) -> String {
        text.into() + more.as_ref()
    }
    pub fn add(text: &mut String, more: Option<&str>) {
        text.push_str(more.unwrap_or("?"));
    }
}

pub fn tidy(text: &str) -> Cow<'_, str> {
    if text.contains(' ') { Cow::Owned(text.replace(' ', "_")) } else { Cow::Borrowed(text) }
}
pub fn name_of(path: &Path) -> Option<PathBuf> {
    path.file_name().map(PathBuf::from)
}

pub fn sum(items: &[u32]) -> u32 {
    items.iter().sum()
}
pub fn join(items: &[&str], with: char) -> String {
    items.join(&with.to_string())
}
pub fn split(text: &str) -> Vec<&str> {
    text.split(',').collect()
}
pub fn doubled(items: Vec<i64>) -> Vec<i64> {
    items.into_iter().map(|x| x * 2).collect()
}
pub fn grow(items: &mut Vec<u8>, count: usize) {
    items.resize(count, 7);
}
pub fn sort(items: &mut [i32]) {
    items.sort();
}
pub fn lengths(items: impl IntoIterator<Item = String>) -> impl Iterator<Item = usize> {
    items.into_iter().map(|s| s.len())
}
pub fn corners(size: [f64; 2]) -> [(f64, f64); 2] {
    [(0.0, 0.0), (size[0], size[1])]
}
pub fn apply<T, U>(items: &[T], f: impl Fn(&T) -> U) -> Vec<U> {
    items.iter().map(f).collect()
}
pub fn rename(names: Vec<String>, f: impl Fn(&str, usize) -> String) -> Vec<String> {
    names.iter().enumerate().map(|(i, n)| f(n, i)).collect()
}
pub fn largest<T: PartialOrd + Copy>(items: &[T]) -> Option<T> {
    items.iter().copied().reduce(|a, b| if a > b { a } else { b })
}
/// # Safety
/// `i` is less than the number of items.
pub unsafe fn unchecked(items: &[u32], i: usize) -> u32 {
    unsafe { *items.get_unchecked(i) }
}
pub fn whole(text: &str) -> std::result::Result<i32, std::num::ParseIntError> {
    text.parse()
}
pub fn dynamic(ok: bool) -> std::result::Result<(), Box<dyn std::error::Error>> {
    if ok { Ok(()) } else { Err("it isn't ok".into()) }
}

pub fn counts(text: &str) -> HashMap<char, usize> {
    let mut counts = HashMap::new();
    text.chars().for_each(|c| *counts.entry(c).or_default() += 1);
    counts
}
pub fn invert(ids: HashMap<String, u32>) -> HashMap<u32, Vec<String>> {
    let mut names: HashMap<u32, Vec<String>> = HashMap::new();
    ids.into_iter().for_each(|(name, id)| names.entry(id).or_default().push(name));
    names
}
pub fn total(ids: &HashMap<String, u32>, extra: Option<HashMap<String, u32>>) -> u32 {
    ids.values().chain(extra.iter().flat_map(|e| e.values())).sum()
}
pub struct Settings {
    pub values: HashMap<String, f64>,
}
impl Settings {
    pub fn new() -> Settings {
        Settings { values: HashMap::from([("depth".to_string(), 1.5)]) }
    }
    pub fn all(&self) -> &HashMap<String, f64> {
        &self.values
    }
}
pub fn nanos(d: std::time::Duration) -> u128 {
    d.as_nanos()
}
pub async fn later() {}

pub type Result<T> = std::result::Result<T, ShapeError>;

#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub enum ShapeError {
    Empty,
    Unknown(String),
    TooBig(f64, u8),
    Detail { line: u32 },
}
impl fmt::Display for ShapeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ShapeError::Empty => write!(f, "the shape is empty"),
            ShapeError::Unknown(name) => write!(f, "`{name}` isn't a shape"),
            ShapeError::TooBig(size, _) => write!(f, "{size} is too big"),
            ShapeError::Detail { line } => write!(f, "line {line}"),
        }
    }
}
impl std::error::Error for ShapeError {}

#[derive(Debug, Clone, PartialEq)]
pub enum Shape {
    Dot,
    Circle(f64),
    Named(String, Box<Shape>),
    Group(Vec<Shape>),
}
impl Shape {
    pub fn parse(text: &str) -> Result<Shape> {
        match text.split_once(' ') {
            _ if text.is_empty() => Err(ShapeError::Empty),
            Some(("circle", r)) => match r.parse() {
                Ok(r) if r > 100.0 => Err(ShapeError::TooBig(r, 100)),
                Ok(r) => Ok(Shape::Circle(r)),
                Err(_) => Err(ShapeError::Unknown(r.into())),
            },
            _ if text == "dot" => Ok(Shape::Dot),
            _ => Err(ShapeError::Unknown(text.into())),
        }
    }
    pub fn parts(&self) -> &[Shape] {
        if let Shape::Group(parts) = self { parts } else { std::slice::from_ref(self) }
    }
}
impl FromStr for Shape {
    type Err = ShapeError;
    fn from_str(s: &str) -> Result<Shape> {
        Shape::parse(s)
    }
}

pub trait Area {
    fn area(&self) -> f64;
    fn is_flat(&self) -> bool {
        self.area() == 0.0
    }
    fn bigger_than(&self, other: &Self) -> bool {
        self.area() > other.area()
    }
}
impl Area for Shape {
    fn area(&self) -> f64 {
        match self {
            Shape::Dot => 0.0,
            Shape::Circle(r) => 3.0 * r * r,
            Shape::Named(_, s) => s.area(),
            Shape::Group(parts) => parts.iter().map(Area::area).sum(),
        }
    }
}

/// It counts down, and can't be copied.
#[derive(Debug)]
pub struct Countdown {
    pub left: u32,
    pub label: String,
}
impl Countdown {
    pub fn new(left: u32) -> Self {
        Countdown { left, label: "T-".into() }
    }
    pub fn skip_to(&mut self, left: u32) -> &mut Self {
        self.left = left;
        self
    }
    pub fn into_label(self) -> String {
        self.label
    }
}
impl Iterator for Countdown {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        self.left = self.left.checked_sub(1)?;
        Some(self.left)
    }
}

/// It never ends.
pub struct Numbers(u64);
pub fn numbers() -> Numbers {
    Numbers(0)
}
impl Iterator for Numbers {
    type Item = u64;
    fn next(&mut self) -> Option<u64> {
        self.0 += 1;
        Some(self.0)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct Id(u32);
impl Id {
    pub fn number(self) -> u32 {
        self.0
    }
}
impl From<u32> for Id {
    fn from(n: u32) -> Id {
        Id(n)
    }
}
impl From<&str> for Id {
    fn from(text: &str) -> Id {
        Id(text.len() as u32)
    }
}

/// Words that borrow from a text.
#[derive(Debug, Clone)]
pub struct Words<'t> {
    text: &'t str,
    at: usize,
}
pub struct Word<'t> {
    text: &'t str,
}
impl<'t> Words<'t> {
    pub fn of(text: &'t str) -> Words<'t> {
        Words { text, at: 0 }
    }
}
impl<'t> Iterator for Words<'t> {
    type Item = Word<'t>;
    fn next(&mut self) -> Option<Word<'t>> {
        let text = self.text.split(' ').nth(self.at)?;
        self.at += 1;
        Some(Word { text })
    }
}
impl<'t> Word<'t> {
    pub fn text(&self) -> &'t str {
        self.text
    }
}

/// Its `K` isn't the one of a `Table`.
pub trait Near<K> {
    fn is_near(&self, key: K, other: K) -> bool
    where
        K: Ord,
    {
        key == other
    }
}
impl<K, V> Near<u32> for Table<K, V> {}

/// A table, generic in its keys and values.
#[derive(Debug, Clone, Default)]
pub struct Table<K, V> {
    rows: Vec<(K, V)>,
}
impl<K: PartialEq, V> Table<K, V> {
    pub fn new() -> Self {
        Table { rows: Vec::new() }
    }
    pub fn put(&mut self, key: K, value: V) -> Option<V> {
        match self.rows.iter_mut().find(|r| r.0 == key) {
            Some(row) => Some(std::mem::replace(&mut row.1, value)),
            None => {
                self.rows.push((key, value));
                None
            }
        }
    }
    pub fn find<Q: ?Sized + PartialEq>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        self.rows.iter().find(|r| r.0.borrow() == key).map(|r| &r.1)
    }
    pub fn rows(&self) -> impl Iterator<Item = (&K, &V)> {
        self.rows.iter().map(|r| (&r.0, &r.1))
    }
}

/// A number too big for a register: not `Copy`, with the four impls such types
/// have for each operator.
#[derive(Debug, Clone, PartialEq)]
pub struct Big(Vec<u32>);
impl Big {
    pub fn of(n: u32) -> Big {
        Big(vec![n])
    }
    pub fn first(&self) -> u32 {
        self.0[0]
    }
}
macro_rules! big_operator {
    ($tr:ident, $name:ident, $op:tt) => {
        impl std::ops::$tr<&Big> for &Big {
            type Output = Big;
            fn $name(self, o: &Big) -> Big { Big(vec![self.0[0] $op o.0[0]]) }
        }
        impl std::ops::$tr<Big> for Big {
            type Output = Big;
            fn $name(self, o: Big) -> Big { &self $op &o }
        }
        impl std::ops::$tr<&Big> for Big {
            type Output = Big;
            fn $name(self, o: &Big) -> Big { &self $op o }
        }
        impl std::ops::$tr<Big> for &Big {
            type Output = Big;
            fn $name(self, o: Big) -> Big { self $op &o }
        }
        impl std::ops::$tr<u32> for Big {
            type Output = Big;
            fn $name(self, o: u32) -> Big { &self $op &Big::of(o) }
        }
        impl std::ops::$tr<Big> for u32 {
            type Output = Big;
            fn $name(self, o: Big) -> Big { &Big::of(self) $op &o }
        }
    };
}
big_operator!(Add, add, +);
big_operator!(Mul, mul, *);
impl std::ops::Neg for Big {
    type Output = bool;
    fn neg(self) -> bool {
        self.0[0] == 0
    }
}
impl std::ops::AddAssign<u32> for Big {
    fn add_assign(&mut self, o: u32) {
        self.0[0] += o;
    }
}

/// Rows of numbers, indexed by row and column or by the name of a row.
#[derive(Debug, Clone)]
pub struct Grid {
    names: Vec<String>,
    rows: Vec<Row>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct Row {
    pub items: Vec<i32>,
}
impl Grid {
    pub fn new(names: Vec<String>, width: usize) -> Grid {
        let rows = names.iter().map(|_| Row { items: vec![0; width] }).collect();
        Grid { names, rows }
    }
}
impl std::ops::Index<(usize, usize)> for Grid {
    type Output = i32;
    fn index(&self, at: (usize, usize)) -> &i32 {
        &self.rows[at.0].items[at.1]
    }
}
impl std::ops::IndexMut<(usize, usize)> for Grid {
    fn index_mut(&mut self, at: (usize, usize)) -> &mut i32 {
        &mut self.rows[at.0].items[at.1]
    }
}
impl std::ops::Index<&str> for Grid {
    type Output = Row;
    fn index(&self, name: &str) -> &Row {
        &self.rows[self.names.iter().position(|n| n == name).unwrap()]
    }
}
impl std::ops::IndexMut<&str> for Grid {
    fn index_mut(&mut self, name: &str) -> &mut Row {
        let at = self.names.iter().position(|n| n == name).unwrap();
        &mut self.rows[at]
    }
}
impl std::ops::Index<usize> for Row {
    type Output = i32;
    fn index(&self, at: usize) -> &i32 {
        &self.items[at]
    }
}
impl std::ops::IndexMut<usize> for Row {
    fn index_mut(&mut self, at: usize) -> &mut i32 {
        &mut self.items[at]
    }
}

/// Things that lead to another type.
pub struct Guard(Countdown);
impl Guard {
    pub fn over(left: u32) -> Guard {
        Guard(Countdown::new(left))
    }
}
impl std::ops::Deref for Guard {
    type Target = Countdown;
    fn deref(&self) -> &Countdown {
        &self.0
    }
}
impl std::ops::DerefMut for Guard {
    fn deref_mut(&mut self) -> &mut Countdown {
        &mut self.0
    }
}
pub struct Title(String);
impl Title {
    pub fn of(text: &str) -> Title {
        Title(text.to_string())
    }
}
impl std::ops::Deref for Title {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}
/// Its fields are those of a type that can't be named.
#[derive(Debug, Clone, Copy)]
pub struct Point(hidden::Xy);
impl Point {
    pub fn new(x: f32, y: f32) -> Point {
        Point(hidden::Xy { x, y })
    }
}
impl std::ops::Deref for Point {
    type Target = hidden::Xy;
    fn deref(&self) -> &hidden::Xy {
        &self.0
    }
}
impl std::ops::DerefMut for Point {
    fn deref_mut(&mut self) -> &mut hidden::Xy {
        &mut self.0
    }
}
impl std::ops::Mul<f32> for Point {
    type Output = Point;
    fn mul(self, by: f32) -> Point {
        Point::new(self.x * by, self.y * by)
    }
}
impl std::ops::Mul<Point> for Point {
    type Output = f32;
    fn mul(self, o: Point) -> f32 {
        self.x * o.x + self.y * o.y
    }
}
impl std::ops::Mul<Point> for f32 {
    type Output = Point;
    fn mul(self, p: Point) -> Point {
        p * self
    }
}

pub const SIDES: [u32; 3] = [3, 4, 6];
pub static MOTTO: &str = "all shapes";
pub static UNIT: Pin = Pin { x: 1, y: 1 };

#[derive(Debug, Clone, PartialEq)]
pub struct Pin {
    pub x: i32,
    pub y: i32,
}
impl Pin {
    pub const ORIGIN: Pin = Pin { x: 0, y: 0 };
}

#[derive(Debug, Clone)]
pub struct Meters(pub f64);
pub struct Tag;

#[derive(Debug, Clone, Default)]
pub struct Card {
    pub title: String,
    pub lines: Vec<String>,
    pub votes: HashMap<String, u32>,
    pub pins: Vec<Pin>,
    pub nanos: u128,
    pub note: Option<String>,
}
pub type Note = Card;
pub type Rows = Vec<Vec<String>>;

#[derive(Debug, Clone)]
pub enum Move {
    Stop,
    Line { to: Pin, name: String },
    Turn { degrees: f64 },
}
pub fn route(moves: &[Move]) -> String {
    let one = |m: &Move| match m {
        Move::Stop => "stop".to_string(),
        Move::Line { to, name } => format!("{name} to {},{}", to.x, to.y),
        Move::Turn { degrees } => format!("turn {degrees}"),
    };
    moves.iter().map(one).collect::<Vec<_>>().join("; ")
}

pub trait Surface {
    fn area(&self) -> f64;
}
impl Surface for Meters {
    fn area(&self) -> f64 {
        self.0 * self.0
    }
}
pub fn area_of(shape: &dyn Surface) -> f64 {
    shape.area()
}
pub fn show(value: Box<dyn std::fmt::Display>) -> String {
    format!("<{value}>")
}
pub fn twice(n: i32, f: fn(i32) -> i32) -> i32 {
    f(f(n))
}
pub fn each(n: i32, f: &mut dyn FnMut(i32), done: Box<dyn Fn(&str) -> String>) -> String {
    (0..n).for_each(f);
    done("done")
}

#[derive(Debug, Clone)]
pub struct Secret {
    pub shown: i32,
    hidden: i32,
}
impl Secret {
    pub fn sum(&self) -> i32 {
        self.shown + self.hidden
    }
}

/// Its `None` isn't that of `Option`.
#[derive(Debug, Clone, Copy)]
pub enum Fill {
    None,
    Full,
}
pub fn fill(full: bool) -> Fill {
    if full {
        Fill::Full
    } else {
        Fill::None
    }
}

/// Methods for types that Nozomi has itself.
pub trait Ends {
    type Item;
    fn swap_ends(&mut self);
    fn ends(&self) -> Option<(&Self::Item, &Self::Item)>;
    fn is_long(&self) -> bool {
        false
    }
}
impl<T> Ends for [T] {
    type Item = T;
    fn swap_ends(&mut self) {
        let n = self.len();
        self.swap(0, n - 1);
    }
    fn ends(&self) -> Option<(&T, &T)> {
        Some((self.first()?, self.last()?))
    }
    fn is_long(&self) -> bool {
        self.len() > 3
    }
}

pub trait Speak {
    fn speak(&self) -> String;
    fn twice(&self) -> String {
        format!("{0} {0}", self.speak())
    }
    fn into_words(self) -> Vec<String>
    where
        Self: Sized,
    {
        self.speak().split(' ').map(String::from).collect()
    }
}
impl Speak for str {
    fn speak(&self) -> String {
        format!("'{self}'")
    }
}
impl Speak for i32 {
    fn speak(&self) -> String {
        format!("number {self}")
    }
}
impl<T: Speak> Speak for Option<T> {
    fn speak(&self) -> String {
        self.as_ref().map_or("nobody".into(), |x| x.speak())
    }
}

/// Methods for every iterator, as the crate `itertools` has them.
pub trait Pairs: Iterator {
    fn pairs(self) -> InPairs<Self>
    where
        Self: Sized,
    {
        InPairs { of: self }
    }
    fn largest(self) -> Option<Self::Item>
    where
        Self: Sized,
        Self::Item: Ord,
    {
        self.max()
    }
    fn zipped<J: IntoIterator>(self, other: J) -> std::iter::Zip<Self, J::IntoIter>
    where
        Self: Sized,
    {
        self.zip(other)
    }
}
impl<T: Iterator> Pairs for T {}
pub struct InPairs<I> {
    of: I,
}
impl<I: Iterator> Iterator for InPairs<I> {
    type Item = (I::Item, I::Item);
    fn next(&mut self) -> Option<Self::Item> {
        Some((self.of.next()?, self.of.next()?))
    }
}

/// The first of each, whatever they are in.
pub fn firsts<I, J>(xs: I, ys: J) -> (Option<I::Item>, Option<<J as IntoIterator>::Item>)
where
    I: IntoIterator,
    J: IntoIterator,
{
    (xs.into_iter().next(), ys.into_iter().next())
}
/// The one that comes last in the order of what `key` gives.
pub fn last_by<I: IntoIterator, K: Ord>(xs: I, key: impl Fn(&I::Item) -> K) -> Option<I::Item> {
    xs.into_iter().max_by_key(|x| key(x))
}
/// Every item as text.
pub fn shown<I: Iterator>(xs: I) -> Vec<String>
where
    I::Item: std::fmt::Display,
{
    xs.map(|x| x.to_string()).collect()
}

/// Only `IntoIterator` says what is in it.
#[derive(Debug, Default)]
pub struct Bag<T> {
    all: Vec<T>,
}
impl<T> Bag<T> {
    pub fn new() -> Bag<T> {
        Bag { all: Vec::new() }
    }
    pub fn add(&mut self, x: T) {
        self.all.push(x);
    }
}
impl<U> IntoIterator for Bag<U> {
    type Item = U;
    type IntoIter = std::vec::IntoIter<U>;
    fn into_iter(self) -> Self::IntoIter {
        self.all.into_iter()
    }
}
impl<'a, U> IntoIterator for &'a Bag<U> {
    type Item = &'a U;
    type IntoIter = std::slice::Iter<'a, U>;
    fn into_iter(self) -> Self::IntoIter {
        self.all.iter()
    }
}

/// Text, or a function that makes it.
pub trait Label {
    fn label(&mut self, shape: &Shape) -> String;
}
impl Label for &str {
    fn label(&mut self, _: &Shape) -> String {
        self.to_string()
    }
}
impl<F, T> Label for F
where
    F: FnMut(&Shape) -> T,
    T: AsRef<str>,
{
    fn label(&mut self, shape: &Shape) -> String {
        self(shape).as_ref().to_string()
    }
}
pub fn labels<L: Label>(shapes: &[Shape], mut label: L) -> String {
    let all: Vec<String> = shapes.iter().map(|s| label.label(s)).collect();
    all.join(", ")
}

/// Never ends, so a program must stop on its own.
pub fn odd_numbers() -> impl Iterator<Item = u32> {
    (0..).map(|n| n * 2 + 1)
}

/// A part of a text, as a parser has it.
#[derive(Debug, Clone)]
pub struct Token<'a> {
    text: &'a str,
    pub marks: Vec<u8>,
    pub tags: Vec<String>,
}
pub fn first_token(text: &str) -> Token<'_> {
    let text = text.split(' ').next().unwrap_or("");
    Token { text, marks: vec![1, 2], tags: vec!["x".into(), "y".into()] }
}
impl<'a> Token<'a> {
    pub fn as_str(&self) -> &'a str {
        self.text
    }
    pub fn marks(&self) -> &[u8] {
        &self.marks
    }
    pub fn tags(&self) -> &[String] {
        &self.tags
    }
}

/// Values that only a trait says something about.
pub trait Named: fmt::Display {
    fn name(&self) -> String;
}
pub trait Animal: Named {
    fn legs(&self) -> u32;
    fn eat(&mut self, food: &str) -> usize;
    fn is_big(&self) -> bool {
        self.legs() > 4
    }
    fn both<T: fmt::Debug>(&self, more: T) -> String
    where
        Self: Sized,
    {
        format!("{} {more:?}", self.name())
    }
}
struct Dog {
    eaten: Vec<String>,
}
impl fmt::Display for Dog {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "a dog that ate {}", self.eaten.len())
    }
}
impl Named for Dog {
    fn name(&self) -> String {
        "dog".into()
    }
}
impl Animal for Dog {
    fn legs(&self) -> u32 {
        4
    }
    fn eat(&mut self, food: &str) -> usize {
        self.eaten.push(food.into());
        self.eaten.len()
    }
}
struct Spider<'a>(&'a str);
impl fmt::Display for Spider<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the spider {}", self.0)
    }
}
impl Named for Spider<'_> {
    fn name(&self) -> String {
        self.0.to_uppercase()
    }
}
impl Animal for Spider<'_> {
    fn legs(&self) -> u32 {
        8
    }
    fn eat(&mut self, food: &str) -> usize {
        food.len()
    }
}
pub fn dog() -> impl Animal {
    Dog { eaten: vec![] }
}
pub fn maybe_dog(is_there: bool) -> Option<impl Animal> {
    is_there.then(dog)
}
pub fn spider(name: &str) -> impl Animal + '_ {
    Spider(name)
}
pub fn boxed_dog() -> Box<dyn Animal> {
    Box::new(Dog { eaten: vec!["shoe".into()] })
}
pub fn boxed_spider<'a>(name: &'a str) -> Box<dyn Animal + 'a> {
    Box::new(Spider(name))
}
pub fn zoo() -> Vec<Box<dyn Animal + Send>> {
    vec![Box::new(Dog { eaten: vec![] }), Box::new(Spider("tim"))]
}
pub fn legs_of(animal: &dyn Animal) -> u32 {
    animal.legs()
}
pub fn feed(animal: &mut dyn Animal) -> usize {
    animal.eat("hay")
}
pub fn sell(animal: Box<dyn Animal>) -> String {
    format!("sold {animal}")
}
pub struct Pen {
    pub animal: Box<dyn Animal>,
    pub size: u32,
}
pub fn pen(size: u32) -> Pen {
    Pen { animal: boxed_dog(), size }
}
pub fn up_to(end: u32) -> Box<dyn Iterator<Item = u32>> {
    Box::new(0..end)
}
pub fn sum_all(items: Box<dyn Iterator<Item = u32>>) -> u32 {
    items.sum()
}

/// Its size is a part of its type.
#[derive(Debug, Clone, PartialEq)]
pub struct Matrix<T, const R: usize, const C: usize> {
    pub rows: [[T; C]; R],
}
pub type Square<const N: usize> = Matrix<f64, N, N>;
impl<T: Copy, const R: usize, const C: usize> Matrix<T, R, C> {
    pub fn filled(with: T) -> Self {
        Matrix { rows: [[with; C]; R] }
    }
    pub fn from_rows(rows: [[T; C]; R]) -> Self {
        Matrix { rows }
    }
    pub fn turned(&self) -> Matrix<T, C, R> {
        Matrix { rows: std::array::from_fn(|c| std::array::from_fn(|r| self.rows[r][c])) }
    }
    pub fn row(&self, at: usize) -> [T; C] {
        self.rows[at]
    }
    pub fn size(&self) -> (usize, usize) {
        (R, C)
    }
}
impl<const R: usize, const C: usize, const D: usize> std::ops::Mul<&Matrix<f64, C, D>> for &Matrix<f64, R, C> {
    type Output = Matrix<f64, R, D>;
    fn mul(self, o: &Matrix<f64, C, D>) -> Matrix<f64, R, D> {
        let cell = |r: usize, d: usize| (0..C).map(|c| self.rows[r][c] * o.rows[c][d]).sum();
        Matrix { rows: std::array::from_fn(|r| std::array::from_fn(|d| cell(r, d))) }
    }
}
pub fn one<const N: usize>() -> Square<N> {
    Matrix { rows: std::array::from_fn(|r| std::array::from_fn(|c| (r == c) as u32 as f64)) }
}
pub fn trace<const N: usize>(of: &Matrix<f64, N, N>) -> f64 {
    (0..N).map(|i| of.rows[i][i]).sum()
}
pub fn first_of<const N: usize>(items: [u32; N]) -> u32 {
    items[0]
}

/// The error can be left out.
pub type Outcome<T, E = ShapeError> = std::result::Result<T, E>;
pub fn half(n: u32) -> Outcome<u32> {
    if n % 2 == 0 { Ok(n / 2) } else { Err(ShapeError::Unknown(format!("half of {n}"))) }
}
impl Matrix<f64, 2, 2> {
    pub fn determinant(&self) -> f64 {
        self.rows[0][0] * self.rows[1][1] - self.rows[0][1] * self.rows[1][0]
    }
}

/// A trait with a derive of the same name.
pub trait Part: Sized {
    fn shown(&self) -> String;
    fn blank() -> Self;
    /// Changes `self` and gives back what it was.
    fn clear(&mut self) -> Self {
        std::mem::replace(self, Self::blank())
    }
    fn both(self, other: &Self) -> String {
        format!("{} and {}", self.shown(), other.shown())
    }
}
pub use shapes_derive::Part;
#[doc(hidden)]
pub use shapes_derive::Silent;

macro_rules! part {
    ($($t:ty),*) => {$(
        impl Part for $t {
            fn shown(&self) -> String { format!("{self:?}") }
            fn blank() -> Self { Default::default() }
        }
    )*};
}
part!(u32, i64, f64, bool, char, String);
impl<T: Part> Part for Vec<T> {
    fn shown(&self) -> String {
        format!("[{}]", self.iter().map(Part::shown).collect::<Vec<_>>().join("; "))
    }
    fn blank() -> Self {
        vec![T::blank()]
    }
}
impl<T: Part> Part for Option<T> {
    fn shown(&self) -> String {
        self.as_ref().map_or("-".into(), Part::shown)
    }
    fn blank() -> Self {
        None
    }
}
impl<T: Part> Part for Box<T> {
    fn shown(&self) -> String {
        T::shown(self)
    }
    fn blank() -> Self {
        Box::new(T::blank())
    }
}
impl<A: Part, B: Part> Part for (A, B) {
    fn shown(&self) -> String {
        format!("({}, {})", self.0.shown(), self.1.shown())
    }
    fn blank() -> Self {
        (A::blank(), B::blank())
    }
}
impl<V: Part> Part for HashMap<String, V> {
    fn shown(&self) -> String {
        let mut all: Vec<_> = self.iter().map(|(k, v)| format!("{k}={}", v.shown())).collect();
        all.sort();
        format!("{{{}}}", all.join(" "))
    }
    fn blank() -> Self {
        HashMap::new()
    }
}

/// A generic type that holds one.
#[derive(Clone)]
pub struct Packed<T: Part> {
    pub part: T,
    pub count: u32,
}
pub fn pack<T: Part>(part: T) -> Packed<T> {
    Packed { part, count: 1 }
}
impl<T: Part> Packed<T> {
    pub fn show(&self) -> String {
        self.part.shown()
    }
    pub fn open(self) -> T {
        self.part
    }
}
pub fn blank_out<T: Part>(part: &mut T) {
    part.clear();
}
pub fn keep<T: Part>(parts: Vec<T>, test: impl Fn(&T) -> bool) -> Vec<T> {
    parts.into_iter().filter(|p| test(p)).collect()
}
pub fn read<T: Part>(is_there: bool) -> std::result::Result<T, String> {
    if is_there { Ok(T::blank()) } else { Err("nothing".into()) }
}

/// Spots in two and three dimensions, which have the same methods, each in an
/// `impl` of its own.
#[derive(Debug, Clone, Copy, PartialEq)]
#[repr(C)]
pub struct Spot<T, const N: usize> {
    pub at: [T; N],
}
pub type Flat<T> = Spot<T, 2>;
pub type Solid<T> = Spot<T, 3>;
impl<T> Spot<T, 2> {
    pub const SIDES: u32 = 4;
    pub fn new(x: T, y: T) -> Self {
        Spot { at: [x, y] }
    }
    pub fn deeper(self, z: T) -> Spot<T, 3> {
        let [x, y] = self.at;
        Spot { at: [x, y, z] }
    }
}
impl<T> Spot<T, 3> {
    pub const SIDES: u32 = 6;
    pub fn new(x: T, y: T, z: T) -> Self {
        Spot { at: [x, y, z] }
    }
    pub fn raise(&mut self, by: T) {
        self.at[2] = by;
    }
}
impl Spot<f64, 2> {
    pub fn size(&self) -> f64 {
        self.at[0] * self.at[1]
    }
}
impl Spot<f64, 3> {
    /// It has the name of a field that `Deref` leads to.
    pub fn x() -> Self {
        Spot { at: [1.0, 0.0, 0.0] }
    }
    pub fn size(&self) -> f64 {
        self.at[0] * self.at[1] * self.at[2]
    }
}
impl Spot<u8, 3> {
    pub fn size(&self) -> String {
        format!("{:?} small ones", self.at)
    }
}
/// The names of its parts, as `nalgebra` has them.
#[repr(C)]
pub struct Xyz<T> {
    pub x: T,
    pub y: T,
    pub z: T,
}
impl std::ops::Deref for Spot<f64, 3> {
    type Target = Xyz<f64>;
    fn deref(&self) -> &Xyz<f64> {
        // SAFETY: three `f64`, one after the other, in both.
        unsafe { &*(self as *const Self).cast() }
    }
}
impl std::ops::DerefMut for Spot<f64, 3> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        // SAFETY: as in `deref`.
        unsafe { &mut *(self as *mut Self).cast() }
    }
}

impl Card {
    /// The line that is longest, to change it.
    pub fn longest(&mut self) -> &mut String {
        self.lines.iter_mut().max_by_key(|l| l.len()).expect("there is a line")
    }
}
/// Functions that Rust gives.
pub fn adder(by: i32) -> impl Fn(i32) -> i32 {
    move |n| n + by
}
pub fn greeter(word: &str) -> Box<dyn Fn(&str, u32) -> String + Send + Sync> {
    let word = word.to_string();
    Box::new(move |name, times| format!("{word} {name}").repeat(times as usize))
}
pub fn plain_double() -> fn(i32) -> i32 {
    |n| n * 2
}
pub fn counter() -> impl FnMut() -> u32 {
    let mut n = 0;
    move || {
        n += 1;
        n
    }
}

impl Pen {
    pub fn resident(&self) -> &dyn Animal {
        &*self.animal
    }
    pub fn resident_mut(&mut self) -> &mut dyn Animal {
        &mut *self.animal
    }
}
pub fn loudest<'a>(animals: &'a [Box<dyn Animal + Send>]) -> Option<&'a (dyn Animal + Send)> {
    animals.iter().max_by_key(|a| a.name().len()).map(|a| &**a)
}

/// A trait with types in its brackets, which builds on another one.
pub trait Keeper<K> {
    fn keep(&mut self, key: K);
    fn kept(&self) -> usize;
}
pub trait Handler<A, B = A>: Keeper<A> {
    type Out;
    fn handle(&self, a: &A, b: B) -> Self::Out;
    fn first(&self) -> Option<&A>;
}
pub struct Shelf(Vec<String>);
impl Keeper<String> for Shelf {
    fn keep(&mut self, key: String) {
        self.0.push(key);
    }
    fn kept(&self) -> usize {
        self.0.len()
    }
}
impl Handler<String, u32> for Shelf {
    type Out = (String, u32);
    fn handle(&self, a: &String, b: u32) -> (String, u32) {
        (format!("{a}{}", self.0.len()), b + 1)
    }
    fn first(&self) -> Option<&String> {
        self.0.first()
    }
}
pub fn handler() -> Box<dyn Handler<String, u32, Out = (String, u32)>> {
    Box::new(Shelf(vec![]))
}
pub fn run(handler: &dyn Handler<String, u32, Out = (String, u32)>, times: u32) -> u32 {
    handler.handle(&"x".to_string(), times).1
}

pub fn starts_with(start: &str) -> impl Fn(&str) -> bool + '_ {
    move |text| text.starts_with(start)
}

#[derive(Debug, Clone, Default)]
pub struct Deck {
    pub cards: Vec<Card>,
    pub top: Option<Card>,
}

pub struct Sink<'a> {
    all: Vec<&'a str>,
}
impl<'a> Sink<'a> {
    pub fn empty() -> Sink<'a> {
        Sink { all: Vec::new() }
    }
    pub fn put(&mut self, text: &'a str) {
        self.all.push(text);
    }
    pub fn count(&mut self, letter: &str) -> usize {
        self.all.iter().filter(|text| text.contains(letter)).count()
    }
    pub fn last(&self) -> &'a str {
        self.all.last().unwrap_or(&"")
    }
}
pub fn put_in<'a>(sink: &mut Sink<'a>, text: &'a str) {
    sink.put(text);
}

/// Keeps a text through a `&`.
pub struct Quiet<'a>(std::cell::RefCell<Vec<&'a str>>);
impl<'a> Quiet<'a> {
    pub fn empty() -> Quiet<'a> {
        Quiet(Default::default())
    }
    pub fn put(&self, text: &'a str) {
        self.0.borrow_mut().push(text);
    }
    pub fn count(&self) -> usize {
        self.0.borrow().len()
    }
}

/// Uses what it holds when it is dropped.
pub struct Farewell<'a>(Vec<&'a str>);
impl<'a> Farewell<'a> {
    pub fn empty() -> Farewell<'a> {
        Farewell(Vec::new())
    }
    pub fn put(&mut self, text: &'a str) {
        self.0.push(text);
    }
}
impl Drop for Farewell<'_> {
    fn drop(&mut self) {
        std::hint::black_box(self.0.concat());
    }
}

pub fn serve_once() -> String {
    use std::io::{BufRead, BufReader, Write};
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap();
    std::thread::spawn(move || {
        let (mut client, _) = listener.accept().unwrap();
        for line in BufReader::new(&client).lines() {
            if line.unwrap().is_empty() {
                break;
            }
        }
        client.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhello").unwrap();
    });
    format!("http://{address}/")
}

pub fn describe<T: fmt::Debug>(value: &T) -> String {
    format!("{value:?}")
}

pub fn round_trip<T: fmt::Debug>(value: T) -> T {
    value
}

/// Like the parameters of a query: there for arrays and `()`, not for a `Vec`.
pub trait Values {
    fn show(&self) -> String;
}
impl Values for () {
    fn show(&self) -> String {
        "nothing".into()
    }
}
impl<T: fmt::Display> Values for [T; 1] {
    fn show(&self) -> String {
        format!("one: {}", self[0])
    }
}
impl<T: fmt::Display> Values for [T; 2] {
    fn show(&self) -> String {
        format!("two: {}, {}", self[0], self[1])
    }
}
pub fn show_values<V: Values>(values: V) -> String {
    values.show()
}

/// A place in a row: a number or a name.
pub trait Place {
    fn find(&self, names: &[&str]) -> usize;
}
impl Place for usize {
    fn find(&self, _: &[&str]) -> usize {
        *self
    }
}
impl Place for &str {
    fn find(&self, names: &[&str]) -> usize {
        names.iter().position(|n| n == self).unwrap()
    }
}
pub struct Notebook(Vec<u32>);
impl Notebook {
    pub fn new() -> Notebook {
        Notebook(vec![7, 8])
    }
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn at<P: Place>(&self, place: P) -> u32 {
        self.0[place.find(&["first", "second"])]
    }
    pub fn add(&mut self, count: usize) {
        self.0.push(count as u32);
    }
    pub fn mapped<T, F: FnMut(&u32) -> T>(&self, f: F) -> Mapped<'_, F> {
        Mapped { items: self.0.iter(), f }
    }
}

/// An iterator that keeps the function.
pub struct Mapped<'a, F> {
    items: std::slice::Iter<'a, u32>,
    f: F,
}
impl<T, F: FnMut(&u32) -> T> Iterator for Mapped<'_, F> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        self.items.next().map(&mut self.f)
    }
}

/// A place in a tree of names, with an operator for every kind of borrow.
#[derive(Clone, Debug)]
pub struct Branch {
    pub name: String,
}
impl Branch {
    pub fn new(name: &str) -> Branch {
        Branch { name: name.into() }
    }
}
impl<T: ToString> std::ops::Div<T> for &mut Branch {
    type Output = Branch;
    fn div(self, below: T) -> Branch {
        Branch { name: format!("{}!{}", self.name, below.to_string()) }
    }
}
impl<T: ToString> std::ops::Div<T> for &Branch {
    type Output = Branch;
    fn div(self, below: T) -> Branch {
        Branch { name: format!("{}/{}", self.name, below.to_string()) }
    }
}

/// The second type is the first one if nothing else is said.
#[derive(Clone, Debug, PartialEq)]
pub enum Either<A, B = A> {
    Left(A),
    Right(B),
}
impl<A, B> Either<A, B> {
    pub fn is_left(&self) -> bool {
        matches!(self, Either::Left(_))
    }
    pub fn right(self) -> Option<B> {
        match self {
            Either::Right(b) => Some(b),
            _ => None,
        }
    }
}
pub fn either(n: i32) -> Either<i32, String> {
    if n < 0 {
        Either::Right(format!("{n}"))
    } else {
        Either::Left(n)
    }
}
pub fn same(n: i32) -> Either<i32> {
    Either::Right(n)
}

/// How big something is. In a list or a tuple the numbers are always `i64`.
pub trait Extent {
    fn sides(&self) -> Vec<i64>;
}
impl Extent for i64 {
    fn sides(&self) -> Vec<i64> {
        vec![*self]
    }
}
impl Extent for usize {
    fn sides(&self) -> Vec<i64> {
        vec![*self as i64]
    }
}
impl Extent for (i64, i64) {
    fn sides(&self) -> Vec<i64> {
        vec![self.0, self.1]
    }
}
impl Extent for [i64; 3] {
    fn sides(&self) -> Vec<i64> {
        self.to_vec()
    }
}
pub fn room<T: Extent>(of: T) -> i64 {
    of.sides().iter().product()
}

/// Any kind of range, as `drain` and `get_range` take.
pub fn between(items: &[u32], range: impl std::ops::RangeBounds<usize>) -> Vec<u32> {
    items[(range.start_bound().cloned(), range.end_bound().cloned())].to_vec()
}

/// Made from a few types.
pub struct Remark(String);
impl From<&str> for Remark {
    fn from(text: &str) -> Remark {
        Remark(text.to_string())
    }
}
impl From<String> for Remark {
    fn from(text: String) -> Remark {
        Remark(text)
    }
}
impl From<u32> for Remark {
    fn from(number: u32) -> Remark {
        Remark(format!("no. {number}"))
    }
}
impl<T: Into<Remark>> From<Vec<T>> for Remark {
    fn from(all: Vec<T>) -> Remark {
        let all: Vec<String> = all.into_iter().map(|n| n.into().0).collect();
        Remark(all.join(", "))
    }
}
#[allow(clippy::from_over_into)]
impl Into<Remark> for bool {
    fn into(self) -> Remark {
        Remark(if self { "yes" } else { "no" }.into())
    }
}
impl Remark {
    pub fn new(text: impl Into<Remark>) -> Remark {
        text.into()
    }
    pub fn text(&self) -> &str {
        &self.0
    }
}
/// Bytes, or a text.
pub fn count_bytes(data: impl AsRef<[u8]>) -> usize {
    data.as_ref().len()
}
