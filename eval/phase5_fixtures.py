import hmac
import json
from dataclasses import dataclass
from datetime import date
from decimal import Decimal


def jsonl(*rows):
    return "".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows)


def notes_csv(key):
    def token(person):
        message = f'(pseudonym 1 "person_id" ((int false) {person}))\n'.encode()
        return "1-" + hmac.digest(key.encode(), message, "sha256").hex()

    return (
        "person_id,comment\n"
        f"{token(81)},\"'  Keep me  \"\n"
        f"{token(74)},\"'=SUM(1,2)\"\n"
    ).encode()


@dataclass(frozen=True)
class Fixture:
    inputs: dict[str, str]
    stdout: tuple[str, ...] = ()
    report: str = ""
    parquet: tuple = ()
    records: tuple = ()
    setup: str = ""


FIXTURES = {
    "T01": Fixture(
        {"expenses.csv": "Category,Amount\nRail,1.25\nBooks,0.00\nRail,3.30\nRail,-1.00\nBooks,bad\n"},
        stdout=(
            "category,total\nBooks,0.0\nRail,4.55\n",
            "line,column,error_kind\n"
            "4,amount,constraint\n"
            "5,amount,decode\n",
        ),
    ),
    "T02": Fixture(
        {"pay.csv": "emp_id,gross,bonus\n31,4.005,\n12,0.004,\n41,5.00,1.015\n17,-1.00,0.01\n"},
        report="net.parquet",
        parquet=(
            ("emp_id", "gross", "bonus", "net"),
            (31, Decimal("4.005"), None, Decimal("4.00")),
            (41, Decimal("5.00"), Decimal("1.015"), Decimal("6.02")),
        ),
    ),
    "T03": Fixture(
        {},
        report="credits.parquet",
        parquet=(("program", "headcount", "total_credits"), ("Arts", 2, 9), ("Music", 1, 7)),
        setup="""
            CREATE TABLE students(student_id bigint PRIMARY KEY, program text NOT NULL);
            CREATE TABLE enrollments(enrollment_id bigint PRIMARY KEY, student_id bigint NOT NULL, credits bigint NOT NULL);
            INSERT INTO students VALUES (1,'Music'),(2,'Arts'),(3,'Arts'),(4,'History');
            INSERT INTO enrollments VALUES (1,1,7),(2,2,3),(3,2,4),(4,3,2),(5,9,10);
        """,
    ),
    "T04": Fixture(
        {"sales.jsonl": jsonl(
            dict(region="West", day="2025-12-02", amount=4.25),
            dict(region="East", day="2025-12-01", amount=2.75),
            dict(region="West", day="2025-12-01", amount=1.50),
            dict(region="East", day="2025-12-01", amount=-1.00),
        )},
        stdout=(
            "region,day,amount,seq,running\n"
            "East,2025-12-01,2.75,1,2.75\nEast,2025-12-01,-1.0,2,1.75\n"
            "West,2025-12-01,1.5,1,1.5\nWest,2025-12-02,4.25,2,5.75\n",
        ),
    ),
    "T05": Fixture(
        {"staging/roster.jsonl": jsonl(
            dict(person_id=1, email="other@example.org"),
            dict(person_id=2, email="first.last"),
            dict(person_id=3, email=" A@B "),
            dict(person_id=4, email="bad"),
            dict(person_id=5, email=" New@Example.ORG "),
        )},
        report="bad_roster.jsonl",
        records=(
            dict(line=2, column="email", error_kind="constraint"),
            dict(line=4, column="email", error_kind="constraint"),
        ),
        setup="""
            CREATE TABLE roster(person_id bigint PRIMARY KEY, email text NOT NULL);
            INSERT INTO roster VALUES (1,'original@example.org'),(7,'keep@example.org');
            CREATE TABLE changes(action text, id bigint);
            CREATE FUNCTION record_change() RETURNS trigger LANGUAGE plpgsql AS $$
            BEGIN INSERT INTO changes VALUES (TG_OP, NEW.person_id); RETURN NEW; END $$;
            CREATE TRIGGER record_changes AFTER INSERT OR UPDATE ON roster
            FOR EACH ROW EXECUTE FUNCTION record_change();
        """,
    ),
    "T06": Fixture(
        {"staging/courses.jsonl": jsonl(
            dict(code="BIO", credits=4), dict(code="ART", credits=2), dict(code="ANT", credits=3),
        )},
        stdout=("code,credits\nBIO,4\nANT,3\n",),
    ),
    "T07": Fixture(
        {"staging/events.jsonl": jsonl(
            dict(id=23, kind="a"), dict(id=12, kind="b"), dict(id=23, kind="z"),
        )},
        stdout=("id,kind\n23,a\n12,b\n",),
    ),
    "T08": Fixture(
        {"visits.jsonl": jsonl(*(
            dict(person=person, day=f"2025-{month:02d}-12")
            for month, people in [(3, [1, 2, 2, 3, 4, 5]), (1, [6, 7]), (2, [8]), (4, range(9, 15))]
            for person in people
        ))},
        report="monthly_visits.parquet",
        parquet=(("month", "people"), (date(2025, 3, 1), 5), (date(2025, 4, 1), 6)),
    ),
    "T09": Fixture(
        {"notes.jsonl": jsonl(dict(person_id=81, comment="  Keep me  "), dict(person_id=74, comment="=SUM(1,2)"))},
        report="notes.csv",
    ),
    "T10": Fixture(
        {"quarters.csv": "dept,quarter,revenue\nWest,q2,3.25\nEast,q1,1.50\nEast,q2,2.25\nNorth,q1,6.50\n"},
        stdout=("dept,q1,q2,total\nWest,,3.25,3.25\nEast,1.5,2.25,3.75\nNorth,6.5,,6.5\n",),
    ),
    "T11": Fixture(
        {"north.csv": "name,qty\n Pen ,4\nPad,-2\nInk,0\n", "south.csv": "name,qty\nPen,4\nBook,3\nPen,1\n"},
        stdout=("name,qty\nBook,3\nPen,1\nPen,4\n",),
    ),
    "T12": Fixture(
        {"applicants.jsonl": jsonl(dict(ssn="synthetic-A", age=35, code="A_2"), dict(ssn="synthetic-B", age=40, code="Z9"))},
        report="clean.jsonl",
        records=(
            dict(ssn="[REDACTED]", age=35, code="A_2", age_band=30, clean_code="A_2"),
            dict(ssn="[REDACTED]", age=40, code="Z9", age_band=40, clean_code="Z9"),
        ),
    ),
}
