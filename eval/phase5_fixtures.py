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
            for month, people in [(3, [1, 2, 2, 3, 4, 5]), (1, [6, 7, 16]), (2, [8, 17, 18]), (4, range(9, 15))]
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
    "T13": Fixture(
        {"stock.csv": "sku,target,ready,incoming\nC,8,3,2\nB,6,1,\nD,4,3,1\nA,9,4,2\nE,2,4,\n"},
        stdout=("sku,shortage\nB,5\nA,3\nC,3\n",),
    ),
    "T14": Fixture(
        {"meters.csv": "station,revision,reading\nZ,4,8.50\nB,1,2.00\nZ,4,9.75\nB,3,\nZ,2,0.50\n"},
        stdout=("station,revision,reading\nB,3,\nZ,4,8.5\n",),
    ),
    "T15": Fixture(
        {"charges.csv": "account,bill,amount\n9,7,2.00\n4,7,3.50\n4,6,1.25\n9,2,5.00\n",
         "settled.csv": "account,bill\n9,7\n9,7\n4,3\n"},
        report="due.parquet",
        parquet=(("account", "due"), (4, Decimal("4.75")), (9, Decimal("5.00"))),
    ),
    "T16": Fixture(
        {"samples.csv": "site,low,high\nY,,20\nA,2,\nY,3,18\n"},
        stdout=("site,metric,value\nY,low,\nY,high,20\nA,low,2\nA,high,\nY,low,3\nY,high,18\n",),
    ),
    "T17": Fixture(
        {"checks.csv": "unit,day,score\n2,2024-04-05,7\n1,2024-04-01,2\n2,2024-04-03,9\n2,2024-04-05,3\n"},
        stdout=("unit,day,score,previous\n2,2024-04-05,7,2024-04-03\n1,2024-04-01,2,\n"
                "2,2024-04-03,9,\n2,2024-04-05,3,2024-04-05\n",),
    ),
    "T18": Fixture(
        {"orders.csv": "item,qty\n6,2\n4,3\n6,7\n8,1\n", "packs.csv": "item,size\n8,3\n6,5\n"},
        stdout=("item,qty,units\n6,2,10\n4,3,3\n6,7,35\n8,1,3\n",),
    ),
    "T19": Fixture(
        {"shipments.csv": "parcel,due,delivered\n8,2024-02-28,2024-03-01\n2,2024-05-01,\n"
                          "4,2024-04-30,2024-05-01\n3,2024-05-01,2024-04-30\n1,2024-05-01,2024-05-01\n"},
        stdout=("parcel,days_late\n8,2\n4,1\n",),
    ),
    "T20": Fixture(
        {"requests.csv": "applicant,points,bonus\n6,10,\n8,9,1\n2,9,1\n4,7,4\n1,4,\n"},
        report="top.jsonl",
        records=(dict(applicant=4, total=11), dict(applicant=2, total=10), dict(applicant=6, total=10)),
    ),
    "T21": Fixture(
        {"yield.csv": "lot,units,waste\nB,0,0\nA,-3,2\nZ,8,2\nD,three,1\nB,7,1\n"},
        stdout=("lot,usable\nB,0\nZ,6\nB,6\n", "line,column,error_kind\n2,units,constraint\n4,units,decode\n"),
    ),
    "T22": Fixture(
        {"active.csv": "course\n8\n4\n8\n"},
        report="best.parquet",
        parquet=(("student", "attempt_count", "best"), (1, 3, 85), (3, 1, 60)),
        setup="""
            CREATE TABLE attempts(student bigint NOT NULL, course bigint NOT NULL, score bigint NOT NULL);
            INSERT INTO attempts VALUES (3,8,60),(1,4,85),(1,8,50),(2,9,99),(1,4,79);
        """,
    ),
    "T23": Fixture(
        {"tickets.csv": "team,minutes,agent\nY,10,3\nA,,2\nY,11,3\nB,5,3\nY,99,1\nB,2,1\n"},
        stdout=("team,staff,typical,total\nY,2,11.0,3\nA,1,,1\nB,2,3.5,2\n",),
    ),
    "T24": Fixture(
        {"parts.csv": "batch,code,qty\n8,BB:0,2\n3,AC:09,9\n1,BC,5\n3,D:12:L,1\n4,R:-2,6\n5,X:3,4\n"},
        stdout=("batch,part,qty\n8,0,2\n3,12,1\n5,3,4\n",),
    ),
    "T25": Fixture(
        {"visits.csv": "machine,visited,hours\n3,2026-02-06,9\n1,2026-02-02,8\n3,2026-02-01,4\n3,2026-02-06,6\n"},
        stdout=("machine,visited,hours,next_visit\n3,2026-02-06,9,2026-02-06\n1,2026-02-02,8,\n"
                "3,2026-02-01,4,2026-02-06\n3,2026-02-06,6,\n",),
    ),
    "T26": Fixture(
        {"coolers.csv": "zone,reading\nY,8\nA,\nY,-1\nB,9\nY,10\nB,11\n"},
        stdout=("zone,lowest,hot\nY,-1,1\nA,,0\nB,9,2\n",),
    ),
    "T27": Fixture(
        {"dispatch.csv": "route,crate,issued\n8,1,5\n7,4,5\n8,3,1\n9,3,4\n2,1,5\n",
         "fees.csv": "crate,fee\n1,2\n3,4\n"},
        stdout=("route,deposit\n9,16\n2,10\n8,10\n8,4\n",),
    ),
    "T28": Fixture(
        {"weights.csv": "barcode,grams,tare\n Xb ,22,4\nA,0,\nB,err,\nbC,12,\nD,9,11\n"},
        stdout=("code,net_grams\nXB,18\nBC,12\nD,-2\n", "line,column,error_kind\n2,grams,constraint\n3,grams,decode\n"),
    ),
    "T29": Fixture(
        {"times.csv": "runner,heat,elapsed\n4,2,19\n8,1,25\n1,2,19\n2,2,22\n9,1,23\n"},
        report="standings.parquet",
        parquet=(("heat", "runner", "place"), (1, 9, 1), (1, 8, 2), (2, 1, 1), (2, 4, 1), (2, 2, 3)),
    ),
    "T30": Fixture(
        {"moves.csv": "origin,depot,boxes\nB,A,3\nA,A,9\nC,A,0\nA,B,8\nC,A,4\nD,A,-4\nB,C,err\n"},
        stdout=("depot,origin,shipments,boxes_sent\nA,B,1,3\nA,C,2,4\nB,A,1,8\n",
                "line,column,error_kind\n6,boxes,constraint\n7,boxes,decode\n"),
    ),
    "T31": Fixture(
        {"local.csv": "section,label,priority\n4, Pine ,5\n1,Desk,3\n",
         "remote.csv": "section,label,priority\n4,Ash,5\n3,Elm,1\n1, Oak,7\n"},
        stdout=("section,title\n1,Oak\n3,Elm\n4,Pine\n",),
    ),
    "T32": Fixture(
        {"leave.csv": "worker,earned,used,carried\n9,4,5,1\n3,9,4,\n1,4,6,\n5,1,2,3\n"},
        report="leave.jsonl",
        records=(dict(worker=3, days_left=5), dict(worker=5, days_left=2), dict(worker=9, days_left=0)),
    ),
}
