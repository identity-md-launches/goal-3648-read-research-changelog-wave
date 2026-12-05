import FloorStudy.ForsRiskBounds.Interface

namespace FloorStudy.ForsRows20

open ForsRiskBounds

/-- A q20 risk corner. The certificate stores `m = k - 1`. -/
structure Corner where
  h : ℕ
  m : ℕ
  a : ℕ
  z : ℕ
  low : ℕ

/-- The q20 terminal shape and risk interval. `z` is the recorded `z_min`. -/
structure Terminal where
  d : ℕ
  u : ℕ
  k : ℕ
  a : ℕ
  z : ℕ
  low : ℕ
  high : ℕ

abbrev Corner.Checked (r : Corner) : Prop :=
  CornerCertificate (2^512) 20 r.h r.m r.a r.z r.low

abbrev Terminal.Checked (r : Terminal) : Prop :=
  TerminalCertificate (2^512) 20 (r.d * r.u) r.k r.a r.z r.low r.high

end FloorStudy.ForsRows20
