import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42829 : Forces 13 101 9 [1,0,6,0,0,0,4,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step42830 : Forces 13 101 9 [1,8,6,0,0,0,4,0,0,7,3,2] [] Required := by
  refine priced 5000 [(769,p 0x1544841c79a58841842082102),(385,p 0x1544841c79a2108),(769,p 0x1544841c7962108),(577,p 0x1544841c294a)] ?_
  decide +kernel

theorem step88896 : Forces 13 101 10 [1,0,6,8,0,0,4,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a2394814a3162882),(1,p 0xca64a0e44f18a4122082),(1,p 0x9a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step88897 : Forces 13 101 10 [1,9,6,8,0,0,4,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step88898 : Forces 13 101 10 [1,0,6,8,9,0,4,0,0,7,3,2] [] Required := by
  refine priced 9998 [(517,p 0xcb2620e44831439881cc3162882),(345,p 0x653250722398a18c4122082),(172,p 0x32992838f1cc5122082),(690,p 0x26890838f18c50e1882)] ?_
  decide +kernel

theorem step88899 : Forces 13 101 10 [1,0,6,8,0,9,4,0,0,7,3,2] [] Required := by
  refine priced 9998 [(185,p 0xcb2620e25062241481ca3162882),(1111,p 0xca64a0e21061e314814a3122082),(926,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step88900 : Forces 13 101 10 [1,0,6,8,0,0,4,9,0,7,3,2] [] Required := by
  refine priced 10000 [(714,p 0xc98940c49c9a239481ca3162882),(715,p 0x12948f14a50e1882),(714,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step88901 : Forces 13 101 10 [1,0,6,8,0,0,4,0,9,7,3,2] [] Required := by
  refine priced 10001 [(182,p 0x64c41ca9e39481ca3162882),(182,p 0x64a41c89e394818a3122082),(272,p 0x54941c89e394818a3122082),(1455,p 0x26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step42831 : Forces 13 101 9 [1,0,6,8,0,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step88896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88897⟩, True.intro⟩, True.intro⟩, step88898⟩, step88899⟩, True.intro⟩, step88900⟩, step88901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88902 : Forces 13 101 10 [1,0,6,0,8,0,4,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step88903 : Forces 13 101 10 [1,9,6,0,8,0,4,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step88904 : Forces 13 101 10 [1,0,6,9,8,0,4,0,0,7,3,2] [] Required := by
  refine priced 10000 [(625,p 0xcb2620e44831439881cc3162882),(208,p 0x32990838f1cc5122082),(521,p 0x2a890838f1cc50e1882),(417,p 0x9a2420e1cc60e1882)] ?_
  decide +kernel

theorem step88905 : Forces 13 101 10 [1,0,6,0,8,9,4,0,0,7,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step231372 : Forces 13 101 12 [1,0,6,0,8,0,4,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step231373 : Forces 13 101 12 [1,11,6,0,8,0,4,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step231374 : Forces 13 101 12 [1,0,6,11,8,0,4,9,0,7,3,2] [] Required := by
  refine priced 10002 [(682,p 0x64c4a0624e4c831439881cc3162882),(227,p 0x12948f18c50e1882),(909,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step427110 : Forces 13 101 15 [1,0,6,0,8,11,4,9,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step427111 : Forces 13 101 15 [1,14,6,0,8,11,4,9,0,7,3,2] [] Required := by
  refine collision 0 2 5 7 15 ?_
  decide +kernel

theorem step427112 : Forces 13 101 15 [1,0,6,14,8,11,4,9,0,7,3,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e2526162882),(1923,p 0xa1082)] ?_
  decide +kernel

theorem step427113 : Forces 13 101 15 [1,0,6,0,8,11,4,9,14,7,3,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step392154 : Forces 13 101 14 [1,0,6,0,8,11,4,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step427110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step427111⟩, True.intro⟩, step427112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325693 : Forces 13 101 13 [1,0,6,0,8,11,4,9,0,7,3,2] [] Required := by
  refine advance 6 8 ?_ step392154
  decide +kernel

theorem step231375 : Forces 13 101 12 [1,0,6,0,8,11,4,9,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step325693
  decide +kernel

theorem step231376 : Forces 13 101 12 [1,0,6,0,8,0,4,9,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step151482 : Forces 13 101 11 [1,0,6,0,8,0,4,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step231372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231373⟩, True.intro⟩, step231374⟩, True.intro⟩, step231375⟩, True.intro⟩, True.intro⟩, step231376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88906 : Forces 13 101 10 [1,0,6,0,8,0,4,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step151482
  decide +kernel

theorem step88907 : Forces 13 101 10 [1,0,6,0,8,0,4,0,9,7,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42832 : Forces 13 101 9 [1,0,6,0,8,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step88902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88903⟩, True.intro⟩, step88904⟩, True.intro⟩, step88905⟩, True.intro⟩, step88906⟩, step88907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42833 : Forces 13 101 9 [1,0,6,0,0,8,4,0,0,7,3,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step42834 : Forces 13 101 9 [1,0,6,0,0,0,4,8,0,7,3,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step42835 : Forces 13 101 9 [1,0,6,0,0,0,4,0,8,7,3,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step19252 : Forces 13 101 8 [1,0,6,0,0,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step42829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42830⟩, True.intro⟩, step42831⟩, step42832⟩, step42833⟩, True.intro⟩, step42834⟩, step42835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19253 : Forces 13 101 8 [1,0,0,6,0,0,4,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

end Pure13L101
