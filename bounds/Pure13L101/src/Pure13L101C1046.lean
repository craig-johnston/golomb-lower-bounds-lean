import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7052 : Forces 13 101 7 [1,0,3,0,0,0,5,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step34314 : Forces 13 101 9 [1,6,3,0,0,0,5,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step34315 : Forces 13 101 9 [1,6,3,8,0,0,5,0,4,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step209191 : Forces 13 101 12 [1,6,3,0,8,0,5,0,4,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step209192 : Forces 13 101 12 [1,6,3,11,8,0,5,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step301480 : Forces 13 101 13 [1,6,3,0,8,11,5,0,4,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step301481 : Forces 13 101 13 [1,6,3,12,8,11,5,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a),(1,p 0xcb262924c941c420c),(1,p 0x19314a26420e)] ?_
  decide +kernel

theorem step301482 : Forces 13 101 13 [1,6,3,0,8,11,5,12,4,0,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step301483 : Forces 13 101 13 [1,6,3,0,8,11,5,0,4,12,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step376141 : Forces 13 101 14 [1,6,3,0,8,11,5,0,4,0,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step376142 : Forces 13 101 14 [1,6,3,13,8,11,5,0,4,0,12,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step376143 : Forces 13 101 14 [1,6,3,0,8,11,5,13,4,0,12,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0x54a5242108)] ?_
  decide +kernel

theorem step438166 : Forces 13 101 16 [1,6,3,0,8,11,5,0,4,13,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step438167 : Forces 13 101 16 [1,6,3,15,8,11,5,0,4,13,12,2] [] Required := by
  refine collision 0 4 9 11 25 ?_
  decide +kernel

theorem step438168 : Forces 13 101 16 [1,6,3,0,8,11,5,15,4,13,12,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step417499 : Forces 13 101 15 [1,6,3,0,8,11,5,0,4,13,12,2] [] Required := by
  refine splitGap ?_ step438166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376144 : Forces 13 101 14 [1,6,3,0,8,11,5,0,4,13,12,2] [] Required := by
  refine advance 10 12 ?_ step417499
  decide +kernel

theorem step301484 : Forces 13 101 13 [1,6,3,0,8,11,5,0,4,0,12,2] [] Required := by
  refine splitGap ?_ step376141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376143⟩, True.intro⟩, step376144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209193 : Forces 13 101 12 [1,6,3,0,8,11,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step301480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301482⟩, True.intro⟩, step301483⟩, step301484⟩, True.intro⟩
  decide +kernel

theorem step209194 : Forces 13 101 12 [1,6,3,0,8,0,5,11,4,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step209195 : Forces 13 101 12 [1,6,3,0,8,0,5,0,4,11,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step301485 : Forces 13 101 13 [1,6,3,0,8,0,5,0,4,0,11,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step301486 : Forces 13 101 13 [1,6,3,12,8,0,5,0,4,0,11,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417500 : Forces 13 101 15 [1,6,3,0,8,12,5,0,4,0,11,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417501 : Forces 13 101 15 [1,6,3,14,8,12,5,0,4,0,11,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step438169 : Forces 13 101 16 [1,6,3,0,8,12,5,14,4,0,11,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438170 : Forces 13 101 16 [1,6,3,15,8,12,5,14,4,0,11,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438171 : Forces 13 101 16 [1,6,3,0,8,12,5,14,4,15,11,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step417502 : Forces 13 101 15 [1,6,3,0,8,12,5,14,4,0,11,2] [] Required := by
  refine splitGap ?_ step438169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417503 : Forces 13 101 15 [1,6,3,0,8,12,5,0,4,14,11,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step376145 : Forces 13 101 14 [1,6,3,0,8,12,5,0,4,0,11,2] [] Required := by
  refine splitGap ?_ step417500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417502⟩, True.intro⟩, step417503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301487 : Forces 13 101 13 [1,6,3,0,8,12,5,0,4,0,11,2] [] Required := by
  refine advance 10 12 ?_ step376145
  decide +kernel

theorem step301488 : Forces 13 101 13 [1,6,3,0,8,0,5,12,4,0,11,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e4c831458a41852082902)] ?_
  decide +kernel

theorem step301489 : Forces 13 101 13 [1,6,3,0,8,0,5,0,4,12,11,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e44731458a41852082902),(2,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step209196 : Forces 13 101 12 [1,6,3,0,8,0,5,0,4,0,11,2] [] Required := by
  refine splitGap ?_ step301485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301486⟩, True.intro⟩, step301487⟩, True.intro⟩, step301488⟩, True.intro⟩, step301489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132851 : Forces 13 101 11 [1,6,3,0,8,0,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step209191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209192⟩, True.intro⟩, step209193⟩, True.intro⟩, step209194⟩, True.intro⟩, step209195⟩, step209196⟩, True.intro⟩
  decide +kernel

theorem step73423 : Forces 13 101 10 [1,6,3,0,8,0,5,0,4,0,0,2] [] Required := by
  refine advance 0 3 ?_ step132851
  decide +kernel

theorem step34316 : Forces 13 101 9 [1,6,3,0,8,0,5,0,4,0,0,2] [] Required := by
  refine advance 1 3 ?_ step73423
  decide +kernel

theorem step34317 : Forces 13 101 9 [1,6,3,0,0,8,5,0,4,0,0,2] [] Required := by
  refine priced 10002 [(385,p 0x65931492a520e25062278c41852082902),(865,p 0x65931492a4a0e25061e58a41842082102),(96,p 0x6593149264a0e21061e58a41842082102),(144,p 0x1954a524294a),(818,p 0xc5ac294a)] ?_
  decide +kernel

theorem step34318 : Forces 13 101 9 [1,6,3,0,0,0,5,8,4,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314914a40a51c99e58a41852082902),(1,p 0x64a52879a2108)] ?_
  decide +kernel

theorem step34319 : Forces 13 101 9 [1,6,3,0,0,0,5,0,4,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d254a41c89e68a41852082902),(833,p 0x64c5a862d254941c89e58841842082102),(417,p 0x64c5a862d254941c79e58841842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step34320 : Forces 13 101 9 [1,6,3,0,0,0,5,0,4,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step15300 : Forces 13 101 8 [1,6,3,0,0,0,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step34314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34315⟩, step34316⟩, step34317⟩, True.intro⟩, step34318⟩, True.intro⟩, step34319⟩, step34320⟩, True.intro⟩
  decide +kernel

theorem step7053 : Forces 13 101 7 [1,6,3,0,0,0,5,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15300
  decide +kernel

theorem step7054 : Forces 13 101 7 [1,0,3,6,0,0,5,0,4,0,0,2] [] Required := by
  refine priced 10003 [(152,p 0xcb2629264a41c99e39481ca3162882),(303,p 0xcb2629254941c99e314814a3162882),(606,p 0xcb2629254941c99e314814a3122082),(303,p 0xcb262924c941c89e314814a3122082),(151,p 0xcaa52924c941c796294814a3122082)] ?_
  decide +kernel

theorem step15301 : Forces 13 101 8 [1,0,3,0,6,0,5,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step73424 : Forces 13 101 10 [1,7,3,0,6,0,5,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step73425 : Forces 13 101 10 [1,7,3,9,6,0,5,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step73426 : Forces 13 101 10 [1,7,3,0,6,9,5,0,4,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x32c98a495290712830941478c41852082902),(313,p 0xcaa52924c841c2108),(1562,p 0x32a94a4884202108),(1250,p 0xc94a5084202108)] ?_
  decide +kernel

theorem step73427 : Forces 13 101 10 [1,7,3,0,6,0,5,9,4,0,0,2] [] Required := by
  refine priced 9998 [(45,p 0x32c98a48c520628e54a31478c41852082902),(319,p 0x32c98a48c520528e4c931468a41852082902),(454,p 0x32c98a48a520528e4c931468a41852082902),(318,p 0x32c98a48a520528e3c731458a41852082902),(1182,p 0xc5ac318c)] ?_
  decide +kernel

theorem step73428 : Forces 13 101 10 [1,7,3,0,6,0,5,0,4,9,0,2] [] Required := by
  refine priced 10001 [(213,p 0x3262d431692a520e4c831478c41852082902),(1276,p 0x3262d431692a4a0e44731458a41842082102),(426,p 0x62d621081e318a),(213,p 0xb5ac318c)] ?_
  decide +kernel

theorem step73429 : Forces 13 101 10 [1,7,3,0,6,0,5,0,4,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step34321 : Forces 13 101 9 [1,7,3,0,6,0,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step73424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73425⟩, True.intro⟩, step73426⟩, True.intro⟩, step73427⟩, True.intro⟩, step73428⟩, step73429⟩, True.intro⟩
  decide +kernel

theorem step15302 : Forces 13 101 8 [1,7,3,0,6,0,5,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step34321
  decide +kernel

theorem step15303 : Forces 13 101 8 [1,0,3,7,6,0,5,0,4,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step15304 : Forces 13 101 8 [1,0,3,0,6,7,5,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15305 : Forces 13 101 8 [1,0,3,0,6,0,5,7,4,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step15306 : Forces 13 101 8 [1,0,3,0,6,0,5,0,4,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step34322 : Forces 13 101 9 [1,0,3,0,6,0,5,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step34323 : Forces 13 101 9 [1,8,3,0,6,0,5,0,4,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34324 : Forces 13 101 9 [1,0,3,8,6,0,5,0,4,0,7,2] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e4c831439881cc3162882),(263,p 0xc98a493250726398a18c4122082),(263,p 0x64c52499283911cc5122082),(790,p 0x64b52499283911cc5122082)] ?_
  decide +kernel

theorem step132852 : Forces 13 101 11 [1,0,3,0,6,8,5,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132853 : Forces 13 101 11 [1,10,3,0,6,8,5,0,4,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step132854 : Forces 13 101 11 [1,0,3,10,6,8,5,0,4,0,7,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step132855 : Forces 13 101 11 [1,0,3,0,6,8,5,10,4,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step132856 : Forces 13 101 11 [1,0,3,0,6,8,5,0,4,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step73430 : Forces 13 101 10 [1,0,3,0,6,8,5,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step132852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132853⟩, True.intro⟩, step132854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132855⟩, True.intro⟩, step132856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34325 : Forces 13 101 9 [1,0,3,0,6,8,5,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step73430
  decide +kernel

theorem step34326 : Forces 13 101 9 [1,0,3,0,6,0,5,8,4,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628d1883162882),(1,p 0x19314918a40a51c990628d1883162882),(1,p 0x18c60e1882)] ?_
  decide +kernel

theorem step34327 : Forces 13 101 9 [1,0,3,0,6,0,5,0,4,8,7,2] [] Required := by
  refine priced 10000 [(208,p 0x64a41c78e628d1883162882),(417,p 0x54941c78e628d14830e1882),(833,p 0x54941c78e628b14830e1882),(417,p 0x4c841c78e628b14830e1882),(417,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step15307 : Forces 13 101 8 [1,0,3,0,6,0,5,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step34322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34323⟩, True.intro⟩, step34324⟩, True.intro⟩, step34325⟩, True.intro⟩, step34326⟩, True.intro⟩, step34327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7055 : Forces 13 101 7 [1,0,3,0,6,0,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step15301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15302⟩, True.intro⟩, step15303⟩, True.intro⟩, step15304⟩, True.intro⟩, step15305⟩, True.intro⟩, step15306⟩, step15307⟩, True.intro⟩
  decide +kernel

theorem step15308 : Forces 13 101 8 [1,0,3,0,0,6,5,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step15309 : Forces 13 101 8 [1,7,3,0,0,6,5,0,4,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step15310 : Forces 13 101 8 [1,0,3,7,0,6,5,0,4,0,0,2] [] Required := by
  refine priced 10002 [(502,p 0x65931492a4a0e25061e39481ca3122082),(114,p 0x32c98a493250712830f18a4122082),(937,p 0x32c98a493250710830f18a4122082),(114,p 0x3252944c941c420c18a5122082),(68,p 0x19294a26420e),(114,p 0x316b26420e),(46,p 0x62d6)] ?_
  decide +kernel

theorem step15311 : Forces 13 101 8 [1,0,3,0,7,6,5,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15312 : Forces 13 101 8 [1,0,3,0,0,6,5,7,4,0,0,2] [] Required := by
  refine collision 5 7 7 9 11 ?_
  decide +kernel

theorem step15313 : Forces 13 101 8 [1,0,3,0,0,6,5,0,4,7,0,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step34328 : Forces 13 101 9 [1,0,3,0,0,6,5,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step34329 : Forces 13 101 9 [1,8,3,0,0,6,5,0,4,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34330 : Forces 13 101 9 [1,0,3,8,0,6,5,0,4,0,7,2] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step132857 : Forces 13 101 11 [1,0,3,0,8,6,5,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132858 : Forces 13 101 11 [1,10,3,0,8,6,5,0,4,0,7,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step132859 : Forces 13 101 11 [1,0,3,10,8,6,5,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132860 : Forces 13 101 11 [1,0,3,0,8,6,5,10,4,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step132861 : Forces 13 101 11 [1,0,3,0,8,6,5,0,4,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step73431 : Forces 13 101 10 [1,0,3,0,8,6,5,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step132857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132858⟩, True.intro⟩, step132859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132860⟩, True.intro⟩, step132861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34331 : Forces 13 101 9 [1,0,3,0,8,6,5,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step73431
  decide +kernel

theorem step34332 : Forces 13 101 9 [1,0,3,0,0,6,5,8,4,0,7,2] [] Required := by
  refine priced 10002 [(658,p 0xc98a48c520628e4cf1883162882),(263,p 0x64c5245a903cb1483122082),(395,p 0x2c910830e1882),(395,p 0xb10840e1882)] ?_
  decide +kernel

theorem step34333 : Forces 13 101 9 [1,0,3,0,0,6,5,0,4,8,7,2] [] Required := by
  refine priced 10000 [(417,p 0x64a41c4a0c44f1c83122082),(416,p 0x54941c420c3cd1883122082),(417,p 0x44841c420c3c910830e1882),(833,p 0x22420e34910830e1882)] ?_
  decide +kernel

theorem step15314 : Forces 13 101 8 [1,0,3,0,0,6,5,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step34328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34329⟩, True.intro⟩, step34330⟩, step34331⟩, True.intro⟩, True.intro⟩, step34332⟩, True.intro⟩, step34333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7056 : Forces 13 101 7 [1,0,3,0,0,6,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step15308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15309⟩, True.intro⟩, step15310⟩, step15311⟩, True.intro⟩, True.intro⟩, step15312⟩, True.intro⟩, step15313⟩, step15314⟩, True.intro⟩
  decide +kernel

theorem step7057 : Forces 13 101 7 [1,0,3,0,0,0,5,6,4,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step7058 : Forces 13 101 7 [1,0,3,0,0,0,5,0,4,6,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step15315 : Forces 13 101 8 [1,0,3,0,0,0,5,0,4,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step15316 : Forces 13 101 8 [1,7,3,0,0,0,5,0,4,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15317 : Forces 13 101 8 [1,0,3,7,0,0,5,0,4,0,6,2] [] Required := by
  refine priced 10002 [(231,p 0x32629264941c99e394818a3162882),(77,p 0x32629264941c99e314818a3162882),(230,p 0x3262925c941c99e314818a3162882),(308,p 0x32629254941c99e314814a3122082),(231,p 0x3262924c941c99e314814a3122082),(308,p 0x3262924c941c89a314814a3122082),(153,p 0x12840d14a50e1882)] ?_
  decide +kernel

theorem step73432 : Forces 13 101 10 [1,0,3,0,7,0,5,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209197 : Forces 13 101 12 [1,9,3,0,7,0,5,0,4,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209198 : Forces 13 101 12 [1,9,3,11,7,0,5,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417504 : Forces 13 101 15 [1,9,3,0,7,11,5,0,4,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417505 : Forces 13 101 15 [1,9,3,14,7,11,5,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step417506 : Forces 13 101 15 [1,9,3,0,7,11,5,14,4,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step417507 : Forces 13 101 15 [1,9,3,0,7,11,5,0,4,14,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step376146 : Forces 13 101 14 [1,9,3,0,7,11,5,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step417504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417506⟩, True.intro⟩, step417507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301490 : Forces 13 101 13 [1,9,3,0,7,11,5,0,4,0,6,2] [] Required := by
  refine advance 0 3 ?_ step376146
  decide +kernel

theorem step209199 : Forces 13 101 12 [1,9,3,0,7,11,5,0,4,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301490
  decide +kernel

theorem step417508 : Forces 13 101 15 [1,9,3,0,7,0,5,11,4,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417509 : Forces 13 101 15 [1,9,3,14,7,0,5,11,4,0,6,2] [] Required := by
  refine priced 10003 [(952,p 0x64c52452904c83143188),(477,p 0x326292294822398a)] ?_
  decide +kernel

theorem step449818 : Forces 13 101 18 [1,9,3,0,7,14,5,11,4,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449819 : Forces 13 101 18 [1,9,3,17,7,14,5,11,4,0,6,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step449820 : Forces 13 101 18 [1,9,3,0,7,14,5,11,4,17,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step446441 : Forces 13 101 17 [1,9,3,0,7,14,5,11,4,0,6,2] [] Required := by
  refine splitGap ?_ step449818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438172 : Forces 13 101 16 [1,9,3,0,7,14,5,11,4,0,6,2] [] Required := by
  refine advance 6 8 ?_ step446441
  decide +kernel

theorem step417510 : Forces 13 101 15 [1,9,3,0,7,14,5,11,4,0,6,2] [] Required := by
  refine advance 7 9 ?_ step438172
  decide +kernel

theorem step417511 : Forces 13 101 15 [1,9,3,0,7,0,5,11,4,14,6,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step376147 : Forces 13 101 14 [1,9,3,0,7,0,5,11,4,0,6,2] [] Required := by
  refine splitGap ?_ step417508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417509⟩, True.intro⟩, step417510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301491 : Forces 13 101 13 [1,9,3,0,7,0,5,11,4,0,6,2] [] Required := by
  refine advance 0 3 ?_ step376147
  decide +kernel

theorem step209200 : Forces 13 101 12 [1,9,3,0,7,0,5,11,4,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301491
  decide +kernel

theorem step209201 : Forces 13 101 12 [1,9,3,0,7,0,5,0,4,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step132862 : Forces 13 101 11 [1,9,3,0,7,0,5,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step209197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209198⟩, True.intro⟩, step209199⟩, True.intro⟩, step209200⟩, True.intro⟩, step209201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73433 : Forces 13 101 10 [1,9,3,0,7,0,5,0,4,0,6,2] [] Required := by
  refine advance 0 2 ?_ step132862
  decide +kernel

theorem step73434 : Forces 13 101 10 [1,0,3,9,7,0,5,0,4,0,6,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step132863 : Forces 13 101 11 [1,0,3,0,7,9,5,0,4,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132864 : Forces 13 101 11 [1,10,3,0,7,9,5,0,4,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step132865 : Forces 13 101 11 [1,0,3,10,7,9,5,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132866 : Forces 13 101 11 [1,0,3,0,7,9,5,10,4,0,6,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step132867 : Forces 13 101 11 [1,0,3,0,7,9,5,0,4,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step73435 : Forces 13 101 10 [1,0,3,0,7,9,5,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step132863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132864⟩, True.intro⟩, step132865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132866⟩, True.intro⟩, step132867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73436 : Forces 13 101 10 [1,0,3,0,7,0,5,9,4,0,6,2] [] Required := by
  refine priced 10000 [(55,p 0x19314918a40c51ca9262932483224082),(769,p 0x19314918a40c51c992628f1883162882),(55,p 0xa52888e628b1483122082),(1374,p 0xa1082)] ?_
  decide +kernel

theorem step73437 : Forces 13 101 10 [1,0,3,0,7,0,5,0,4,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34334 : Forces 13 101 9 [1,0,3,0,7,0,5,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step73432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73433⟩, True.intro⟩, step73434⟩, True.intro⟩, step73435⟩, True.intro⟩, step73436⟩, True.intro⟩, step73437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15318 : Forces 13 101 8 [1,0,3,0,7,0,5,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34334
  decide +kernel

theorem step73438 : Forces 13 101 10 [1,0,3,0,0,7,5,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step73439 : Forces 13 101 10 [1,9,3,0,0,7,5,0,4,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73440 : Forces 13 101 10 [1,0,3,9,0,7,5,0,4,0,6,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step132868 : Forces 13 101 11 [1,0,3,0,9,7,5,0,4,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step438173 : Forces 13 101 16 [1,10,3,0,9,7,5,0,4,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438174 : Forces 13 101 16 [1,10,3,15,9,7,5,0,4,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step449821 : Forces 13 101 18 [1,10,3,0,9,7,5,15,4,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449822 : Forces 13 101 18 [1,10,3,17,9,7,5,15,4,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step449823 : Forces 13 101 18 [1,10,3,0,9,7,5,15,4,17,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step446442 : Forces 13 101 17 [1,10,3,0,9,7,5,15,4,0,6,2] [] Required := by
  refine splitGap ?_ step449821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438175 : Forces 13 101 16 [1,10,3,0,9,7,5,15,4,0,6,2] [] Required := by
  refine advance 4 6 ?_ step446442
  decide +kernel

theorem step438176 : Forces 13 101 16 [1,10,3,0,9,7,5,0,4,15,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step417512 : Forces 13 101 15 [1,10,3,0,9,7,5,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step438173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438175⟩, True.intro⟩, step438176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376148 : Forces 13 101 14 [1,10,3,0,9,7,5,0,4,0,6,2] [] Required := by
  refine advance 0 3 ?_ step417512
  decide +kernel

theorem step301492 : Forces 13 101 13 [1,10,3,0,9,7,5,0,4,0,6,2] [] Required := by
  refine advance 1 3 ?_ step376148
  decide +kernel

theorem step209202 : Forces 13 101 12 [1,10,3,0,9,7,5,0,4,0,6,2] [] Required := by
  refine advance 5 7 ?_ step301492
  decide +kernel

theorem step132869 : Forces 13 101 11 [1,10,3,0,9,7,5,0,4,0,6,2] [] Required := by
  refine advance 0 2 ?_ step209202
  decide +kernel

theorem step132870 : Forces 13 101 11 [1,0,3,10,9,7,5,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132871 : Forces 13 101 11 [1,0,3,0,9,7,5,10,4,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d1883122082)] ?_
  decide +kernel

theorem step132872 : Forces 13 101 11 [1,0,3,0,9,7,5,0,4,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step73441 : Forces 13 101 10 [1,0,3,0,9,7,5,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step132868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132869⟩, True.intro⟩, step132870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132871⟩, True.intro⟩, step132872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73442 : Forces 13 101 10 [1,0,3,0,0,7,5,9,4,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x64c524529044d1883122082),(476,p 0x3262923cd1083122082),(477,p 0x3252923c910830e1882),(238,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73443 : Forces 13 101 10 [1,0,3,0,0,7,5,0,4,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step34335 : Forces 13 101 9 [1,0,3,0,0,7,5,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step73438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73439⟩, True.intro⟩, step73440⟩, step73441⟩, True.intro⟩, True.intro⟩, step73442⟩, True.intro⟩, step73443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15319 : Forces 13 101 8 [1,0,3,0,0,7,5,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34335
  decide +kernel

theorem step15320 : Forces 13 101 8 [1,0,3,0,0,0,5,7,4,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x326292314818a3934cf1483162882),(166,p 0x326292314818a3934cf1483122082),(334,p 0x112c910830e1882),(333,p 0x3cb10840e1882),(500,p 0xb10840a1082)] ?_
  decide +kernel

theorem step15321 : Forces 13 101 8 [1,0,3,0,0,0,5,0,4,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step7059 : Forces 13 101 7 [1,0,3,0,0,0,5,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step15315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15316⟩, True.intro⟩, step15317⟩, step15318⟩, step15319⟩, True.intro⟩, step15320⟩, True.intro⟩, step15321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2838 : Forces 13 101 6 [1,0,3,0,0,0,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7053⟩, True.intro⟩, step7054⟩, step7055⟩, step7056⟩, True.intro⟩, step7057⟩, True.intro⟩, step7058⟩, step7059⟩, True.intro⟩
  decide +kernel

theorem step2839 : Forces 13 101 6 [1,0,3,0,0,0,0,5,4,0,0,2] [] Required := by
  refine priced 10004 [(902,p 0x1964c524629055344d1883162882),(82,p 0x1964c52462904d344b1483122082),(82,p 0xcae52924d134910830e1882),(164,p 0x62d644f2c910830e1882),(163,p 0x62d63cd14a50e1882),(164,p 0x18b58f18c60e1882)] ?_
  decide +kernel

theorem step2840 : Forces 13 101 6 [1,0,3,0,0,0,0,0,4,5,0,2] [] Required := by
  refine priced 10003 [(179,p 0x19316a18b49955544f18831a3082),(178,p 0x19316a18b4955533cd1883162882),(536,p 0x19316a18b4954d13cb1483122082),(536,p 0x19316a18b4954cf3cb14830e1882),(178,p 0xc98b5133cf34910830e1882),(179,p 0x62d644f3cd10840e1882)] ?_
  decide +kernel

theorem step7060 : Forces 13 101 7 [1,0,3,0,0,0,0,0,4,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step7061 : Forces 13 101 7 [1,6,3,0,0,0,0,0,4,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7062 : Forces 13 101 7 [1,0,3,6,0,0,0,0,4,0,5,2] [] Required := by
  refine priced 10000 [(227,p 0x64c524cae9a241481ca3162882),(228,p 0x64c5249a689e314814a3122082),(681,p 0x64c5249a689a314814a3122082),(228,p 0x64b5249a689a314814a3122082),(227,p 0x64a5249a289a314814a3122082),(227,p 0x89e318c)] ?_
  decide +kernel

end Pure13L101
