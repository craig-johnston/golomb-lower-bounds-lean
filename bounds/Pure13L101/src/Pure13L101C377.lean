import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27211 : Forces 13 101 9 [1,4,0,0,0,7,2,0,6,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step27212 : Forces 13 101 9 [1,4,8,0,0,7,2,0,6,0,0,3] [] Required := by
  refine priced 40 [(2,p 0x65931492a520e25062278a41852082902),(1,p 0x6593149264a0e25061e58841842082102),(1,p 0x6592d49264a0e25061e58841842082102),(1,p 0x6592d49264a0e21061e58841842082102),(1,p 0x6592949264a0e21061e58841842082102),(4,p 0x64a528294a)] ?_
  decide +kernel

theorem step27213 : Forces 13 101 9 [1,4,0,8,0,7,2,0,6,0,0,3] [] Required := by
  refine priced 9997 [(270,p 0x6593149325a0e29062641483c618830c2),(271,p 0x65931492a4a0e25061e394824418820c2),(810,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step27214 : Forces 13 101 9 [1,4,0,0,8,7,2,0,6,0,0,3] [] Required := by
  refine priced 10007 [(556,p 0x659314932620e29061282913c718838c2),(555,p 0x195ca52489083891c318818c2),(1111,p 0x2e5294),(1667,p 0x5ad6)] ?_
  decide +kernel

theorem step27215 : Forces 13 101 9 [1,4,0,0,0,7,2,8,6,0,0,3] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step27216 : Forces 13 101 9 [1,4,0,0,0,7,2,0,6,8,0,3] [] Required := by
  refine priced 10000 [(870,p 0x64c5a862d254a41c4a0c3cf2c418820c2),(434,p 0x64c5a862d24c941c420c3cd24418820c2),(435,p 0x19316a22420e3c91c318818c2),(435,p 0xb5ac294a)] ?_
  decide +kernel

theorem step111346 : Forces 13 101 11 [1,4,0,0,0,7,2,0,6,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step266628 : Forces 13 101 13 [1,4,10,0,0,7,2,0,6,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step266629 : Forces 13 101 13 [1,4,10,12,0,7,2,0,6,0,8,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step356368 : Forces 13 101 14 [1,4,10,0,12,7,2,0,6,0,8,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step356369 : Forces 13 101 14 [1,4,10,13,12,7,2,0,6,0,8,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step356370 : Forces 13 101 14 [1,4,10,0,12,7,2,13,6,0,8,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step356371 : Forces 13 101 14 [1,4,10,0,12,7,2,0,6,13,8,3] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step266630 : Forces 13 101 13 [1,4,10,0,12,7,2,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step356368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356370⟩, True.intro⟩, step356371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266631 : Forces 13 101 13 [1,4,10,0,0,7,2,12,6,0,8,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step266632 : Forces 13 101 13 [1,4,10,0,0,7,2,0,6,12,8,3] [] Required := by
  refine priced 10001 [(833,p 0x264a0e21061e68841842082102),(834,p 0x264a0e21061e58841842082102),(833,p 0x1121071e2108)] ?_
  decide +kernel

theorem step178664 : Forces 13 101 12 [1,4,10,0,0,7,2,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step266628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266629⟩, step266630⟩, True.intro⟩, True.intro⟩, step266631⟩, True.intro⟩, step266632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111347 : Forces 13 101 11 [1,4,10,0,0,7,2,0,6,0,8,3] [] Required := by
  refine advance 10 12 ?_ step178664
  decide +kernel

theorem step111348 : Forces 13 101 11 [1,4,0,10,0,7,2,0,6,0,8,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step266633 : Forces 13 101 13 [1,4,0,0,10,7,2,0,6,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step266634 : Forces 13 101 13 [1,4,12,0,10,7,2,0,6,0,8,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step266635 : Forces 13 101 13 [1,4,0,12,10,7,2,0,6,0,8,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a24418820c2),(834,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step266636 : Forces 13 101 13 [1,4,0,0,10,7,2,12,6,0,8,3] [] Required := by
  refine priced 9999 [(238,p 0x64c5246290314718a3133c718838c2),(714,p 0x19314914a40f24418820c2),(715,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step356372 : Forces 13 101 14 [1,4,0,0,10,7,2,0,6,12,8,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step356373 : Forces 13 101 14 [1,4,13,0,10,7,2,0,6,12,8,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step356374 : Forces 13 101 14 [1,4,0,13,10,7,2,0,6,12,8,3] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step356375 : Forces 13 101 14 [1,4,0,0,10,7,2,13,6,12,8,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step266637 : Forces 13 101 13 [1,4,0,0,10,7,2,0,6,12,8,3] [] Required := by
  refine splitGap ?_ step356372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356373⟩, step356374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178665 : Forces 13 101 12 [1,4,0,0,10,7,2,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step266633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266634⟩, step266635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266636⟩, True.intro⟩, step266637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111349 : Forces 13 101 11 [1,4,0,0,10,7,2,0,6,0,8,3] [] Required := by
  refine advance 10 12 ?_ step178665
  decide +kernel

theorem step111350 : Forces 13 101 11 [1,4,0,0,0,7,2,10,6,0,8,3] [] Required := by
  refine priced 10 [(1,p 0x325a923cb24418820c2),(1,p 0x325a923cb24318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step111351 : Forces 13 101 11 [1,4,0,0,0,7,2,0,6,10,8,3] [] Required := by
  refine priced 10002 [(357,p 0x54a41c4a0c3cf24418820c2),(1072,p 0x4c941c420c3cd24418820c2),(357,p 0x4c941c420c3cb24318818c2),(1071,p 0x294a)] ?_
  decide +kernel

theorem step58945 : Forces 13 101 10 [1,4,0,0,0,7,2,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step111346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111347⟩, step111348⟩, step111349⟩, True.intro⟩, True.intro⟩, step111350⟩, True.intro⟩, step111351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27217 : Forces 13 101 9 [1,4,0,0,0,7,2,0,6,0,8,3] [] Required := by
  refine advance 5 7 ?_ step58945
  decide +kernel

theorem step12435 : Forces 13 101 8 [1,4,0,0,0,7,2,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step27211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27212⟩, step27213⟩, step27214⟩, True.intro⟩, True.intro⟩, step27215⟩, True.intro⟩, step27216⟩, step27217⟩, True.intro⟩
  decide +kernel

theorem step12436 : Forces 13 101 8 [1,4,0,0,0,0,2,7,6,0,0,3] [] Required := by
  refine priced 10003 [(194,p 0xcb26292314818a3954d13c518828c2),(583,p 0xcb26292314818a3934cf2c518828c2),(485,p 0xc94a5112c91c318818c2),(388,p 0x62d62c91c318818c2)] ?_
  decide +kernel

theorem step27218 : Forces 13 101 9 [1,4,0,0,0,0,2,0,6,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27219 : Forces 13 101 9 [1,4,8,0,0,0,2,0,6,7,0,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step27220 : Forces 13 101 9 [1,4,0,8,0,0,2,0,6,7,0,3] [] Required := by
  refine priced 10003 [(476,p 0x64c5a862d254a41c89e39482c518828c2),(953,p 0x64c5a862d254a41c89e394824418820c2)] ?_
  decide +kernel

theorem step27221 : Forces 13 101 9 [1,4,0,0,8,0,2,0,6,7,0,3] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d254a41c990628f2c518828c2),(416,p 0x64c5a862d254a41c88e628f2c418820c2),(834,p 0x64c5a862d24c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step27222 : Forces 13 101 9 [1,4,0,0,0,8,2,0,6,7,0,3] [] Required := by
  refine priced 10000 [(870,p 0x64c5a862d254a41c4a0c3cf2c418820c2),(434,p 0x64c5a862d24c941c420c3cd24418820c2),(435,p 0x19316a22420e3c91c318818c2),(435,p 0xb5ac294a)] ?_
  decide +kernel

theorem step27223 : Forces 13 101 9 [1,4,0,0,0,0,2,8,6,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step27224 : Forces 13 101 9 [1,4,0,0,0,0,2,0,6,7,8,3] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step12437 : Forces 13 101 8 [1,4,0,0,0,0,2,0,6,7,0,3] [] Required := by
  refine splitGap ?_ step27218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27219⟩, step27220⟩, step27221⟩, step27222⟩, True.intro⟩, step27223⟩, True.intro⟩, True.intro⟩, step27224⟩, True.intro⟩
  decide +kernel

theorem step27225 : Forces 13 101 9 [1,4,0,0,0,0,2,0,6,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step58946 : Forces 13 101 10 [1,4,8,0,0,0,2,0,6,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step58947 : Forces 13 101 10 [1,4,8,9,0,0,2,0,6,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step178666 : Forces 13 101 12 [1,4,8,0,9,0,2,0,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178667 : Forces 13 101 12 [1,4,8,11,9,0,2,0,6,0,7,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step178668 : Forces 13 101 12 [1,4,8,0,9,11,2,0,6,0,7,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step178669 : Forces 13 101 12 [1,4,8,0,9,0,2,11,6,0,7,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step178670 : Forces 13 101 12 [1,4,8,0,9,0,2,0,6,11,7,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111352 : Forces 13 101 11 [1,4,8,0,9,0,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step178666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178667⟩, True.intro⟩, step178668⟩, True.intro⟩, step178669⟩, True.intro⟩, step178670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58948 : Forces 13 101 10 [1,4,8,0,9,0,2,0,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111352
  decide +kernel

theorem step58949 : Forces 13 101 10 [1,4,8,0,0,9,2,0,6,0,7,3] [] Required := by
  refine priced 10002 [(1429,p 0x192d49264a0e21061e58841842082102),(1428,p 0x14a51121071a2108),(1429,p 0x294a162108)] ?_
  decide +kernel

theorem step58950 : Forces 13 101 10 [1,4,8,0,0,0,2,9,6,0,7,3] [] Required := by
  refine priced 2 [(1,p 0xa5287962108),(1,p 0x294a162108)] ?_
  decide +kernel

theorem step58951 : Forces 13 101 10 [1,4,8,0,0,0,2,0,6,9,7,3] [] Required := by
  refine priced 10001 [(1429,p 0x4c941c89e58841842082102),(1428,p 0x44841c7962108)] ?_
  decide +kernel

theorem step27226 : Forces 13 101 9 [1,4,8,0,0,0,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step58946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58947⟩, step58948⟩, step58949⟩, True.intro⟩, step58950⟩, True.intro⟩, step58951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58952 : Forces 13 101 10 [1,4,0,8,0,0,2,0,6,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step58953 : Forces 13 101 10 [1,4,9,8,0,0,2,0,6,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step178671 : Forces 13 101 12 [1,4,0,8,9,0,2,0,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178672 : Forces 13 101 12 [1,4,11,8,9,0,2,0,6,0,7,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step266638 : Forces 13 101 13 [1,4,0,8,9,11,2,0,6,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266639 : Forces 13 101 13 [1,4,12,8,9,11,2,0,6,0,7,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step266640 : Forces 13 101 13 [1,4,0,8,9,11,2,12,6,0,7,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step266641 : Forces 13 101 13 [1,4,0,8,9,11,2,0,6,12,7,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step178673 : Forces 13 101 12 [1,4,0,8,9,11,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step266638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266640⟩, True.intro⟩, step266641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178674 : Forces 13 101 12 [1,4,0,8,9,0,2,11,6,0,7,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step178675 : Forces 13 101 12 [1,4,0,8,9,0,2,0,6,11,7,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step111353 : Forces 13 101 11 [1,4,0,8,9,0,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step178671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178672⟩, True.intro⟩, True.intro⟩, step178673⟩, True.intro⟩, step178674⟩, True.intro⟩, step178675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58954 : Forces 13 101 10 [1,4,0,8,9,0,2,0,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111353
  decide +kernel

theorem step58955 : Forces 13 101 10 [1,4,0,8,0,9,2,0,6,0,7,3] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step58956 : Forces 13 101 10 [1,4,0,8,0,0,2,9,6,0,7,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c9a641482c518828c2),(1,p 0x294a1e294a24318818c2)] ?_
  decide +kernel

theorem step58957 : Forces 13 101 10 [1,4,0,8,0,0,2,0,6,9,7,3] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step27227 : Forces 13 101 9 [1,4,0,8,0,0,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step58952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58953⟩, True.intro⟩, step58954⟩, step58955⟩, True.intro⟩, step58956⟩, True.intro⟩, step58957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58958 : Forces 13 101 10 [1,4,0,0,8,0,2,0,6,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178676 : Forces 13 101 12 [1,4,9,0,8,0,2,0,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178677 : Forces 13 101 12 [1,4,9,11,8,0,2,0,6,0,7,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step178678 : Forces 13 101 12 [1,4,9,0,8,11,2,0,6,0,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step178679 : Forces 13 101 12 [1,4,9,0,8,0,2,11,6,0,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step178680 : Forces 13 101 12 [1,4,9,0,8,0,2,0,6,11,7,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111354 : Forces 13 101 11 [1,4,9,0,8,0,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step178676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178677⟩, True.intro⟩, step178678⟩, True.intro⟩, step178679⟩, True.intro⟩, step178680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58959 : Forces 13 101 10 [1,4,9,0,8,0,2,0,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111354
  decide +kernel

theorem step178681 : Forces 13 101 12 [1,4,0,9,8,0,2,0,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178682 : Forces 13 101 12 [1,4,11,9,8,0,2,0,6,0,7,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step266642 : Forces 13 101 13 [1,4,0,9,8,11,2,0,6,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266643 : Forces 13 101 13 [1,4,12,9,8,11,2,0,6,0,7,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step266644 : Forces 13 101 13 [1,4,0,9,8,11,2,12,6,0,7,3] [] Required := by
  refine priced 9999 [(385,p 0x19314918a40c51c5a8c3c718838c2),(384,p 0xc98a48c520628e3c518828c2)] ?_
  decide +kernel

theorem step266645 : Forces 13 101 13 [1,4,0,9,8,11,2,0,6,12,7,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step178683 : Forces 13 101 12 [1,4,0,9,8,11,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step266642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266644⟩, True.intro⟩, step266645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178684 : Forces 13 101 12 [1,4,0,9,8,0,2,11,6,0,7,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step178685 : Forces 13 101 12 [1,4,0,9,8,0,2,0,6,11,7,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step111355 : Forces 13 101 11 [1,4,0,9,8,0,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step178681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178682⟩, True.intro⟩, True.intro⟩, step178683⟩, True.intro⟩, step178684⟩, True.intro⟩, step178685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58960 : Forces 13 101 10 [1,4,0,9,8,0,2,0,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111355
  decide +kernel

theorem step266646 : Forces 13 101 13 [1,4,0,0,8,9,2,0,6,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step266647 : Forces 13 101 13 [1,4,12,0,8,9,2,0,6,0,7,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step356376 : Forces 13 101 14 [1,4,0,12,8,9,2,0,6,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356377 : Forces 13 101 14 [1,4,13,12,8,9,2,0,6,0,7,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step356378 : Forces 13 101 14 [1,4,0,12,8,9,2,13,6,0,7,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step356379 : Forces 13 101 14 [1,4,0,12,8,9,2,0,6,13,7,3] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step266648 : Forces 13 101 13 [1,4,0,12,8,9,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step356376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356378⟩, True.intro⟩, step356379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266649 : Forces 13 101 13 [1,4,0,0,8,9,2,12,6,0,7,3] [] Required := by
  refine priced 9999 [(238,p 0x64c5246290314718a3133c718838c2),(714,p 0x19314914a40f24418820c2),(715,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step266650 : Forces 13 101 13 [1,4,0,0,8,9,2,0,6,12,7,3] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step178686 : Forces 13 101 12 [1,4,0,0,8,9,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step266646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266647⟩, step266648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266649⟩, True.intro⟩, step266650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111356 : Forces 13 101 11 [1,4,0,0,8,9,2,0,6,0,7,3] [] Required := by
  refine advance 5 7 ?_ step178686
  decide +kernel

theorem step58961 : Forces 13 101 10 [1,4,0,0,8,9,2,0,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111356
  decide +kernel

theorem step58962 : Forces 13 101 10 [1,4,0,0,8,0,2,9,6,0,7,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40c51c992628f2c518828c2),(1,p 0x19314914a40a51c992628f2c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step58963 : Forces 13 101 10 [1,4,0,0,8,0,2,0,6,9,7,3] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step27228 : Forces 13 101 9 [1,4,0,0,8,0,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step58958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58959⟩, step58960⟩, True.intro⟩, step58961⟩, True.intro⟩, step58962⟩, True.intro⟩, step58963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27229 : Forces 13 101 9 [1,4,0,0,0,8,2,0,6,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step27230 : Forces 13 101 9 [1,4,0,0,0,0,2,8,6,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step27231 : Forces 13 101 9 [1,4,0,0,0,0,2,0,6,8,7,3] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step12438 : Forces 13 101 8 [1,4,0,0,0,0,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step27225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27226⟩, step27227⟩, step27228⟩, step27229⟩, True.intro⟩, step27230⟩, True.intro⟩, step27231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12439 : Forces 13 101 8 [1,4,0,0,0,0,2,0,0,6,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27232 : Forces 13 101 9 [1,4,7,0,0,0,2,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step27233 : Forces 13 101 9 [1,4,7,8,0,0,2,0,0,6,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step58964 : Forces 13 101 10 [1,4,7,0,8,0,2,0,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step58965 : Forces 13 101 10 [1,4,7,9,8,0,2,0,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step58966 : Forces 13 101 10 [1,4,7,0,8,9,2,0,0,6,0,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step58967 : Forces 13 101 10 [1,4,7,0,8,0,2,9,0,6,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step58968 : Forces 13 101 10 [1,4,7,0,8,0,2,0,9,6,0,3] [] Required := by
  refine priced 10003 [(488,p 0x3262d431692a520e44731478a41852082902),(732,p 0x3262d431692a520e44731458a41842082102),(487,p 0x19316a22420e3c73142108),(244,p 0x192d6a22420e3c73142108)] ?_
  decide +kernel

theorem step58969 : Forces 13 101 10 [1,4,7,0,8,0,2,0,0,6,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step27234 : Forces 13 101 9 [1,4,7,0,8,0,2,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step58964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58965⟩, True.intro⟩, step58966⟩, True.intro⟩, step58967⟩, step58968⟩, True.intro⟩, step58969⟩, True.intro⟩
  decide +kernel

theorem step27235 : Forces 13 101 9 [1,4,7,0,0,8,2,0,0,6,0,3] [] Required := by
  refine priced 10001 [(408,p 0x64c5a8caa520e25062278a41852082902),(1021,p 0x64c5a8ba64a0e21061e58841842082102),(204,p 0xc98b51544841c7922106),(408,p 0x3262d455121071e2108)] ?_
  decide +kernel

theorem step27236 : Forces 13 101 9 [1,4,7,0,0,0,2,8,0,6,0,3] [] Required := by
  refine priced 10000 [(694,p 0x64c5a8b94940a49c8a258a41852082902),(695,p 0x64c5a8a94940a49c8a258841842082102),(833,p 0xc98b5094a47962108),(139,p 0x325ad42529162108)] ?_
  decide +kernel

theorem step27237 : Forces 13 101 9 [1,4,7,0,0,0,2,0,8,6,0,3] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a862d254a41c89e58a41842082102),(1428,p 0xb5ac7962108)] ?_
  decide +kernel

theorem step27238 : Forces 13 101 9 [1,4,7,0,0,0,2,0,0,6,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step12440 : Forces 13 101 8 [1,4,7,0,0,0,2,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step27232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27233⟩, step27234⟩, step27235⟩, True.intro⟩, step27236⟩, step27237⟩, True.intro⟩, step27238⟩, True.intro⟩
  decide +kernel

theorem step27239 : Forces 13 101 9 [1,4,0,7,0,0,2,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step27240 : Forces 13 101 9 [1,4,8,7,0,0,2,0,0,6,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step27241 : Forces 13 101 9 [1,4,0,7,8,0,2,0,0,6,0,3] [] Required := by
  refine priced 25 [(1,p 0x64c5a8caa520e4c831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step58970 : Forces 13 101 10 [1,4,0,7,0,8,2,0,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step58971 : Forces 13 101 10 [1,4,9,7,0,8,2,0,0,6,0,3] [] Required := by
  refine priced 10001 [(345,p 0x3262d465529071283111ca40c51852882942),(172,p 0x64c5a8ca64a0e21061e3148),(690,p 0x64c5a8ba64a0e21061e2948),(862,p 0x19316a2a8908388418394a)] ?_
  decide +kernel

theorem step58972 : Forces 13 101 10 [1,4,0,7,9,8,2,0,0,6,0,3] [] Required := by
  refine priced 10004 [(286,p 0x3262d4659310718830a41442083c718838c2),(571,p 0x19316a329928388418420a2c418820c2),(572,p 0x64c5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step58973 : Forces 13 101 10 [1,4,0,7,0,8,2,9,0,6,0,3] [] Required := by
  refine priced 9999 [(227,p 0x3262d464c4a0624e2d262641483c718838c2),(455,p 0x3262d464a4a0524e25262239482c418820c2),(568,p 0x19316a2a4a5025271e294824418820c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step58974 : Forces 13 101 10 [1,4,0,7,0,8,2,0,9,6,0,3] [] Required := by
  refine priced 10002 [(1111,p 0x3262d431692a4a0e25061e394824418820c2),(556,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step178687 : Forces 13 101 12 [1,4,0,7,0,8,2,0,0,6,9,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step178688 : Forces 13 101 12 [1,4,11,7,0,8,2,0,0,6,9,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step178689 : Forces 13 101 12 [1,4,0,7,11,8,2,0,0,6,9,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step407560 : Forces 13 101 15 [1,4,0,7,0,8,2,11,0,6,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407561 : Forces 13 101 15 [1,4,14,7,0,8,2,11,0,6,9,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step407562 : Forces 13 101 15 [1,4,0,7,14,8,2,11,0,6,9,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407563 : Forces 13 101 15 [1,4,0,7,0,8,2,11,14,6,9,3] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step356380 : Forces 13 101 14 [1,4,0,7,0,8,2,11,0,6,9,3] [] Required := by
  refine splitGap ?_ step407560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407561⟩, True.intro⟩, step407562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266651 : Forces 13 101 13 [1,4,0,7,0,8,2,11,0,6,9,3] [] Required := by
  refine advance 6 8 ?_ step356380
  decide +kernel

theorem step178690 : Forces 13 101 12 [1,4,0,7,0,8,2,11,0,6,9,3] [] Required := by
  refine advance 10 12 ?_ step266651
  decide +kernel

theorem step178691 : Forces 13 101 12 [1,4,0,7,0,8,2,0,11,6,9,3] [] Required := by
  refine priced 10003 [(417,p 0x2a520e250622394824418820c2),(833,p 0x264a0e21061e394824418820c2),(417,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step111357 : Forces 13 101 11 [1,4,0,7,0,8,2,0,0,6,9,3] [] Required := by
  refine splitGap ?_ step178687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178688⟩, True.intro⟩, step178689⟩, True.intro⟩, True.intro⟩, step178690⟩, step178691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58975 : Forces 13 101 10 [1,4,0,7,0,8,2,0,0,6,9,3] [] Required := by
  refine advance 5 7 ?_ step111357
  decide +kernel

theorem step27242 : Forces 13 101 9 [1,4,0,7,0,8,2,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step58970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58971⟩, True.intro⟩, step58972⟩, True.intro⟩, True.intro⟩, step58973⟩, step58974⟩, True.intro⟩, step58975⟩, True.intro⟩
  decide +kernel

theorem step58976 : Forces 13 101 10 [1,4,0,7,0,0,2,8,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step58977 : Forces 13 101 10 [1,4,9,7,0,0,2,8,0,6,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step58978 : Forces 13 101 10 [1,4,0,7,9,0,2,8,0,6,0,3] [] Required := by
  refine priced 5001 [(26,p 0x3262d464c4a0624e64b31451883c718838c2),(39,p 0x3262d464c4a0624e5ca314498834518828c2),(469,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step58979 : Forces 13 101 10 [1,4,0,7,0,9,2,8,0,6,0,3] [] Required := by
  refine priced 9999 [(227,p 0x3262d464c4a0624e2d262641483c718838c2),(455,p 0x3262d464a4a0524e25262239482c418820c2),(568,p 0x19316a2a4a5025271e294824418820c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step58980 : Forces 13 101 10 [1,4,0,7,0,0,2,8,9,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step178692 : Forces 13 101 12 [1,4,0,7,0,0,2,8,0,6,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step178693 : Forces 13 101 12 [1,4,11,7,0,0,2,8,0,6,9,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step178694 : Forces 13 101 12 [1,4,0,7,11,0,2,8,0,6,9,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step407564 : Forces 13 101 15 [1,4,0,7,0,11,2,8,0,6,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407565 : Forces 13 101 15 [1,4,14,7,0,11,2,8,0,6,9,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step407566 : Forces 13 101 15 [1,4,0,7,14,11,2,8,0,6,9,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407567 : Forces 13 101 15 [1,4,0,7,0,11,2,8,14,6,9,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step356381 : Forces 13 101 14 [1,4,0,7,0,11,2,8,0,6,9,3] [] Required := by
  refine splitGap ?_ step407564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407565⟩, True.intro⟩, step407566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266652 : Forces 13 101 13 [1,4,0,7,0,11,2,8,0,6,9,3] [] Required := by
  refine advance 5 7 ?_ step356381
  decide +kernel

theorem step178695 : Forces 13 101 12 [1,4,0,7,0,11,2,8,0,6,9,3] [] Required := by
  refine advance 10 12 ?_ step266652
  decide +kernel

theorem step178696 : Forces 13 101 12 [1,4,0,7,0,0,2,8,11,6,9,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111358 : Forces 13 101 11 [1,4,0,7,0,0,2,8,0,6,9,3] [] Required := by
  refine splitGap ?_ step178692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178693⟩, True.intro⟩, step178694⟩, step178695⟩, True.intro⟩, True.intro⟩, step178696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58981 : Forces 13 101 10 [1,4,0,7,0,0,2,8,0,6,9,3] [] Required := by
  refine advance 6 8 ?_ step111358
  decide +kernel

theorem step27243 : Forces 13 101 9 [1,4,0,7,0,0,2,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step58976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58977⟩, True.intro⟩, step58978⟩, step58979⟩, True.intro⟩, True.intro⟩, step58980⟩, True.intro⟩, step58981⟩, True.intro⟩
  decide +kernel

theorem step27244 : Forces 13 101 9 [1,4,0,7,0,0,2,0,8,6,0,3] [] Required := by
  refine priced 10003 [(476,p 0x64c5a862d254a41c89e39482c518828c2),(953,p 0x64c5a862d254a41c89e394824418820c2)] ?_
  decide +kernel

theorem step58982 : Forces 13 101 10 [1,4,0,7,0,0,2,0,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step58983 : Forces 13 101 10 [1,4,9,7,0,0,2,0,0,6,8,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step111359 : Forces 13 101 11 [1,4,0,7,9,0,2,0,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111360 : Forces 13 101 11 [1,4,10,7,9,0,2,0,0,6,8,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step356382 : Forces 13 101 14 [1,4,0,7,9,10,2,0,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step356383 : Forces 13 101 14 [1,4,13,7,9,10,2,0,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step356384 : Forces 13 101 14 [1,4,0,7,9,10,2,13,0,6,8,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step356385 : Forces 13 101 14 [1,4,0,7,9,10,2,0,13,6,8,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step266653 : Forces 13 101 13 [1,4,0,7,9,10,2,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step356382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356384⟩, step356385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178697 : Forces 13 101 12 [1,4,0,7,9,10,2,0,0,6,8,3] [] Required := by
  refine advance 5 7 ?_ step266653
  decide +kernel

theorem step111361 : Forces 13 101 11 [1,4,0,7,9,10,2,0,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step178697
  decide +kernel

theorem step356386 : Forces 13 101 14 [1,4,0,7,9,0,2,10,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356387 : Forces 13 101 14 [1,4,13,7,9,0,2,10,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450519 : Forces 13 101 19 [1,4,0,7,9,13,2,10,0,6,8,3] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450520 : Forces 13 101 19 [1,4,18,7,9,13,2,10,0,6,8,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step450521 : Forces 13 101 19 [1,4,0,7,9,13,2,10,18,6,8,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step449369 : Forces 13 101 18 [1,4,0,7,9,13,2,10,0,6,8,3] [] Required := by
  refine splitGap ?_ step450519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445003 : Forces 13 101 17 [1,4,0,7,9,13,2,10,0,6,8,3] [] Required := by
  refine advance 9 12 ?_ step449369
  decide +kernel

theorem step433647 : Forces 13 101 16 [1,4,0,7,9,13,2,10,0,6,8,3] [] Required := by
  refine advance 3 5 ?_ step445003
  decide +kernel

theorem step407568 : Forces 13 101 15 [1,4,0,7,9,13,2,10,0,6,8,3] [] Required := by
  refine advance 5 7 ?_ step433647
  decide +kernel

theorem step356388 : Forces 13 101 14 [1,4,0,7,9,13,2,10,0,6,8,3] [] Required := by
  refine advance 9 11 ?_ step407568
  decide +kernel

theorem step356389 : Forces 13 101 14 [1,4,0,7,9,0,2,10,13,6,8,3] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step266654 : Forces 13 101 13 [1,4,0,7,9,0,2,10,0,6,8,3] [] Required := by
  refine splitGap ?_ step356386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356387⟩, True.intro⟩, True.intro⟩, step356388⟩, True.intro⟩, True.intro⟩, step356389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178698 : Forces 13 101 12 [1,4,0,7,9,0,2,10,0,6,8,3] [] Required := by
  refine advance 6 8 ?_ step266654
  decide +kernel

theorem step111362 : Forces 13 101 11 [1,4,0,7,9,0,2,10,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step178698
  decide +kernel

theorem step111363 : Forces 13 101 11 [1,4,0,7,9,0,2,0,10,6,8,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step58984 : Forces 13 101 10 [1,4,0,7,9,0,2,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step111359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111360⟩, True.intro⟩, True.intro⟩, step111361⟩, True.intro⟩, step111362⟩, step111363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58985 : Forces 13 101 10 [1,4,0,7,0,9,2,0,0,6,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58986 : Forces 13 101 10 [1,4,0,7,0,0,2,9,0,6,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step58987 : Forces 13 101 10 [1,4,0,7,0,0,2,0,9,6,8,3] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step27245 : Forces 13 101 9 [1,4,0,7,0,0,2,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step58982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58983⟩, True.intro⟩, step58984⟩, step58985⟩, True.intro⟩, step58986⟩, step58987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12441 : Forces 13 101 8 [1,4,0,7,0,0,2,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step27239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27240⟩, True.intro⟩, step27241⟩, step27242⟩, True.intro⟩, step27243⟩, step27244⟩, True.intro⟩, step27245⟩, True.intro⟩
  decide +kernel

end Pure13L101
