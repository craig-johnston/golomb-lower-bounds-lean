import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22963 : Forces 13 101 9 [1,2,0,0,0,0,0,6,0,7,4,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step22964 : Forces 13 101 9 [1,2,8,0,0,0,0,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step102134 : Forces 13 101 11 [1,2,0,8,0,0,0,6,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step102135 : Forces 13 101 11 [1,2,10,8,0,0,0,6,0,7,4,5] [] Required := by
  refine priced 9999 [(251,p 0xc9894154d118a40c51862882942),(171,p 0xc9894134d118a40c51862882942),(251,p 0xc94941344f14a40a51852882942),(164,p 0x6494a09a278a520528c2944),(178,p 0x1525282689e2948),(105,p 0x1525282289a2948),(171,p 0x5494a08a2314a),(181,p 0x5494a089e314a),(101,p 0x4c94a089e314a),(181,p 0x94a489e314a),(321,p 0x94a479a294a)] ?_
  decide +kernel

theorem step102136 : Forces 13 101 11 [1,2,0,8,10,0,0,6,0,7,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step255426 : Forces 13 101 13 [1,2,0,8,0,10,0,6,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step255427 : Forces 13 101 13 [1,2,12,8,0,10,0,6,0,7,4,5] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step350005 : Forces 13 101 14 [1,2,0,8,12,10,0,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350006 : Forces 13 101 14 [1,2,13,8,12,10,0,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404410 : Forces 13 101 15 [1,2,0,8,12,10,13,6,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404411 : Forces 13 101 15 [1,2,14,8,12,10,13,6,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404412 : Forces 13 101 15 [1,2,0,8,12,10,13,6,14,7,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step350007 : Forces 13 101 14 [1,2,0,8,12,10,13,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step404410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350008 : Forces 13 101 14 [1,2,0,8,12,10,0,6,13,7,4,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step255428 : Forces 13 101 13 [1,2,0,8,12,10,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step350005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350007⟩, True.intro⟩, step350008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350009 : Forces 13 101 14 [1,2,0,8,0,10,12,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350010 : Forces 13 101 14 [1,2,13,8,0,10,12,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404413 : Forces 13 101 15 [1,2,0,8,13,10,12,6,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404414 : Forces 13 101 15 [1,2,14,8,13,10,12,6,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404415 : Forces 13 101 15 [1,2,0,8,13,10,12,6,14,7,4,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step350011 : Forces 13 101 14 [1,2,0,8,13,10,12,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step404413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350012 : Forces 13 101 14 [1,2,0,8,0,10,12,6,13,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step255429 : Forces 13 101 13 [1,2,0,8,0,10,12,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step350009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350010⟩, True.intro⟩, step350011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255430 : Forces 13 101 13 [1,2,0,8,0,10,0,6,12,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168157 : Forces 13 101 12 [1,2,0,8,0,10,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step255426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255427⟩, True.intro⟩, step255428⟩, True.intro⟩, step255429⟩, True.intro⟩, step255430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102137 : Forces 13 101 11 [1,2,0,8,0,10,0,6,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step168157
  decide +kernel

theorem step102138 : Forces 13 101 11 [1,2,0,8,0,0,10,6,0,7,4,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step102139 : Forces 13 101 11 [1,2,0,8,0,0,0,6,10,7,4,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step51354 : Forces 13 101 10 [1,2,0,8,0,0,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step102134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102135⟩, True.intro⟩, step102136⟩, step102137⟩, step102138⟩, True.intro⟩, step102139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22965 : Forces 13 101 9 [1,2,0,8,0,0,0,6,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51354
  decide +kernel

theorem step102140 : Forces 13 101 11 [1,2,0,0,8,0,0,6,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step102141 : Forces 13 101 11 [1,2,10,0,8,0,0,6,0,7,4,5] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step255431 : Forces 13 101 13 [1,2,0,10,8,0,0,6,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step255432 : Forces 13 101 13 [1,2,12,10,8,0,0,6,0,7,4,5] [] Required := by
  refine priced 1 [(1,p 0x25291e318c)] ?_
  decide +kernel

theorem step350013 : Forces 13 101 14 [1,2,0,10,8,12,0,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350014 : Forces 13 101 14 [1,2,13,10,8,12,0,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404416 : Forces 13 101 15 [1,2,0,10,8,12,13,6,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404417 : Forces 13 101 15 [1,2,14,10,8,12,13,6,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404418 : Forces 13 101 15 [1,2,0,10,8,12,13,6,14,7,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step350015 : Forces 13 101 14 [1,2,0,10,8,12,13,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step404416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350016 : Forces 13 101 14 [1,2,0,10,8,12,0,6,13,7,4,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step255433 : Forces 13 101 13 [1,2,0,10,8,12,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step350013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350015⟩, True.intro⟩, step350016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255434 : Forces 13 101 13 [1,2,0,10,8,0,12,6,0,7,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step255435 : Forces 13 101 13 [1,2,0,10,8,0,0,6,12,7,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step168158 : Forces 13 101 12 [1,2,0,10,8,0,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step255431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255432⟩, True.intro⟩, True.intro⟩, step255433⟩, step255434⟩, True.intro⟩, step255435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102142 : Forces 13 101 11 [1,2,0,10,8,0,0,6,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step168158
  decide +kernel

theorem step255436 : Forces 13 101 13 [1,2,0,0,8,10,0,6,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step255437 : Forces 13 101 13 [1,2,12,0,8,10,0,6,0,7,4,5] [] Required := by
  refine priced 5 [(1,p 0x2a4a504473982908),(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step350017 : Forces 13 101 14 [1,2,0,12,8,10,0,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350018 : Forces 13 101 14 [1,2,13,12,8,10,0,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404419 : Forces 13 101 15 [1,2,0,12,8,10,13,6,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404420 : Forces 13 101 15 [1,2,14,12,8,10,13,6,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404421 : Forces 13 101 15 [1,2,0,12,8,10,13,6,14,7,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step350019 : Forces 13 101 14 [1,2,0,12,8,10,13,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step404419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350020 : Forces 13 101 14 [1,2,0,12,8,10,0,6,13,7,4,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step255438 : Forces 13 101 13 [1,2,0,12,8,10,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step350017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350019⟩, True.intro⟩, step350020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255439 : Forces 13 101 13 [1,2,0,0,8,10,12,6,0,7,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step255440 : Forces 13 101 13 [1,2,0,0,8,10,0,6,12,7,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step168159 : Forces 13 101 12 [1,2,0,0,8,10,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step255436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255437⟩, step255438⟩, True.intro⟩, True.intro⟩, step255439⟩, True.intro⟩, step255440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102143 : Forces 13 101 11 [1,2,0,0,8,10,0,6,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step168159
  decide +kernel

theorem step102144 : Forces 13 101 11 [1,2,0,0,8,0,10,6,0,7,4,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step102145 : Forces 13 101 11 [1,2,0,0,8,0,0,6,10,7,4,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step51355 : Forces 13 101 10 [1,2,0,0,8,0,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step102140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102141⟩, step102142⟩, True.intro⟩, step102143⟩, step102144⟩, True.intro⟩, step102145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22966 : Forces 13 101 9 [1,2,0,0,8,0,0,6,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51355
  decide +kernel

theorem step102146 : Forces 13 101 11 [1,2,0,0,0,8,0,6,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step102147 : Forces 13 101 11 [1,2,10,0,0,8,0,6,0,7,4,5] [] Required := by
  refine priced 10001 [(870,p 0xc96941120e61a68841842082102),(434,p 0xa9294111ce61a58841842082102),(2609,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step255441 : Forces 13 101 13 [1,2,0,10,0,8,0,6,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step255442 : Forces 13 101 13 [1,2,12,10,0,8,0,6,0,7,4,5] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step350021 : Forces 13 101 14 [1,2,0,10,12,8,0,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350022 : Forces 13 101 14 [1,2,13,10,12,8,0,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404422 : Forces 13 101 15 [1,2,0,10,12,8,13,6,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404423 : Forces 13 101 15 [1,2,14,10,12,8,13,6,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404424 : Forces 13 101 15 [1,2,0,10,12,8,13,6,14,7,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step350023 : Forces 13 101 14 [1,2,0,10,12,8,13,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step404422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350024 : Forces 13 101 14 [1,2,0,10,12,8,0,6,13,7,4,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step255443 : Forces 13 101 13 [1,2,0,10,12,8,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step350021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350023⟩, True.intro⟩, step350024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350025 : Forces 13 101 14 [1,2,0,10,0,8,12,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350026 : Forces 13 101 14 [1,2,13,10,0,8,12,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404425 : Forces 13 101 15 [1,2,0,10,13,8,12,6,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404426 : Forces 13 101 15 [1,2,14,10,13,8,12,6,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404427 : Forces 13 101 15 [1,2,0,10,13,8,12,6,14,7,4,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step350027 : Forces 13 101 14 [1,2,0,10,13,8,12,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step404425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350028 : Forces 13 101 14 [1,2,0,10,0,8,12,6,13,7,4,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step255444 : Forces 13 101 13 [1,2,0,10,0,8,12,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step350025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350026⟩, True.intro⟩, step350027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255445 : Forces 13 101 13 [1,2,0,10,0,8,0,6,12,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168160 : Forces 13 101 12 [1,2,0,10,0,8,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step255441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255442⟩, True.intro⟩, step255443⟩, True.intro⟩, step255444⟩, True.intro⟩, step255445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102148 : Forces 13 101 11 [1,2,0,10,0,8,0,6,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step168160
  decide +kernel

theorem step255446 : Forces 13 101 13 [1,2,0,0,10,8,0,6,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step255447 : Forces 13 101 13 [1,2,12,0,10,8,0,6,0,7,4,5] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step350029 : Forces 13 101 14 [1,2,0,12,10,8,0,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350030 : Forces 13 101 14 [1,2,13,12,10,8,0,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404428 : Forces 13 101 15 [1,2,0,12,10,8,13,6,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404429 : Forces 13 101 15 [1,2,14,12,10,8,13,6,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404430 : Forces 13 101 15 [1,2,0,12,10,8,13,6,14,7,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step350031 : Forces 13 101 14 [1,2,0,12,10,8,13,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step404428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350032 : Forces 13 101 14 [1,2,0,12,10,8,0,6,13,7,4,5] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step255448 : Forces 13 101 13 [1,2,0,12,10,8,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step350029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350031⟩, True.intro⟩, step350032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255449 : Forces 13 101 13 [1,2,0,0,10,8,12,6,0,7,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step255450 : Forces 13 101 13 [1,2,0,0,10,8,0,6,12,7,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step168161 : Forces 13 101 12 [1,2,0,0,10,8,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step255446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255447⟩, step255448⟩, True.intro⟩, True.intro⟩, step255449⟩, True.intro⟩, step255450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102149 : Forces 13 101 11 [1,2,0,0,10,8,0,6,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step168161
  decide +kernel

theorem step102150 : Forces 13 101 11 [1,2,0,0,0,8,10,6,0,7,4,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step102151 : Forces 13 101 11 [1,2,0,0,0,8,0,6,10,7,4,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step51356 : Forces 13 101 10 [1,2,0,0,0,8,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step102146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102147⟩, step102148⟩, step102149⟩, True.intro⟩, step102150⟩, True.intro⟩, step102151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22967 : Forces 13 101 9 [1,2,0,0,0,8,0,6,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51356
  decide +kernel

theorem step102152 : Forces 13 101 11 [1,2,0,0,0,0,8,6,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step102153 : Forces 13 101 11 [1,2,10,0,0,0,8,6,0,7,4,5] [] Required := by
  refine priced 10000 [(10000,p 0x2529162108)] ?_
  decide +kernel

theorem step255451 : Forces 13 101 13 [1,2,0,10,0,0,8,6,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step255452 : Forces 13 101 13 [1,2,12,10,0,0,8,6,0,7,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step350033 : Forces 13 101 14 [1,2,0,10,12,0,8,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step350034 : Forces 13 101 14 [1,2,13,10,12,0,8,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432404 : Forces 13 101 16 [1,2,0,10,12,13,8,6,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432405 : Forces 13 101 16 [1,2,15,10,12,13,8,6,0,7,4,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step432406 : Forces 13 101 16 [1,2,0,10,12,13,8,6,15,7,4,5] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step404431 : Forces 13 101 15 [1,2,0,10,12,13,8,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step432404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350035 : Forces 13 101 14 [1,2,0,10,12,13,8,6,0,7,4,5] [] Required := by
  refine advance 6 8 ?_ step404431
  decide +kernel

theorem step350036 : Forces 13 101 14 [1,2,0,10,12,0,8,6,13,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step255453 : Forces 13 101 13 [1,2,0,10,12,0,8,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step350033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350034⟩, True.intro⟩, True.intro⟩, step350035⟩, True.intro⟩, True.intro⟩, step350036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350037 : Forces 13 101 14 [1,2,0,10,0,12,8,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350038 : Forces 13 101 14 [1,2,13,10,0,12,8,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432407 : Forces 13 101 16 [1,2,0,10,13,12,8,6,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432408 : Forces 13 101 16 [1,2,15,10,13,12,8,6,0,7,4,5] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step432409 : Forces 13 101 16 [1,2,0,10,13,12,8,6,15,7,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step404432 : Forces 13 101 15 [1,2,0,10,13,12,8,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step432407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350039 : Forces 13 101 14 [1,2,0,10,13,12,8,6,0,7,4,5] [] Required := by
  refine advance 6 8 ?_ step404432
  decide +kernel

theorem step350040 : Forces 13 101 14 [1,2,0,10,0,12,8,6,13,7,4,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step255454 : Forces 13 101 13 [1,2,0,10,0,12,8,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step350037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350038⟩, True.intro⟩, step350039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255455 : Forces 13 101 13 [1,2,0,10,0,0,8,6,12,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step168162 : Forces 13 101 12 [1,2,0,10,0,0,8,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step255451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255452⟩, True.intro⟩, step255453⟩, step255454⟩, True.intro⟩, True.intro⟩, step255455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102154 : Forces 13 101 11 [1,2,0,10,0,0,8,6,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step168162
  decide +kernel

theorem step255456 : Forces 13 101 13 [1,2,0,0,10,0,8,6,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step255457 : Forces 13 101 13 [1,2,12,0,10,0,8,6,0,7,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step350041 : Forces 13 101 14 [1,2,0,12,10,0,8,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step350042 : Forces 13 101 14 [1,2,13,12,10,0,8,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432410 : Forces 13 101 16 [1,2,0,12,10,13,8,6,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432411 : Forces 13 101 16 [1,2,15,12,10,13,8,6,0,7,4,5] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step432412 : Forces 13 101 16 [1,2,0,12,10,13,8,6,15,7,4,5] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step404433 : Forces 13 101 15 [1,2,0,12,10,13,8,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step432410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350043 : Forces 13 101 14 [1,2,0,12,10,13,8,6,0,7,4,5] [] Required := by
  refine advance 6 8 ?_ step404433
  decide +kernel

theorem step350044 : Forces 13 101 14 [1,2,0,12,10,0,8,6,13,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step255458 : Forces 13 101 13 [1,2,0,12,10,0,8,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step350041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350042⟩, True.intro⟩, True.intro⟩, step350043⟩, True.intro⟩, True.intro⟩, step350044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350045 : Forces 13 101 14 [1,2,0,0,10,12,8,6,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step350046 : Forces 13 101 14 [1,2,13,0,10,12,8,6,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432413 : Forces 13 101 16 [1,2,0,13,10,12,8,6,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432414 : Forces 13 101 16 [1,2,15,13,10,12,8,6,0,7,4,5] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step432415 : Forces 13 101 16 [1,2,0,13,10,12,8,6,15,7,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step404434 : Forces 13 101 15 [1,2,0,13,10,12,8,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step432413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350047 : Forces 13 101 14 [1,2,0,13,10,12,8,6,0,7,4,5] [] Required := by
  refine advance 6 8 ?_ step404434
  decide +kernel

theorem step350048 : Forces 13 101 14 [1,2,0,0,10,12,8,6,13,7,4,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step255459 : Forces 13 101 13 [1,2,0,0,10,12,8,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step350045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350046⟩, step350047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255460 : Forces 13 101 13 [1,2,0,0,10,0,8,6,12,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step168163 : Forces 13 101 12 [1,2,0,0,10,0,8,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step255456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255457⟩, step255458⟩, True.intro⟩, step255459⟩, True.intro⟩, True.intro⟩, step255460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102155 : Forces 13 101 11 [1,2,0,0,10,0,8,6,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step168163
  decide +kernel

theorem step102156 : Forces 13 101 11 [1,2,0,0,0,10,8,6,0,7,4,5] [] Required := by
  refine priced 10004 [(667,p 0xc98940b49c4a4c44d24418820c2),(2000,p 0x4a522c91c318818c2),(4000,p 0x162108)] ?_
  decide +kernel

theorem step102157 : Forces 13 101 11 [1,2,0,0,0,0,8,6,10,7,4,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step51357 : Forces 13 101 10 [1,2,0,0,0,0,8,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step102152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102153⟩, step102154⟩, step102155⟩, step102156⟩, True.intro⟩, True.intro⟩, step102157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22968 : Forces 13 101 9 [1,2,0,0,0,0,8,6,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51357
  decide +kernel

theorem step22969 : Forces 13 101 9 [1,2,0,0,0,0,0,6,8,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step10660 : Forces 13 101 8 [1,2,0,0,0,0,0,6,0,7,4,5] [] Required := by
  refine splitGap ?_ step22963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22964⟩, step22965⟩, step22966⟩, step22967⟩, step22968⟩, True.intro⟩, step22969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10661 : Forces 13 101 8 [1,2,0,0,0,0,0,0,6,0,4,5] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step10662 : Forces 13 101 8 [1,2,7,0,0,0,0,0,6,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

end Pure13L101
