import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40705 : Forces 13 101 9 [1,4,0,6,7,0,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step40706 : Forces 13 101 9 [1,4,8,6,7,0,0,0,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step84488 : Forces 13 101 10 [1,4,0,6,7,8,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step84489 : Forces 13 101 10 [1,4,9,6,7,8,0,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step145491 : Forces 13 101 11 [1,4,0,6,7,8,9,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145492 : Forces 13 101 11 [1,4,10,6,7,8,9,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step224450 : Forces 13 101 12 [1,4,0,6,7,8,9,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224451 : Forces 13 101 12 [1,4,11,6,7,8,9,10,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step224452 : Forces 13 101 12 [1,4,0,6,7,8,9,10,11,3,0,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step224453 : Forces 13 101 12 [1,4,0,6,7,8,9,10,0,3,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step145493 : Forces 13 101 11 [1,4,0,6,7,8,9,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step224450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224452⟩, True.intro⟩, step224453⟩, True.intro⟩
  decide +kernel

theorem step145494 : Forces 13 101 11 [1,4,0,6,7,8,9,0,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145495 : Forces 13 101 11 [1,4,0,6,7,8,9,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84490 : Forces 13 101 10 [1,4,0,6,7,8,9,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145493⟩, step145494⟩, True.intro⟩, step145495⟩, True.intro⟩
  decide +kernel

theorem step145496 : Forces 13 101 11 [1,4,0,6,7,8,0,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145497 : Forces 13 101 11 [1,4,10,6,7,8,0,9,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step224454 : Forces 13 101 12 [1,4,0,6,7,8,10,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224455 : Forces 13 101 12 [1,4,11,6,7,8,10,9,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step224456 : Forces 13 101 12 [1,4,0,6,7,8,10,9,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step224457 : Forces 13 101 12 [1,4,0,6,7,8,10,9,0,3,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step145498 : Forces 13 101 11 [1,4,0,6,7,8,10,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step224454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224456⟩, True.intro⟩, step224457⟩, True.intro⟩
  decide +kernel

theorem step145499 : Forces 13 101 11 [1,4,0,6,7,8,0,9,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145500 : Forces 13 101 11 [1,4,0,6,7,8,0,9,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84491 : Forces 13 101 10 [1,4,0,6,7,8,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145498⟩, True.intro⟩, step145499⟩, True.intro⟩, step145500⟩, True.intro⟩
  decide +kernel

theorem step84492 : Forces 13 101 10 [1,4,0,6,7,8,0,0,9,3,0,2] [] Required := by
  refine priced 10002 [(529,p 0x3262d4316932a92730839439c834518828c2),(529,p 0x3262d431692a990730739439c82c418820c2),(144,p 0x19316a18b49544739839ca2c418820c2),(433,p 0x19316a2239ce)] ?_
  decide +kernel

theorem step84493 : Forces 13 101 10 [1,4,0,6,7,8,0,0,0,3,9,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step40707 : Forces 13 101 9 [1,4,0,6,7,8,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84490⟩, step84491⟩, step84492⟩, True.intro⟩, step84493⟩, True.intro⟩
  decide +kernel

theorem step84494 : Forces 13 101 10 [1,4,0,6,7,0,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step84495 : Forces 13 101 10 [1,4,9,6,7,0,8,0,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step145501 : Forces 13 101 11 [1,4,0,6,7,9,8,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145502 : Forces 13 101 11 [1,4,10,6,7,9,8,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step224458 : Forces 13 101 12 [1,4,0,6,7,9,8,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224459 : Forces 13 101 12 [1,4,11,6,7,9,8,10,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step224460 : Forces 13 101 12 [1,4,0,6,7,9,8,10,11,3,0,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step224461 : Forces 13 101 12 [1,4,0,6,7,9,8,10,0,3,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step145503 : Forces 13 101 11 [1,4,0,6,7,9,8,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step224458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224460⟩, True.intro⟩, step224461⟩, True.intro⟩
  decide +kernel

theorem step145504 : Forces 13 101 11 [1,4,0,6,7,9,8,0,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145505 : Forces 13 101 11 [1,4,0,6,7,9,8,0,0,3,10,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step84496 : Forces 13 101 10 [1,4,0,6,7,9,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145503⟩, step145504⟩, True.intro⟩, step145505⟩, True.intro⟩
  decide +kernel

theorem step145506 : Forces 13 101 11 [1,4,0,6,7,0,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145507 : Forces 13 101 11 [1,4,10,6,7,0,8,9,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step145508 : Forces 13 101 11 [1,4,0,6,7,10,8,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step145509 : Forces 13 101 11 [1,4,0,6,7,0,8,9,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145510 : Forces 13 101 11 [1,4,0,6,7,0,8,9,0,3,10,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step84497 : Forces 13 101 10 [1,4,0,6,7,0,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145507⟩, True.intro⟩, True.intro⟩, step145508⟩, True.intro⟩, True.intro⟩, step145509⟩, True.intro⟩, step145510⟩, True.intro⟩
  decide +kernel

theorem step84498 : Forces 13 101 10 [1,4,0,6,7,0,8,0,9,3,0,2] [] Required := by
  refine priced 10002 [(227,p 0x3262d431692a520e44731439882c518828c2),(1137,p 0x3262d431692a520e44731439882c418820c2),(454,p 0xc98b508420318c)] ?_
  decide +kernel

theorem step145511 : Forces 13 101 11 [1,4,0,6,7,0,8,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step145512 : Forces 13 101 11 [1,4,10,6,7,0,8,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step145513 : Forces 13 101 11 [1,4,0,6,7,10,8,0,0,3,9,2] [] Required := by
  refine priced 8 [(1,p 0x1954841c420c2c418820c2),(1,p 0x54842018c6),(2,p 0x4210)] ?_
  decide +kernel

theorem step440841 : Forces 13 101 16 [1,4,0,6,7,0,8,10,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step440842 : Forces 13 101 16 [1,4,15,6,7,0,8,10,0,3,9,2] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4473143988)] ?_
  decide +kernel

theorem step448020 : Forces 13 101 17 [1,4,0,6,7,15,8,10,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448021 : Forces 13 101 17 [1,4,16,6,7,15,8,10,0,3,9,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step448022 : Forces 13 101 17 [1,4,0,6,7,15,8,10,16,3,9,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step440843 : Forces 13 101 16 [1,4,0,6,7,15,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step448020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440844 : Forces 13 101 16 [1,4,0,6,7,0,8,10,15,3,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step423641 : Forces 13 101 15 [1,4,0,6,7,0,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step440841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440842⟩, True.intro⟩, True.intro⟩, step440843⟩, True.intro⟩, True.intro⟩, step440844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386923 : Forces 13 101 14 [1,4,0,6,7,0,8,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423641
  decide +kernel

theorem step317953 : Forces 13 101 13 [1,4,0,6,7,0,8,10,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step386923
  decide +kernel

theorem step224462 : Forces 13 101 12 [1,4,0,6,7,0,8,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317953
  decide +kernel

theorem step145514 : Forces 13 101 11 [1,4,0,6,7,0,8,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224462
  decide +kernel

theorem step145515 : Forces 13 101 11 [1,4,0,6,7,0,8,0,10,3,9,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step84499 : Forces 13 101 10 [1,4,0,6,7,0,8,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step145511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145512⟩, True.intro⟩, True.intro⟩, step145513⟩, True.intro⟩, step145514⟩, step145515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40708 : Forces 13 101 9 [1,4,0,6,7,0,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84495⟩, True.intro⟩, True.intro⟩, step84496⟩, True.intro⟩, step84497⟩, step84498⟩, True.intro⟩, step84499⟩, True.intro⟩
  decide +kernel

theorem step84500 : Forces 13 101 10 [1,4,0,6,7,0,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step84501 : Forces 13 101 10 [1,4,9,6,7,0,0,8,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step145516 : Forces 13 101 11 [1,4,0,6,7,9,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145517 : Forces 13 101 11 [1,4,10,6,7,9,0,8,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step145518 : Forces 13 101 11 [1,4,0,6,7,9,10,8,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e34518828c2)] ?_
  decide +kernel

theorem step145519 : Forces 13 101 11 [1,4,0,6,7,9,0,8,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145520 : Forces 13 101 11 [1,4,0,6,7,9,0,8,0,3,10,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step84502 : Forces 13 101 10 [1,4,0,6,7,9,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145518⟩, True.intro⟩, step145519⟩, True.intro⟩, step145520⟩, True.intro⟩
  decide +kernel

theorem step145521 : Forces 13 101 11 [1,4,0,6,7,0,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145522 : Forces 13 101 11 [1,4,10,6,7,0,9,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step145523 : Forces 13 101 11 [1,4,0,6,7,10,9,8,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step145524 : Forces 13 101 11 [1,4,0,6,7,0,9,8,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145525 : Forces 13 101 11 [1,4,0,6,7,0,9,8,0,3,10,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step84503 : Forces 13 101 10 [1,4,0,6,7,0,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145522⟩, True.intro⟩, True.intro⟩, step145523⟩, True.intro⟩, True.intro⟩, step145524⟩, True.intro⟩, step145525⟩, True.intro⟩
  decide +kernel

theorem step84504 : Forces 13 101 10 [1,4,0,6,7,0,0,8,9,3,0,2] [] Required := by
  refine priced 9998 [(1034,p 0x3262d4316918b41544831439882c518828c2),(173,p 0x19316a18b4913c6314318824318818c2),(172,p 0x64c5a879a318a)] ?_
  decide +kernel

theorem step145526 : Forces 13 101 11 [1,4,0,6,7,0,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step145527 : Forces 13 101 11 [1,4,10,6,7,0,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step440845 : Forces 13 101 16 [1,4,0,6,7,10,0,8,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step440846 : Forces 13 101 16 [1,4,15,6,7,10,0,8,0,3,9,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839841ca)] ?_
  decide +kernel

theorem step440847 : Forces 13 101 16 [1,4,0,6,7,10,15,8,0,3,9,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step440848 : Forces 13 101 16 [1,4,0,6,7,10,0,8,15,3,9,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step423642 : Forces 13 101 15 [1,4,0,6,7,10,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step440845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440847⟩, True.intro⟩, step440848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386924 : Forces 13 101 14 [1,4,0,6,7,10,0,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423642
  decide +kernel

theorem step317954 : Forces 13 101 13 [1,4,0,6,7,10,0,8,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step386924
  decide +kernel

theorem step224463 : Forces 13 101 12 [1,4,0,6,7,10,0,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317954
  decide +kernel

theorem step145528 : Forces 13 101 11 [1,4,0,6,7,10,0,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224463
  decide +kernel

theorem step440849 : Forces 13 101 16 [1,4,0,6,7,0,10,8,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step440850 : Forces 13 101 16 [1,4,15,6,7,0,10,8,0,3,9,2] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4473143188)] ?_
  decide +kernel

theorem step448023 : Forces 13 101 17 [1,4,0,6,7,15,10,8,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448024 : Forces 13 101 17 [1,4,16,6,7,15,10,8,0,3,9,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step448025 : Forces 13 101 17 [1,4,0,6,7,15,10,8,16,3,9,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step440851 : Forces 13 101 16 [1,4,0,6,7,15,10,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step448023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440852 : Forces 13 101 16 [1,4,0,6,7,0,10,8,15,3,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step423643 : Forces 13 101 15 [1,4,0,6,7,0,10,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step440849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440850⟩, True.intro⟩, True.intro⟩, step440851⟩, True.intro⟩, True.intro⟩, step440852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386925 : Forces 13 101 14 [1,4,0,6,7,0,10,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423643
  decide +kernel

theorem step317955 : Forces 13 101 13 [1,4,0,6,7,0,10,8,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step386925
  decide +kernel

theorem step224464 : Forces 13 101 12 [1,4,0,6,7,0,10,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317955
  decide +kernel

theorem step145529 : Forces 13 101 11 [1,4,0,6,7,0,10,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224464
  decide +kernel

theorem step145530 : Forces 13 101 11 [1,4,0,6,7,0,0,8,10,3,9,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step84505 : Forces 13 101 10 [1,4,0,6,7,0,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step145526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145527⟩, True.intro⟩, True.intro⟩, step145528⟩, step145529⟩, True.intro⟩, step145530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40709 : Forces 13 101 9 [1,4,0,6,7,0,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84501⟩, True.intro⟩, True.intro⟩, step84502⟩, step84503⟩, True.intro⟩, step84504⟩, True.intro⟩, step84505⟩, True.intro⟩
  decide +kernel

theorem step40710 : Forces 13 101 9 [1,4,0,6,7,0,0,0,8,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a862d265544731439882c518828c2),(1,p 0x64c5a862d255544731439882c418820c2),(1,p 0x64c5a862d25513c7314318824318818c2)] ?_
  decide +kernel

theorem step40711 : Forces 13 101 9 [1,4,0,6,7,0,0,0,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step18372 : Forces 13 101 8 [1,4,0,6,7,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40706⟩, True.intro⟩, True.intro⟩, step40707⟩, step40708⟩, step40709⟩, step40710⟩, True.intro⟩, step40711⟩, True.intro⟩
  decide +kernel

theorem step40712 : Forces 13 101 9 [1,4,0,6,0,7,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step40713 : Forces 13 101 9 [1,4,8,6,0,7,0,0,0,3,0,2] [] Required := by
  refine priced 9999 [(263,p 0x64c5a8caa990730f18a40c51852882942),(263,p 0x64c5a8caa890730f18a40c51852882942),(263,p 0xc98b51955120e61e3148),(790,p 0xc98b51555120e61a2948),(263,p 0xc98b5155511ce61a2948),(263,p 0xc98b5154d11ce61a2948)] ?_
  decide +kernel

theorem step84506 : Forces 13 101 10 [1,4,0,6,8,7,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step84507 : Forces 13 101 10 [1,4,9,6,8,7,0,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step145531 : Forces 13 101 11 [1,4,0,6,8,7,9,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145532 : Forces 13 101 11 [1,4,10,6,8,7,9,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step224465 : Forces 13 101 12 [1,4,0,6,8,7,9,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224466 : Forces 13 101 12 [1,4,11,6,8,7,9,10,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step224467 : Forces 13 101 12 [1,4,0,6,8,7,9,10,11,3,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step224468 : Forces 13 101 12 [1,4,0,6,8,7,9,10,0,3,11,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step145533 : Forces 13 101 11 [1,4,0,6,8,7,9,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step224465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224467⟩, True.intro⟩, step224468⟩, True.intro⟩
  decide +kernel

theorem step145534 : Forces 13 101 11 [1,4,0,6,8,7,9,0,10,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step145535 : Forces 13 101 11 [1,4,0,6,8,7,9,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84508 : Forces 13 101 10 [1,4,0,6,8,7,9,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145533⟩, step145534⟩, True.intro⟩, step145535⟩, True.intro⟩
  decide +kernel

theorem step145536 : Forces 13 101 11 [1,4,0,6,8,7,0,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145537 : Forces 13 101 11 [1,4,10,6,8,7,0,9,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step224469 : Forces 13 101 12 [1,4,0,6,8,7,10,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224470 : Forces 13 101 12 [1,4,11,6,8,7,10,9,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step224471 : Forces 13 101 12 [1,4,0,6,8,7,10,9,11,3,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step224472 : Forces 13 101 12 [1,4,0,6,8,7,10,9,0,3,11,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step145538 : Forces 13 101 11 [1,4,0,6,8,7,10,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step224469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224471⟩, True.intro⟩, step224472⟩, True.intro⟩
  decide +kernel

theorem step145539 : Forces 13 101 11 [1,4,0,6,8,7,0,9,10,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x19316a18b48c5a0a92730839439c834518828c2),(294,p 0x3262d431692239cc24318818c2),(295,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step145540 : Forces 13 101 11 [1,4,0,6,8,7,0,9,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84509 : Forces 13 101 10 [1,4,0,6,8,7,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145538⟩, True.intro⟩, step145539⟩, True.intro⟩, step145540⟩, True.intro⟩
  decide +kernel

theorem step145541 : Forces 13 101 11 [1,4,0,6,8,7,0,0,9,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step145542 : Forces 13 101 11 [1,4,10,6,8,7,0,0,9,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step145543 : Forces 13 101 11 [1,4,0,6,8,7,10,0,9,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step145544 : Forces 13 101 11 [1,4,0,6,8,7,0,10,9,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x19316a18b48c5a0a92730839439c834518828c2),(294,p 0x3262d431692239cc24318818c2),(295,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step145545 : Forces 13 101 11 [1,4,0,6,8,7,0,0,9,3,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step84510 : Forces 13 101 10 [1,4,0,6,8,7,0,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step145541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145543⟩, step145544⟩, True.intro⟩, True.intro⟩, step145545⟩, True.intro⟩
  decide +kernel

theorem step84511 : Forces 13 101 10 [1,4,0,6,8,7,0,0,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step40714 : Forces 13 101 9 [1,4,0,6,8,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84508⟩, step84509⟩, step84510⟩, True.intro⟩, step84511⟩, True.intro⟩
  decide +kernel

theorem step84512 : Forces 13 101 10 [1,4,0,6,0,7,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step84513 : Forces 13 101 10 [1,4,9,6,0,7,8,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step84514 : Forces 13 101 10 [1,4,0,6,9,7,8,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step145546 : Forces 13 101 11 [1,4,0,6,0,7,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step145547 : Forces 13 101 11 [1,4,10,6,0,7,8,9,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step145548 : Forces 13 101 11 [1,4,0,6,10,7,8,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step145549 : Forces 13 101 11 [1,4,0,6,0,7,8,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step145550 : Forces 13 101 11 [1,4,0,6,0,7,8,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84515 : Forces 13 101 10 [1,4,0,6,0,7,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145547⟩, True.intro⟩, step145548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145549⟩, True.intro⟩, step145550⟩, True.intro⟩
  decide +kernel

theorem step84516 : Forces 13 101 10 [1,4,0,6,0,7,8,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step145551 : Forces 13 101 11 [1,4,0,6,0,7,8,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step145552 : Forces 13 101 11 [1,4,10,6,0,7,8,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step386926 : Forces 13 101 14 [1,4,0,6,10,7,8,0,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step386927 : Forces 13 101 14 [1,4,13,6,10,7,8,0,0,3,9,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step450771 : Forces 13 101 19 [1,4,0,6,10,7,8,13,0,3,9,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450772 : Forces 13 101 19 [1,4,18,6,10,7,8,13,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step450773 : Forces 13 101 19 [1,4,0,6,10,7,8,13,18,3,9,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step450183 : Forces 13 101 18 [1,4,0,6,10,7,8,13,0,3,9,2] [] Required := by
  refine splitGap ?_ step450771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448026 : Forces 13 101 17 [1,4,0,6,10,7,8,13,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step450183
  decide +kernel

theorem step440853 : Forces 13 101 16 [1,4,0,6,10,7,8,13,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step448026
  decide +kernel

theorem step423644 : Forces 13 101 15 [1,4,0,6,10,7,8,13,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step440853
  decide +kernel

theorem step386928 : Forces 13 101 14 [1,4,0,6,10,7,8,13,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423644
  decide +kernel

theorem step386929 : Forces 13 101 14 [1,4,0,6,10,7,8,0,13,3,9,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step317956 : Forces 13 101 13 [1,4,0,6,10,7,8,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step386926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386928⟩, step386929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224473 : Forces 13 101 12 [1,4,0,6,10,7,8,0,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317956
  decide +kernel

theorem step145553 : Forces 13 101 11 [1,4,0,6,10,7,8,0,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224473
  decide +kernel

theorem step386930 : Forces 13 101 14 [1,4,0,6,0,7,8,10,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step386931 : Forces 13 101 14 [1,4,13,6,0,7,8,10,0,3,9,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step448027 : Forces 13 101 17 [1,4,0,6,13,7,8,10,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448028 : Forces 13 101 17 [1,4,16,6,13,7,8,10,0,3,9,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step448029 : Forces 13 101 17 [1,4,0,6,13,7,8,10,16,3,9,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step440854 : Forces 13 101 16 [1,4,0,6,13,7,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step448027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423645 : Forces 13 101 15 [1,4,0,6,13,7,8,10,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step440854
  decide +kernel

theorem step386932 : Forces 13 101 14 [1,4,0,6,13,7,8,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423645
  decide +kernel

theorem step386933 : Forces 13 101 14 [1,4,0,6,0,7,8,10,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step317957 : Forces 13 101 13 [1,4,0,6,0,7,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step386930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386931⟩, True.intro⟩, step386932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224474 : Forces 13 101 12 [1,4,0,6,0,7,8,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317957
  decide +kernel

theorem step145554 : Forces 13 101 11 [1,4,0,6,0,7,8,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224474
  decide +kernel

theorem step145555 : Forces 13 101 11 [1,4,0,6,0,7,8,0,10,3,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step84517 : Forces 13 101 10 [1,4,0,6,0,7,8,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step145551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145552⟩, True.intro⟩, step145553⟩, True.intro⟩, True.intro⟩, step145554⟩, step145555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40715 : Forces 13 101 9 [1,4,0,6,0,7,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84513⟩, True.intro⟩, step84514⟩, True.intro⟩, True.intro⟩, step84515⟩, step84516⟩, True.intro⟩, step84517⟩, True.intro⟩
  decide +kernel

theorem step84518 : Forces 13 101 10 [1,4,0,6,0,7,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84519 : Forces 13 101 10 [1,4,9,6,0,7,0,8,0,3,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step145556 : Forces 13 101 11 [1,4,0,6,9,7,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145557 : Forces 13 101 11 [1,4,10,6,9,7,0,8,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step224475 : Forces 13 101 12 [1,4,0,6,9,7,10,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224476 : Forces 13 101 12 [1,4,11,6,9,7,10,8,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step224477 : Forces 13 101 12 [1,4,0,6,9,7,10,8,11,3,0,2] [] Required := by
  refine collision 3 6 7 10 22 ?_
  decide +kernel

theorem step224478 : Forces 13 101 12 [1,4,0,6,9,7,10,8,0,3,11,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step145558 : Forces 13 101 11 [1,4,0,6,9,7,10,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step224475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224477⟩, True.intro⟩, step224478⟩, True.intro⟩
  decide +kernel

theorem step145559 : Forces 13 101 11 [1,4,0,6,9,7,0,8,10,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x19316a18b48c5a0a92730839439c834518828c2),(294,p 0x3262d431692239cc24318818c2),(295,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step145560 : Forces 13 101 11 [1,4,0,6,9,7,0,8,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step84520 : Forces 13 101 10 [1,4,0,6,9,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145558⟩, True.intro⟩, step145559⟩, True.intro⟩, step145560⟩, True.intro⟩
  decide +kernel

theorem step145561 : Forces 13 101 11 [1,4,0,6,0,7,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step145562 : Forces 13 101 11 [1,4,10,6,0,7,9,8,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step145563 : Forces 13 101 11 [1,4,0,6,10,7,9,8,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step145564 : Forces 13 101 11 [1,4,0,6,0,7,9,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step224479 : Forces 13 101 12 [1,4,0,6,0,7,9,8,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step224480 : Forces 13 101 12 [1,4,11,6,0,7,9,8,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step224481 : Forces 13 101 12 [1,4,0,6,11,7,9,8,0,3,10,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step224482 : Forces 13 101 12 [1,4,0,6,0,7,9,8,11,3,10,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step145565 : Forces 13 101 11 [1,4,0,6,0,7,9,8,0,3,10,2] [] Required := by
  refine splitGap ?_ step224479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224480⟩, True.intro⟩, step224481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84521 : Forces 13 101 10 [1,4,0,6,0,7,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145562⟩, True.intro⟩, step145563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145564⟩, True.intro⟩, step145565⟩, True.intro⟩
  decide +kernel

theorem step84522 : Forces 13 101 10 [1,4,0,6,0,7,0,8,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step145566 : Forces 13 101 11 [1,4,0,6,0,7,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step145567 : Forces 13 101 11 [1,4,10,6,0,7,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step386934 : Forces 13 101 14 [1,4,0,6,10,7,0,8,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step386935 : Forces 13 101 14 [1,4,13,6,10,7,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step440855 : Forces 13 101 16 [1,4,0,6,10,7,13,8,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440856 : Forces 13 101 16 [1,4,15,6,10,7,13,8,0,3,9,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step440857 : Forces 13 101 16 [1,4,0,6,10,7,13,8,15,3,9,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step423646 : Forces 13 101 15 [1,4,0,6,10,7,13,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step440855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386936 : Forces 13 101 14 [1,4,0,6,10,7,13,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423646
  decide +kernel

theorem step386937 : Forces 13 101 14 [1,4,0,6,10,7,0,8,13,3,9,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step317958 : Forces 13 101 13 [1,4,0,6,10,7,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step386934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386936⟩, True.intro⟩, step386937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224483 : Forces 13 101 12 [1,4,0,6,10,7,0,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317958
  decide +kernel

theorem step145568 : Forces 13 101 11 [1,4,0,6,10,7,0,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224483
  decide +kernel

theorem step386938 : Forces 13 101 14 [1,4,0,6,0,7,10,8,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step386939 : Forces 13 101 14 [1,4,13,6,0,7,10,8,0,3,9,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step440858 : Forces 13 101 16 [1,4,0,6,13,7,10,8,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440859 : Forces 13 101 16 [1,4,15,6,13,7,10,8,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step440860 : Forces 13 101 16 [1,4,0,6,13,7,10,8,15,3,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step423647 : Forces 13 101 15 [1,4,0,6,13,7,10,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step440858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386940 : Forces 13 101 14 [1,4,0,6,13,7,10,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423647
  decide +kernel

theorem step386941 : Forces 13 101 14 [1,4,0,6,0,7,10,8,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step317959 : Forces 13 101 13 [1,4,0,6,0,7,10,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step386938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386939⟩, True.intro⟩, step386940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224484 : Forces 13 101 12 [1,4,0,6,0,7,10,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317959
  decide +kernel

theorem step145569 : Forces 13 101 11 [1,4,0,6,0,7,10,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224484
  decide +kernel

theorem step145570 : Forces 13 101 11 [1,4,0,6,0,7,0,8,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84523 : Forces 13 101 10 [1,4,0,6,0,7,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step145566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145567⟩, True.intro⟩, step145568⟩, True.intro⟩, step145569⟩, True.intro⟩, step145570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40716 : Forces 13 101 9 [1,4,0,6,0,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84519⟩, True.intro⟩, step84520⟩, True.intro⟩, step84521⟩, True.intro⟩, step84522⟩, True.intro⟩, step84523⟩, True.intro⟩
  decide +kernel

theorem step84524 : Forces 13 101 10 [1,4,0,6,0,7,0,0,8,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84525 : Forces 13 101 10 [1,4,9,6,0,7,0,0,8,3,0,2] [] Required := by
  refine priced 9999 [(139,p 0x3262d4316932a94730f1ca40c51862883142),(139,p 0x3262d431692aa92730f1ca40c51862883142),(278,p 0xc98b50c5a4aaa49cc3c62902946),(138,p 0xc98b50c5a4aa649cc3c62902946),(1389,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step84526 : Forces 13 101 10 [1,4,0,6,9,7,0,0,8,3,0,2] [] Required := by
  refine priced 10000 [(385,p 0x3262d4316932a94730839439c834518828c2),(384,p 0x3262d431692a990730739439c824418820c2),(385,p 0x19316a18b49544739839ca24418820c2),(384,p 0x19316a18b49544739839ca24318818c2)] ?_
  decide +kernel

theorem step84527 : Forces 13 101 10 [1,4,0,6,0,7,9,0,8,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step84528 : Forces 13 101 10 [1,4,0,6,0,7,0,9,8,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step84529 : Forces 13 101 10 [1,4,0,6,0,7,0,0,8,3,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step40717 : Forces 13 101 9 [1,4,0,6,0,7,0,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step84524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84525⟩, True.intro⟩, step84526⟩, True.intro⟩, step84527⟩, step84528⟩, True.intro⟩, True.intro⟩, step84529⟩, True.intro⟩
  decide +kernel

theorem step84530 : Forces 13 101 10 [1,4,0,6,0,7,0,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84531 : Forces 13 101 10 [1,4,9,6,0,7,0,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step84532 : Forces 13 101 10 [1,4,0,6,9,7,0,0,0,3,8,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step317960 : Forces 13 101 13 [1,4,0,6,0,7,9,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step317961 : Forces 13 101 13 [1,4,12,6,0,7,9,0,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step423648 : Forces 13 101 15 [1,4,0,6,12,7,9,0,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step423649 : Forces 13 101 15 [1,4,14,6,12,7,9,0,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step440861 : Forces 13 101 16 [1,4,0,6,12,7,9,14,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440862 : Forces 13 101 16 [1,4,15,6,12,7,9,14,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step440863 : Forces 13 101 16 [1,4,0,6,12,7,9,14,15,3,8,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step423650 : Forces 13 101 15 [1,4,0,6,12,7,9,14,0,3,8,2] [] Required := by
  refine splitGap ?_ step440861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423651 : Forces 13 101 15 [1,4,0,6,12,7,9,0,14,3,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step386942 : Forces 13 101 14 [1,4,0,6,12,7,9,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step423648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423650⟩, step423651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317962 : Forces 13 101 13 [1,4,0,6,12,7,9,0,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386942
  decide +kernel

theorem step423652 : Forces 13 101 15 [1,4,0,6,0,7,9,12,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423653 : Forces 13 101 15 [1,4,14,6,0,7,9,12,0,3,8,2] [] Required := by
  refine priced 5 [(1,p 0x1925281e3148)] ?_
  decide +kernel

theorem step423654 : Forces 13 101 15 [1,4,0,6,14,7,9,12,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step440864 : Forces 13 101 16 [1,4,0,6,0,7,9,12,14,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step440865 : Forces 13 101 16 [1,4,15,6,0,7,9,12,14,3,8,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step440866 : Forces 13 101 16 [1,4,0,6,15,7,9,12,14,3,8,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step423655 : Forces 13 101 15 [1,4,0,6,0,7,9,12,14,3,8,2] [] Required := by
  refine splitGap ?_ step440864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440865⟩, True.intro⟩, step440866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386943 : Forces 13 101 14 [1,4,0,6,0,7,9,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step423652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423653⟩, True.intro⟩, step423654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317963 : Forces 13 101 13 [1,4,0,6,0,7,9,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386943
  decide +kernel

theorem step317964 : Forces 13 101 13 [1,4,0,6,0,7,9,0,12,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step224485 : Forces 13 101 12 [1,4,0,6,0,7,9,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step317960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317961⟩, True.intro⟩, step317962⟩, True.intro⟩, True.intro⟩, step317963⟩, step317964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145571 : Forces 13 101 11 [1,4,0,6,0,7,9,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224485
  decide +kernel

theorem step84533 : Forces 13 101 10 [1,4,0,6,0,7,9,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145571
  decide +kernel

theorem step317965 : Forces 13 101 13 [1,4,0,6,0,7,0,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step317966 : Forces 13 101 13 [1,4,12,6,0,7,0,9,0,3,8,2] [] Required := by
  refine priced 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] ?_
  decide +kernel

theorem step423656 : Forces 13 101 15 [1,4,0,6,12,7,0,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423657 : Forces 13 101 15 [1,4,14,6,12,7,0,9,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step440867 : Forces 13 101 16 [1,4,0,6,12,7,14,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440868 : Forces 13 101 16 [1,4,15,6,12,7,14,9,0,3,8,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step440869 : Forces 13 101 16 [1,4,0,6,12,7,14,9,15,3,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step423658 : Forces 13 101 15 [1,4,0,6,12,7,14,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step440867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423659 : Forces 13 101 15 [1,4,0,6,12,7,0,9,14,3,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step386944 : Forces 13 101 14 [1,4,0,6,12,7,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423658⟩, True.intro⟩, step423659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317967 : Forces 13 101 13 [1,4,0,6,12,7,0,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386944
  decide +kernel

theorem step423660 : Forces 13 101 15 [1,4,0,6,0,7,12,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423661 : Forces 13 101 15 [1,4,14,6,0,7,12,9,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step423662 : Forces 13 101 15 [1,4,0,6,14,7,12,9,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step423663 : Forces 13 101 15 [1,4,0,6,0,7,12,9,14,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step386945 : Forces 13 101 14 [1,4,0,6,0,7,12,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423661⟩, True.intro⟩, step423662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317968 : Forces 13 101 13 [1,4,0,6,0,7,12,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386945
  decide +kernel

theorem step317969 : Forces 13 101 13 [1,4,0,6,0,7,0,9,12,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step224486 : Forces 13 101 12 [1,4,0,6,0,7,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step317965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317966⟩, True.intro⟩, step317967⟩, True.intro⟩, step317968⟩, True.intro⟩, step317969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145572 : Forces 13 101 11 [1,4,0,6,0,7,0,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224486
  decide +kernel

theorem step84534 : Forces 13 101 10 [1,4,0,6,0,7,0,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145572
  decide +kernel

theorem step84535 : Forces 13 101 10 [1,4,0,6,0,7,0,0,9,3,8,2] [] Required := by
  refine priced 25 [(1,p 0x65524e61e39482c418820c2),(3,p 0x5531ce61e314824418820c2),(1,p 0x739c294a),(2,p 0x294a)] ?_
  decide +kernel

theorem step40718 : Forces 13 101 9 [1,4,0,6,0,7,0,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step84530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84531⟩, True.intro⟩, step84532⟩, True.intro⟩, step84533⟩, step84534⟩, step84535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18373 : Forces 13 101 8 [1,4,0,6,0,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40713⟩, True.intro⟩, step40714⟩, True.intro⟩, step40715⟩, step40716⟩, step40717⟩, True.intro⟩, step40718⟩, True.intro⟩
  decide +kernel

end Pure13L101
