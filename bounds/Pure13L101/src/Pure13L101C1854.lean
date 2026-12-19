import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45606 : Forces 13 101 9 [2,1,0,0,7,0,0,0,0,6,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45607 : Forces 13 101 9 [2,1,8,0,7,0,0,0,0,6,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step45608 : Forces 13 101 9 [2,1,0,8,7,0,0,0,0,6,5,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step45609 : Forces 13 101 9 [2,1,0,0,7,8,0,0,0,6,5,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step157429 : Forces 13 101 11 [2,1,0,0,7,0,8,0,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step157430 : Forces 13 101 11 [2,1,10,0,7,0,8,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step335645 : Forces 13 101 13 [2,1,0,10,7,0,8,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step335646 : Forces 13 101 13 [2,1,12,10,7,0,8,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step335647 : Forces 13 101 13 [2,1,0,10,7,12,8,0,0,6,5,4] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step397077 : Forces 13 101 14 [2,1,0,10,7,0,8,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397078 : Forces 13 101 14 [2,1,13,10,7,0,8,12,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x29291e318a)] ?_
  decide +kernel

theorem step397079 : Forces 13 101 14 [2,1,0,10,7,13,8,12,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step429536 : Forces 13 101 15 [2,1,0,10,7,0,8,12,13,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429537 : Forces 13 101 15 [2,1,14,10,7,0,8,12,13,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429538 : Forces 13 101 15 [2,1,0,10,7,14,8,12,13,6,5,4] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step397080 : Forces 13 101 14 [2,1,0,10,7,0,8,12,13,6,5,4] [] Required := by
  refine splitGap ?_ step429536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429537⟩, True.intro⟩, True.intro⟩, step429538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335648 : Forces 13 101 13 [2,1,0,10,7,0,8,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step397077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397078⟩, True.intro⟩, True.intro⟩, step397079⟩, True.intro⟩, True.intro⟩, step397080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397081 : Forces 13 101 14 [2,1,0,10,7,0,8,0,12,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step397082 : Forces 13 101 14 [2,1,13,10,7,0,8,0,12,6,5,4] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step397083 : Forces 13 101 14 [2,1,0,10,7,13,8,0,12,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x22420e1c318818c2)] ?_
  decide +kernel

theorem step429539 : Forces 13 101 15 [2,1,0,10,7,0,8,13,12,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429540 : Forces 13 101 15 [2,1,14,10,7,0,8,13,12,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429541 : Forces 13 101 15 [2,1,0,10,7,14,8,13,12,6,5,4] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step397084 : Forces 13 101 14 [2,1,0,10,7,0,8,13,12,6,5,4] [] Required := by
  refine splitGap ?_ step429539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429540⟩, True.intro⟩, True.intro⟩, step429541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335649 : Forces 13 101 13 [2,1,0,10,7,0,8,0,12,6,5,4] [] Required := by
  refine splitGap ?_ step397081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397082⟩, True.intro⟩, True.intro⟩, step397083⟩, True.intro⟩, step397084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240182 : Forces 13 101 12 [2,1,0,10,7,0,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step335645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335646⟩, True.intro⟩, True.intro⟩, step335647⟩, True.intro⟩, step335648⟩, step335649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157431 : Forces 13 101 11 [2,1,0,10,7,0,8,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240182
  decide +kernel

theorem step157432 : Forces 13 101 11 [2,1,0,0,7,10,8,0,0,6,5,4] [] Required := by
  refine priced 10000 [(1111,p 0x32990838b1c318818c2),(2222,p 0x2a890838b1c318818c2),(2223,p 0x84202108)] ?_
  decide +kernel

theorem step335650 : Forces 13 101 13 [2,1,0,0,7,0,8,10,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step335651 : Forces 13 101 13 [2,1,12,0,7,0,8,10,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397085 : Forces 13 101 14 [2,1,0,12,7,0,8,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397086 : Forces 13 101 14 [2,1,13,12,7,0,8,10,0,6,5,4] [] Required := by
  refine priced 10000 [(1667,p 0x1725281e318a),(1666,p 0x29291e318a)] ?_
  decide +kernel

theorem step429542 : Forces 13 101 15 [2,1,0,12,7,13,8,10,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429543 : Forces 13 101 15 [2,1,14,12,7,13,8,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429544 : Forces 13 101 15 [2,1,0,12,7,13,8,10,14,6,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step397087 : Forces 13 101 14 [2,1,0,12,7,13,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step429542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397088 : Forces 13 101 14 [2,1,0,12,7,0,8,10,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step335652 : Forces 13 101 13 [2,1,0,12,7,0,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step397085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397086⟩, True.intro⟩, True.intro⟩, step397087⟩, True.intro⟩, True.intro⟩, step397088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335653 : Forces 13 101 13 [2,1,0,0,7,12,8,10,0,6,5,4] [] Required := by
  refine priced 10000 [(1667,p 0xb92940b1c318818c2),(1666,p 0x14948b1c318818c2)] ?_
  decide +kernel

theorem step335654 : Forces 13 101 13 [2,1,0,0,7,0,8,10,12,6,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step240183 : Forces 13 101 12 [2,1,0,0,7,0,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step335650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335651⟩, step335652⟩, True.intro⟩, step335653⟩, True.intro⟩, True.intro⟩, step335654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157433 : Forces 13 101 11 [2,1,0,0,7,0,8,10,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240183
  decide +kernel

theorem step157434 : Forces 13 101 11 [2,1,0,0,7,0,8,0,10,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93754 : Forces 13 101 10 [2,1,0,0,7,0,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step157429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157430⟩, step157431⟩, True.intro⟩, step157432⟩, True.intro⟩, step157433⟩, step157434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45610 : Forces 13 101 9 [2,1,0,0,7,0,8,0,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step93754
  decide +kernel

theorem step157435 : Forces 13 101 11 [2,1,0,0,7,0,0,8,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step157436 : Forces 13 101 11 [2,1,10,0,7,0,0,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step335655 : Forces 13 101 13 [2,1,0,10,7,0,0,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step335656 : Forces 13 101 13 [2,1,12,10,7,0,0,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397089 : Forces 13 101 14 [2,1,0,10,7,12,0,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397090 : Forces 13 101 14 [2,1,13,10,7,12,0,8,0,6,5,4] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step429545 : Forces 13 101 15 [2,1,0,10,7,12,13,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429546 : Forces 13 101 15 [2,1,14,10,7,12,13,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429547 : Forces 13 101 15 [2,1,0,10,7,12,13,8,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step397091 : Forces 13 101 14 [2,1,0,10,7,12,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step429545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397092 : Forces 13 101 14 [2,1,0,10,7,12,0,8,13,6,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step335657 : Forces 13 101 13 [2,1,0,10,7,12,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step397089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397091⟩, True.intro⟩, step397092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397093 : Forces 13 101 14 [2,1,0,10,7,0,12,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397094 : Forces 13 101 14 [2,1,13,10,7,0,12,8,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x1525281a318a)] ?_
  decide +kernel

theorem step397095 : Forces 13 101 14 [2,1,0,10,7,13,12,8,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step397096 : Forces 13 101 14 [2,1,0,10,7,0,12,8,13,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x44731431882c518828c2)] ?_
  decide +kernel

theorem step335658 : Forces 13 101 13 [2,1,0,10,7,0,12,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step397093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397094⟩, True.intro⟩, True.intro⟩, step397095⟩, True.intro⟩, True.intro⟩, step397096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335659 : Forces 13 101 13 [2,1,0,10,7,0,0,8,12,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step240184 : Forces 13 101 12 [2,1,0,10,7,0,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step335655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335656⟩, True.intro⟩, True.intro⟩, step335657⟩, step335658⟩, True.intro⟩, step335659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157437 : Forces 13 101 11 [2,1,0,10,7,0,0,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240184
  decide +kernel

theorem step335660 : Forces 13 101 13 [2,1,0,0,7,10,0,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step335661 : Forces 13 101 13 [2,1,12,0,7,10,0,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397097 : Forces 13 101 14 [2,1,0,12,7,10,0,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397098 : Forces 13 101 14 [2,1,13,12,7,10,0,8,0,6,5,4] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step429548 : Forces 13 101 15 [2,1,0,12,7,10,13,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429549 : Forces 13 101 15 [2,1,14,12,7,10,13,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429550 : Forces 13 101 15 [2,1,0,12,7,10,13,8,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step397099 : Forces 13 101 14 [2,1,0,12,7,10,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step429548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397100 : Forces 13 101 14 [2,1,0,12,7,10,0,8,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step335662 : Forces 13 101 13 [2,1,0,12,7,10,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step397097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397099⟩, True.intro⟩, step397100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335663 : Forces 13 101 13 [2,1,0,0,7,10,12,8,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step335664 : Forces 13 101 13 [2,1,0,0,7,10,0,8,12,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step240185 : Forces 13 101 12 [2,1,0,0,7,10,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step335660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335661⟩, step335662⟩, True.intro⟩, True.intro⟩, step335663⟩, True.intro⟩, step335664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157438 : Forces 13 101 11 [2,1,0,0,7,10,0,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240185
  decide +kernel

theorem step335665 : Forces 13 101 13 [2,1,0,0,7,0,10,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step335666 : Forces 13 101 13 [2,1,12,0,7,0,10,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397101 : Forces 13 101 14 [2,1,0,12,7,0,10,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397102 : Forces 13 101 14 [2,1,13,12,7,0,10,8,0,6,5,4] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step429551 : Forces 13 101 15 [2,1,0,12,7,13,10,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429552 : Forces 13 101 15 [2,1,14,12,7,13,10,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429553 : Forces 13 101 15 [2,1,0,12,7,13,10,8,14,6,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step397103 : Forces 13 101 14 [2,1,0,12,7,13,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step429551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397104 : Forces 13 101 14 [2,1,0,12,7,0,10,8,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step335667 : Forces 13 101 13 [2,1,0,12,7,0,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step397101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397102⟩, True.intro⟩, True.intro⟩, step397103⟩, True.intro⟩, True.intro⟩, step397104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335668 : Forces 13 101 13 [2,1,0,0,7,12,10,8,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step335669 : Forces 13 101 13 [2,1,0,0,7,0,10,8,12,6,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step240186 : Forces 13 101 12 [2,1,0,0,7,0,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step335665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335666⟩, step335667⟩, True.intro⟩, step335668⟩, True.intro⟩, True.intro⟩, step335669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157439 : Forces 13 101 11 [2,1,0,0,7,0,10,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240186
  decide +kernel

theorem step157440 : Forces 13 101 11 [2,1,0,0,7,0,0,8,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93755 : Forces 13 101 10 [2,1,0,0,7,0,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step157435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157436⟩, step157437⟩, True.intro⟩, step157438⟩, step157439⟩, True.intro⟩, step157440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45611 : Forces 13 101 9 [2,1,0,0,7,0,0,8,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step93755
  decide +kernel

theorem step45612 : Forces 13 101 9 [2,1,0,0,7,0,0,0,8,6,5,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20083 : Forces 13 101 8 [2,1,0,0,7,0,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step45606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45607⟩, step45608⟩, True.intro⟩, step45609⟩, step45610⟩, step45611⟩, step45612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45613 : Forces 13 101 9 [2,1,0,0,0,7,0,0,0,6,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45614 : Forces 13 101 9 [2,1,8,0,0,7,0,0,0,6,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step45615 : Forces 13 101 9 [2,1,0,8,0,7,0,0,0,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step45616 : Forces 13 101 9 [2,1,0,0,8,7,0,0,0,6,5,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step45617 : Forces 13 101 9 [2,1,0,0,0,7,8,0,0,6,5,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step157441 : Forces 13 101 11 [2,1,0,0,0,7,0,8,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157442 : Forces 13 101 11 [2,1,10,0,0,7,0,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step335670 : Forces 13 101 13 [2,1,0,10,0,7,0,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step335671 : Forces 13 101 13 [2,1,12,10,0,7,0,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397105 : Forces 13 101 14 [2,1,0,10,12,7,0,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397106 : Forces 13 101 14 [2,1,13,10,12,7,0,8,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x3262504c839839ca),(3,p 0x39ce)] ?_
  decide +kernel

theorem step429554 : Forces 13 101 15 [2,1,0,10,12,7,13,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429555 : Forces 13 101 15 [2,1,14,10,12,7,13,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429556 : Forces 13 101 15 [2,1,0,10,12,7,13,8,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step397107 : Forces 13 101 14 [2,1,0,10,12,7,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step429554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397108 : Forces 13 101 14 [2,1,0,10,12,7,0,8,13,6,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step335672 : Forces 13 101 13 [2,1,0,10,12,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step397105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397107⟩, True.intro⟩, step397108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397109 : Forces 13 101 14 [2,1,0,10,0,7,12,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397110 : Forces 13 101 14 [2,1,13,10,0,7,12,8,0,6,5,4] [] Required := by
  refine priced 5 [(1,p 0x1925281a3148)] ?_
  decide +kernel

theorem step397111 : Forces 13 101 14 [2,1,0,10,13,7,12,8,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step397112 : Forces 13 101 14 [2,1,0,10,0,7,12,8,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step335673 : Forces 13 101 13 [2,1,0,10,0,7,12,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step397109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397110⟩, True.intro⟩, step397111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335674 : Forces 13 101 13 [2,1,0,10,0,7,0,8,12,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step240187 : Forces 13 101 12 [2,1,0,10,0,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step335670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335671⟩, True.intro⟩, step335672⟩, True.intro⟩, step335673⟩, True.intro⟩, step335674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157443 : Forces 13 101 11 [2,1,0,10,0,7,0,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240187
  decide +kernel

theorem step335675 : Forces 13 101 13 [2,1,0,0,10,7,0,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step335676 : Forces 13 101 13 [2,1,12,0,10,7,0,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397113 : Forces 13 101 14 [2,1,0,12,10,7,0,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397114 : Forces 13 101 14 [2,1,13,12,10,7,0,8,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x3262504c839839ca),(3,p 0x39ce)] ?_
  decide +kernel

theorem step429557 : Forces 13 101 15 [2,1,0,12,10,7,13,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429558 : Forces 13 101 15 [2,1,14,12,10,7,13,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429559 : Forces 13 101 15 [2,1,0,12,10,7,13,8,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step397115 : Forces 13 101 14 [2,1,0,12,10,7,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step429557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397116 : Forces 13 101 14 [2,1,0,12,10,7,0,8,13,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step335677 : Forces 13 101 13 [2,1,0,12,10,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step397113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397115⟩, True.intro⟩, step397116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335678 : Forces 13 101 13 [2,1,0,0,10,7,12,8,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step335679 : Forces 13 101 13 [2,1,0,0,10,7,0,8,12,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step240188 : Forces 13 101 12 [2,1,0,0,10,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step335675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335676⟩, step335677⟩, True.intro⟩, True.intro⟩, step335678⟩, True.intro⟩, step335679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157444 : Forces 13 101 11 [2,1,0,0,10,7,0,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240188
  decide +kernel

theorem step157445 : Forces 13 101 11 [2,1,0,0,0,7,10,8,0,6,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a503491c318818c2),(3334,p 0x162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step157446 : Forces 13 101 11 [2,1,0,0,0,7,0,8,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93756 : Forces 13 101 10 [2,1,0,0,0,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step157441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157442⟩, step157443⟩, step157444⟩, True.intro⟩, step157445⟩, True.intro⟩, step157446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45618 : Forces 13 101 9 [2,1,0,0,0,7,0,8,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step93756
  decide +kernel

theorem step45619 : Forces 13 101 9 [2,1,0,0,0,7,0,0,8,6,5,4] [] Required := by
  refine priced 10001 [(484,p 0xba641cc3cf24418820c2),(161,p 0xba241cc3cd24418820c2),(161,p 0xaa241cc3cd24418820c2),(323,p 0xaa241cc3cd24418818c2),(323,p 0xaa239cc3cd24418818c2),(161,p 0x9a239cc3cd1c318818c2),(484,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20084 : Forces 13 101 8 [2,1,0,0,0,7,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step45613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45614⟩, step45615⟩, step45616⟩, True.intro⟩, step45617⟩, step45618⟩, step45619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
