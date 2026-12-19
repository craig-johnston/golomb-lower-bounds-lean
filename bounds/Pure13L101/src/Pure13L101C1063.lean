import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34634 : Forces 13 101 9 [1,0,3,0,0,0,0,5,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step34635 : Forces 13 101 9 [1,8,3,0,0,0,0,5,0,7,4,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step34636 : Forces 13 101 9 [1,0,3,8,0,0,0,5,0,7,4,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step73954 : Forces 13 101 10 [1,0,3,0,8,0,0,5,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73955 : Forces 13 101 10 [1,9,3,0,8,0,0,5,0,7,4,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73956 : Forces 13 101 10 [1,0,3,9,8,0,0,5,0,7,4,2] [] Required := by
  refine priced 20 [(2,p 0xc989413448314318818c3162882),(1,p 0x264a5044f18c50e1882)] ?_
  decide +kernel

theorem step133471 : Forces 13 101 11 [1,0,3,0,8,9,0,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step133472 : Forces 13 101 11 [1,10,3,0,8,9,0,5,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step133473 : Forces 13 101 11 [1,0,3,10,8,9,0,5,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step301644 : Forces 13 101 13 [1,0,3,0,8,9,10,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step301645 : Forces 13 101 13 [1,12,3,0,8,9,10,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step301646 : Forces 13 101 13 [1,0,3,12,8,9,10,5,0,7,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step301647 : Forces 13 101 13 [1,0,3,0,8,9,10,5,12,7,4,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step209496 : Forces 13 101 12 [1,0,3,0,8,9,10,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step301644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301645⟩, True.intro⟩, step301646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133474 : Forces 13 101 11 [1,0,3,0,8,9,10,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step209496
  decide +kernel

theorem step133475 : Forces 13 101 11 [1,0,3,0,8,9,0,5,10,7,4,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step73957 : Forces 13 101 10 [1,0,3,0,8,9,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step133471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133472⟩, True.intro⟩, step133473⟩, True.intro⟩, True.intro⟩, step133474⟩, True.intro⟩, step133475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133476 : Forces 13 101 11 [1,0,3,0,8,0,9,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step133477 : Forces 13 101 11 [1,10,3,0,8,0,9,5,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step133478 : Forces 13 101 11 [1,0,3,10,8,0,9,5,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step301648 : Forces 13 101 13 [1,0,3,0,8,10,9,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step301649 : Forces 13 101 13 [1,12,3,0,8,10,9,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step301650 : Forces 13 101 13 [1,0,3,12,8,10,9,5,0,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step301651 : Forces 13 101 13 [1,0,3,0,8,10,9,5,12,7,4,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step209497 : Forces 13 101 12 [1,0,3,0,8,10,9,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step301648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301649⟩, True.intro⟩, step301650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133479 : Forces 13 101 11 [1,0,3,0,8,10,9,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step209497
  decide +kernel

theorem step133480 : Forces 13 101 11 [1,0,3,0,8,0,9,5,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73958 : Forces 13 101 10 [1,0,3,0,8,0,9,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step133476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133477⟩, True.intro⟩, step133478⟩, True.intro⟩, step133479⟩, True.intro⟩, True.intro⟩, step133480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73959 : Forces 13 101 10 [1,0,3,0,8,0,0,5,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step34637 : Forces 13 101 9 [1,0,3,0,8,0,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step73954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73955⟩, True.intro⟩, step73956⟩, True.intro⟩, step73957⟩, step73958⟩, True.intro⟩, step73959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73960 : Forces 13 101 10 [1,0,3,0,0,8,0,5,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step73961 : Forces 13 101 10 [1,9,3,0,0,8,0,5,0,7,4,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step133481 : Forces 13 101 11 [1,0,3,9,0,8,0,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step133482 : Forces 13 101 11 [1,10,3,9,0,8,0,5,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step133483 : Forces 13 101 11 [1,0,3,9,10,8,0,5,0,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step417804 : Forces 13 101 15 [1,0,3,9,0,8,10,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step417805 : Forces 13 101 15 [1,14,3,9,0,8,10,5,0,7,4,2] [] Required := by
  refine collision 0 2 6 8 15 ?_
  decide +kernel

theorem step417806 : Forces 13 101 15 [1,0,3,9,14,8,10,5,0,7,4,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step417807 : Forces 13 101 15 [1,0,3,9,0,8,10,5,14,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step376353 : Forces 13 101 14 [1,0,3,9,0,8,10,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step417804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step417805⟩, True.intro⟩, True.intro⟩, step417806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301652 : Forces 13 101 13 [1,0,3,9,0,8,10,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step376353
  decide +kernel

theorem step209498 : Forces 13 101 12 [1,0,3,9,0,8,10,5,0,7,4,2] [] Required := by
  refine advance 2 4 ?_ step301652
  decide +kernel

theorem step133484 : Forces 13 101 11 [1,0,3,9,0,8,10,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step209498
  decide +kernel

theorem step133485 : Forces 13 101 11 [1,0,3,9,0,8,0,5,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step73962 : Forces 13 101 10 [1,0,3,9,0,8,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step133481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133482⟩, True.intro⟩, True.intro⟩, step133483⟩, True.intro⟩, step133484⟩, True.intro⟩, step133485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133486 : Forces 13 101 11 [1,0,3,0,9,8,0,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step133487 : Forces 13 101 11 [1,10,3,0,9,8,0,5,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step133488 : Forces 13 101 11 [1,0,3,10,9,8,0,5,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step301653 : Forces 13 101 13 [1,0,3,0,9,8,10,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step301654 : Forces 13 101 13 [1,12,3,0,9,8,10,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step301655 : Forces 13 101 13 [1,0,3,12,9,8,10,5,0,7,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step301656 : Forces 13 101 13 [1,0,3,0,9,8,10,5,12,7,4,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step209499 : Forces 13 101 12 [1,0,3,0,9,8,10,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step301653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301654⟩, True.intro⟩, step301655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133489 : Forces 13 101 11 [1,0,3,0,9,8,10,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step209499
  decide +kernel

theorem step133490 : Forces 13 101 11 [1,0,3,0,9,8,0,5,10,7,4,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step73963 : Forces 13 101 10 [1,0,3,0,9,8,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step133486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133487⟩, True.intro⟩, step133488⟩, True.intro⟩, True.intro⟩, step133489⟩, True.intro⟩, step133490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133491 : Forces 13 101 11 [1,0,3,0,0,8,9,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step133492 : Forces 13 101 11 [1,10,3,0,0,8,9,5,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step133493 : Forces 13 101 11 [1,0,3,10,0,8,9,5,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step301657 : Forces 13 101 13 [1,0,3,0,10,8,9,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step301658 : Forces 13 101 13 [1,12,3,0,10,8,9,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step301659 : Forces 13 101 13 [1,0,3,12,10,8,9,5,0,7,4,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step301660 : Forces 13 101 13 [1,0,3,0,10,8,9,5,12,7,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step209500 : Forces 13 101 12 [1,0,3,0,10,8,9,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step301657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301658⟩, True.intro⟩, step301659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133494 : Forces 13 101 11 [1,0,3,0,10,8,9,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step209500
  decide +kernel

theorem step133495 : Forces 13 101 11 [1,0,3,0,0,8,9,5,10,7,4,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step73964 : Forces 13 101 10 [1,0,3,0,0,8,9,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step133491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133492⟩, True.intro⟩, step133493⟩, step133494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73965 : Forces 13 101 10 [1,0,3,0,0,8,0,5,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step34638 : Forces 13 101 9 [1,0,3,0,0,8,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step73960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73961⟩, True.intro⟩, step73962⟩, step73963⟩, True.intro⟩, step73964⟩, True.intro⟩, step73965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34639 : Forces 13 101 9 [1,0,3,0,0,0,8,5,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step34640 : Forces 13 101 9 [1,0,3,0,0,0,0,5,8,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step15451 : Forces 13 101 8 [1,0,3,0,0,0,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step34634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34635⟩, True.intro⟩, step34636⟩, step34637⟩, step34638⟩, step34639⟩, True.intro⟩, step34640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15452 : Forces 13 101 8 [1,0,3,0,0,0,0,0,5,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step15453 : Forces 13 101 8 [1,7,3,0,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249a279a58841842082102),(1666,p 0x89e6962108),(3334,p 0x2279a294a)] ?_
  decide +kernel

theorem step15454 : Forces 13 101 8 [1,0,3,7,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(231,p 0x64c524ca699e394818a3162882),(77,p 0x64c524ca699e314818a3162882),(230,p 0x64c524ba699e314818a3162882),(308,p 0x64c524aa699e314814a3122082),(231,p 0x64c5249a699e314814a3122082),(308,p 0x64c5249a689a314814a3122082),(153,p 0x133cd14a50e1882)] ?_
  decide +kernel

theorem step34641 : Forces 13 101 9 [1,0,3,0,7,0,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step133496 : Forces 13 101 11 [1,8,3,0,7,0,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step133497 : Forces 13 101 11 [1,8,3,10,7,0,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step376354 : Forces 13 101 14 [1,8,3,0,7,10,0,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step376355 : Forces 13 101 14 [1,8,3,13,7,10,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step417808 : Forces 13 101 15 [1,8,3,0,7,10,13,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417809 : Forces 13 101 15 [1,8,3,14,7,10,13,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step438390 : Forces 13 101 16 [1,8,3,0,7,10,13,14,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438391 : Forces 13 101 16 [1,8,3,15,7,10,13,14,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step438392 : Forces 13 101 16 [1,8,3,0,7,10,13,14,5,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step417810 : Forces 13 101 15 [1,8,3,0,7,10,13,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step438390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417811 : Forces 13 101 15 [1,8,3,0,7,10,13,0,5,14,4,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step376356 : Forces 13 101 14 [1,8,3,0,7,10,13,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step417808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417810⟩, True.intro⟩, step417811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417812 : Forces 13 101 15 [1,8,3,0,7,10,0,13,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417813 : Forces 13 101 15 [1,8,3,14,7,10,0,13,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step438393 : Forces 13 101 16 [1,8,3,0,7,10,14,13,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438394 : Forces 13 101 16 [1,8,3,15,7,10,14,13,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438395 : Forces 13 101 16 [1,8,3,0,7,10,14,13,5,15,4,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step417814 : Forces 13 101 15 [1,8,3,0,7,10,14,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step438393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417815 : Forces 13 101 15 [1,8,3,0,7,10,0,13,5,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step376357 : Forces 13 101 14 [1,8,3,0,7,10,0,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step417812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417813⟩, True.intro⟩, True.intro⟩, step417814⟩, True.intro⟩, True.intro⟩, step417815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376358 : Forces 13 101 14 [1,8,3,0,7,10,0,0,5,13,4,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step301661 : Forces 13 101 13 [1,8,3,0,7,10,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step376354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376355⟩, True.intro⟩, True.intro⟩, step376356⟩, step376357⟩, True.intro⟩, step376358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209501 : Forces 13 101 12 [1,8,3,0,7,10,0,0,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301661
  decide +kernel

theorem step133498 : Forces 13 101 11 [1,8,3,0,7,10,0,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209501
  decide +kernel

theorem step133499 : Forces 13 101 11 [1,8,3,0,7,0,10,0,5,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step133500 : Forces 13 101 11 [1,8,3,0,7,0,0,10,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41344731468c41852082902),(1,p 0x19314914a4133c631458a41842082102),(6,p 0x1e318c)] ?_
  decide +kernel

theorem step133501 : Forces 13 101 11 [1,8,3,0,7,0,0,0,5,10,4,2] [] Required := by
  refine priced 20 [(1,p 0x6513c631468c41852082902),(4,p 0x4d13c63142908),(1,p 0x4cf3463142908)] ?_
  decide +kernel

theorem step73966 : Forces 13 101 10 [1,8,3,0,7,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step133496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133497⟩, True.intro⟩, step133498⟩, step133499⟩, step133500⟩, True.intro⟩, step133501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34642 : Forces 13 101 9 [1,8,3,0,7,0,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step73966
  decide +kernel

theorem step34643 : Forces 13 101 9 [1,0,3,8,7,0,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(179,p 0x3262926534c8314398818c3162882),(516,p 0x193149329a6418a1cc4162882),(22,p 0x193149329a2398a18c4162882),(180,p 0x193149269a2398a18c4162882),(269,p 0x193149269a2398a18c4122082),(22,p 0x1931492699e318a18c4122082),(157,p 0x1929492689e318a18c4122082),(23,p 0x3252924d118c6122082)] ?_
  decide +kernel

theorem step73967 : Forces 13 101 10 [1,0,3,0,7,8,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step209502 : Forces 13 101 12 [1,9,3,0,7,8,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step209503 : Forces 13 101 12 [1,9,3,11,7,8,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step417816 : Forces 13 101 15 [1,9,3,0,7,8,11,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417817 : Forces 13 101 15 [1,9,3,14,7,8,11,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step417818 : Forces 13 101 15 [1,9,3,0,7,8,11,14,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step417819 : Forces 13 101 15 [1,9,3,0,7,8,11,0,5,14,4,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step376359 : Forces 13 101 14 [1,9,3,0,7,8,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step417816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417818⟩, True.intro⟩, step417819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301662 : Forces 13 101 13 [1,9,3,0,7,8,11,0,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376359
  decide +kernel

theorem step209504 : Forces 13 101 12 [1,9,3,0,7,8,11,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301662
  decide +kernel

theorem step417820 : Forces 13 101 15 [1,9,3,0,7,8,0,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417821 : Forces 13 101 15 [1,9,3,14,7,8,0,11,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step449890 : Forces 13 101 18 [1,9,3,0,7,8,14,11,5,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449891 : Forces 13 101 18 [1,9,3,17,7,8,14,11,5,0,4,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step449892 : Forces 13 101 18 [1,9,3,0,7,8,14,11,5,17,4,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step446585 : Forces 13 101 17 [1,9,3,0,7,8,14,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step449890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438396 : Forces 13 101 16 [1,9,3,0,7,8,14,11,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step446585
  decide +kernel

theorem step417822 : Forces 13 101 15 [1,9,3,0,7,8,14,11,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438396
  decide +kernel

theorem step417823 : Forces 13 101 15 [1,9,3,0,7,8,0,11,5,14,4,2] [] Required := by
  refine priced 2 [(1,p 0xf1ce6122106)] ?_
  decide +kernel

theorem step376360 : Forces 13 101 14 [1,9,3,0,7,8,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step417820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417821⟩, True.intro⟩, True.intro⟩, step417822⟩, True.intro⟩, True.intro⟩, step417823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301663 : Forces 13 101 13 [1,9,3,0,7,8,0,11,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376360
  decide +kernel

theorem step209505 : Forces 13 101 12 [1,9,3,0,7,8,0,11,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301663
  decide +kernel

theorem step209506 : Forces 13 101 12 [1,9,3,0,7,8,0,0,5,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step133502 : Forces 13 101 11 [1,9,3,0,7,8,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step209502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209503⟩, True.intro⟩, True.intro⟩, step209504⟩, step209505⟩, True.intro⟩, step209506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73968 : Forces 13 101 10 [1,9,3,0,7,8,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133502
  decide +kernel

theorem step73969 : Forces 13 101 10 [1,0,3,9,7,8,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step133503 : Forces 13 101 11 [1,0,3,0,7,8,9,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step301664 : Forces 13 101 13 [1,10,3,0,7,8,9,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301665 : Forces 13 101 13 [1,10,3,12,7,8,9,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step301666 : Forces 13 101 13 [1,10,3,0,7,8,9,12,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step301667 : Forces 13 101 13 [1,10,3,0,7,8,9,0,5,12,4,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step209507 : Forces 13 101 12 [1,10,3,0,7,8,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step301664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301666⟩, True.intro⟩, step301667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133504 : Forces 13 101 11 [1,10,3,0,7,8,9,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209507
  decide +kernel

theorem step133505 : Forces 13 101 11 [1,0,3,10,7,8,9,0,5,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step133506 : Forces 13 101 11 [1,0,3,0,7,8,9,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step133507 : Forces 13 101 11 [1,0,3,0,7,8,9,0,5,10,4,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step73970 : Forces 13 101 10 [1,0,3,0,7,8,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step133503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133504⟩, True.intro⟩, step133505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133506⟩, True.intro⟩, step133507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133508 : Forces 13 101 11 [1,0,3,0,7,8,0,9,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133509 : Forces 13 101 11 [1,10,3,0,7,8,0,9,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step133510 : Forces 13 101 11 [1,0,3,10,7,8,0,9,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step209508 : Forces 13 101 12 [1,0,3,0,7,8,10,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209509 : Forces 13 101 12 [1,11,3,0,7,8,10,9,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step209510 : Forces 13 101 12 [1,0,3,11,7,8,10,9,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step209511 : Forces 13 101 12 [1,0,3,0,7,8,10,9,5,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step133511 : Forces 13 101 11 [1,0,3,0,7,8,10,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step209508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209509⟩, True.intro⟩, step209510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133512 : Forces 13 101 11 [1,0,3,0,7,8,0,9,5,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step73971 : Forces 13 101 10 [1,0,3,0,7,8,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step133508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133509⟩, True.intro⟩, step133510⟩, True.intro⟩, True.intro⟩, step133511⟩, True.intro⟩, True.intro⟩, step133512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73972 : Forces 13 101 10 [1,0,3,0,7,8,0,0,5,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step34644 : Forces 13 101 9 [1,0,3,0,7,8,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step73967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73968⟩, True.intro⟩, step73969⟩, True.intro⟩, True.intro⟩, step73970⟩, step73971⟩, True.intro⟩, step73972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73973 : Forces 13 101 10 [1,0,3,0,7,0,8,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209512 : Forces 13 101 12 [1,9,3,0,7,0,8,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209513 : Forces 13 101 12 [1,9,3,11,7,0,8,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417824 : Forces 13 101 15 [1,9,3,0,7,11,8,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417825 : Forces 13 101 15 [1,9,3,14,7,11,8,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step417826 : Forces 13 101 15 [1,9,3,0,7,11,8,14,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step417827 : Forces 13 101 15 [1,9,3,0,7,11,8,0,5,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step376361 : Forces 13 101 14 [1,9,3,0,7,11,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step417824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417826⟩, True.intro⟩, step417827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301668 : Forces 13 101 13 [1,9,3,0,7,11,8,0,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376361
  decide +kernel

theorem step209514 : Forces 13 101 12 [1,9,3,0,7,11,8,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301668
  decide +kernel

theorem step417828 : Forces 13 101 15 [1,9,3,0,7,0,8,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417829 : Forces 13 101 15 [1,9,3,14,7,0,8,11,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step438397 : Forces 13 101 16 [1,9,3,0,7,14,8,11,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438398 : Forces 13 101 16 [1,9,3,15,7,14,8,11,5,0,4,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step438399 : Forces 13 101 16 [1,9,3,0,7,14,8,11,5,15,4,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step417830 : Forces 13 101 15 [1,9,3,0,7,14,8,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step438397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417831 : Forces 13 101 15 [1,9,3,0,7,0,8,11,5,14,4,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step376362 : Forces 13 101 14 [1,9,3,0,7,0,8,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step417828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417829⟩, True.intro⟩, step417830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301669 : Forces 13 101 13 [1,9,3,0,7,0,8,11,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376362
  decide +kernel

theorem step209515 : Forces 13 101 12 [1,9,3,0,7,0,8,11,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301669
  decide +kernel

theorem step209516 : Forces 13 101 12 [1,9,3,0,7,0,8,0,5,11,4,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step133513 : Forces 13 101 11 [1,9,3,0,7,0,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step209512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209513⟩, True.intro⟩, step209514⟩, True.intro⟩, step209515⟩, True.intro⟩, step209516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73974 : Forces 13 101 10 [1,9,3,0,7,0,8,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133513
  decide +kernel

theorem step73975 : Forces 13 101 10 [1,0,3,9,7,0,8,0,5,0,4,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step133514 : Forces 13 101 11 [1,0,3,0,7,9,8,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step301670 : Forces 13 101 13 [1,10,3,0,7,9,8,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301671 : Forces 13 101 13 [1,10,3,12,7,9,8,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step301672 : Forces 13 101 13 [1,10,3,0,7,9,8,12,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step301673 : Forces 13 101 13 [1,10,3,0,7,9,8,0,5,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step209517 : Forces 13 101 12 [1,10,3,0,7,9,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step301670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301672⟩, True.intro⟩, step301673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133515 : Forces 13 101 11 [1,10,3,0,7,9,8,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209517
  decide +kernel

theorem step133516 : Forces 13 101 11 [1,0,3,10,7,9,8,0,5,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step209518 : Forces 13 101 12 [1,0,3,0,7,9,8,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209519 : Forces 13 101 12 [1,11,3,0,7,9,8,10,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step209520 : Forces 13 101 12 [1,0,3,11,7,9,8,10,5,0,4,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step209521 : Forces 13 101 12 [1,0,3,0,7,9,8,10,5,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step133517 : Forces 13 101 11 [1,0,3,0,7,9,8,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step209518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209519⟩, True.intro⟩, step209520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133518 : Forces 13 101 11 [1,0,3,0,7,9,8,0,5,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step73976 : Forces 13 101 10 [1,0,3,0,7,9,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step133514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133515⟩, True.intro⟩, step133516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133517⟩, True.intro⟩, step133518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133519 : Forces 13 101 11 [1,0,3,0,7,0,8,9,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step133520 : Forces 13 101 11 [1,10,3,0,7,0,8,9,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step133521 : Forces 13 101 11 [1,0,3,10,7,0,8,9,5,0,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step133522 : Forces 13 101 11 [1,0,3,0,7,10,8,9,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step133523 : Forces 13 101 11 [1,0,3,0,7,0,8,9,5,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step73977 : Forces 13 101 10 [1,0,3,0,7,0,8,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step133519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133520⟩, True.intro⟩, step133521⟩, True.intro⟩, step133522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73978 : Forces 13 101 10 [1,0,3,0,7,0,8,0,5,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34645 : Forces 13 101 9 [1,0,3,0,7,0,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step73973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73974⟩, True.intro⟩, step73975⟩, True.intro⟩, step73976⟩, True.intro⟩, step73977⟩, True.intro⟩, step73978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73979 : Forces 13 101 10 [1,0,3,0,7,0,0,8,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step73980 : Forces 13 101 10 [1,9,3,0,7,0,0,8,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step73981 : Forces 13 101 10 [1,0,3,9,7,0,0,8,5,0,4,2] [] Required := by
  refine priced 10001 [(164,p 0x19314918a4134c8314398818c31a3082),(869,p 0xc98a48c5209a6418a1cc4162882),(70,p 0x64c52452904cf18c5162882),(212,p 0x529420e70e1882)] ?_
  decide +kernel

theorem step133524 : Forces 13 101 11 [1,0,3,0,7,9,0,8,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133525 : Forces 13 101 11 [1,10,3,0,7,9,0,8,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step133526 : Forces 13 101 11 [1,0,3,10,7,9,0,8,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step133527 : Forces 13 101 11 [1,0,3,0,7,9,10,8,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38d1883162882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step133528 : Forces 13 101 11 [1,0,3,0,7,9,0,8,5,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step73982 : Forces 13 101 10 [1,0,3,0,7,9,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step133524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133525⟩, True.intro⟩, step133526⟩, True.intro⟩, True.intro⟩, step133527⟩, True.intro⟩, True.intro⟩, step133528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133529 : Forces 13 101 11 [1,0,3,0,7,0,9,8,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step133530 : Forces 13 101 11 [1,10,3,0,7,0,9,8,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step133531 : Forces 13 101 11 [1,0,3,10,7,0,9,8,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step133532 : Forces 13 101 11 [1,0,3,0,7,10,9,8,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step133533 : Forces 13 101 11 [1,0,3,0,7,0,9,8,5,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73983 : Forces 13 101 10 [1,0,3,0,7,0,9,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step133529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133530⟩, True.intro⟩, step133531⟩, True.intro⟩, step133532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73984 : Forces 13 101 10 [1,0,3,0,7,0,0,8,5,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step34646 : Forces 13 101 9 [1,0,3,0,7,0,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step73979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73980⟩, True.intro⟩, step73981⟩, True.intro⟩, step73982⟩, step73983⟩, True.intro⟩, True.intro⟩, step73984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34647 : Forces 13 101 9 [1,0,3,0,7,0,0,0,5,8,4,2] [] Required := by
  refine priced 10000 [(208,p 0xcaa78e628d1883162882),(417,p 0xaa678e628d14830e1882),(833,p 0xaa678e628b14830e1882),(417,p 0x9a278e628b14830e1882),(417,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step15455 : Forces 13 101 8 [1,0,3,0,7,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34642⟩, True.intro⟩, step34643⟩, True.intro⟩, step34644⟩, step34645⟩, step34646⟩, True.intro⟩, step34647⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
