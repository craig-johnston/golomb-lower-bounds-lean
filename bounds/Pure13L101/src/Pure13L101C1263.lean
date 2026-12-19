import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step139567 : Forces 13 101 11 [1,7,0,9,0,3,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216755 : Forces 13 101 12 [1,7,10,9,0,3,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step216756 : Forces 13 101 12 [1,7,10,9,11,3,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step309587 : Forces 13 101 13 [1,7,10,9,0,3,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309588 : Forces 13 101 13 [1,7,10,9,12,3,11,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step309589 : Forces 13 101 13 [1,7,10,9,0,3,11,12,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step309590 : Forces 13 101 13 [1,7,10,9,0,3,11,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216757 : Forces 13 101 12 [1,7,10,9,0,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309588⟩, True.intro⟩, True.intro⟩, step309589⟩, True.intro⟩, step309590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309591 : Forces 13 101 13 [1,7,10,9,0,3,0,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309592 : Forces 13 101 13 [1,7,10,9,12,3,0,11,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step309593 : Forces 13 101 13 [1,7,10,9,0,3,12,11,5,0,4,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step309594 : Forces 13 101 13 [1,7,10,9,0,3,0,11,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216758 : Forces 13 101 12 [1,7,10,9,0,3,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step309591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309592⟩, True.intro⟩, step309593⟩, True.intro⟩, True.intro⟩, step309594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216759 : Forces 13 101 12 [1,7,10,9,0,3,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step139568 : Forces 13 101 11 [1,7,10,9,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216756⟩, True.intro⟩, step216757⟩, step216758⟩, True.intro⟩, step216759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216760 : Forces 13 101 12 [1,7,0,9,10,3,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step216761 : Forces 13 101 12 [1,7,11,9,10,3,0,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step309595 : Forces 13 101 13 [1,7,0,9,10,3,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309596 : Forces 13 101 13 [1,7,12,9,10,3,11,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step439522 : Forces 13 101 16 [1,7,0,9,10,3,11,12,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439523 : Forces 13 101 16 [1,7,15,9,10,3,11,12,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step439524 : Forces 13 101 16 [1,7,0,9,10,3,11,12,5,15,4,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step420673 : Forces 13 101 15 [1,7,0,9,10,3,11,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step439522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381330 : Forces 13 101 14 [1,7,0,9,10,3,11,12,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step420673
  decide +kernel

theorem step309597 : Forces 13 101 13 [1,7,0,9,10,3,11,12,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381330
  decide +kernel

theorem step309598 : Forces 13 101 13 [1,7,0,9,10,3,11,0,5,12,4,2] [] Required := by
  refine priced 11 [(1,p 0x26420e24318818c2),(2,p 0x26420e1c318818c2),(1,p 0x942018c6)] ?_
  decide +kernel

theorem step216762 : Forces 13 101 12 [1,7,0,9,10,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309597⟩, True.intro⟩, step309598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309599 : Forces 13 101 13 [1,7,0,9,10,3,0,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309600 : Forces 13 101 13 [1,7,12,9,10,3,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step420674 : Forces 13 101 15 [1,7,0,9,10,3,12,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420675 : Forces 13 101 15 [1,7,14,9,10,3,12,11,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step420676 : Forces 13 101 15 [1,7,0,9,10,3,12,11,5,14,4,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step381331 : Forces 13 101 14 [1,7,0,9,10,3,12,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step420674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309601 : Forces 13 101 13 [1,7,0,9,10,3,12,11,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381331
  decide +kernel

theorem step309602 : Forces 13 101 13 [1,7,0,9,10,3,0,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step216763 : Forces 13 101 12 [1,7,0,9,10,3,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step309599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309601⟩, True.intro⟩, True.intro⟩, step309602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216764 : Forces 13 101 12 [1,7,0,9,10,3,0,0,5,11,4,2] [] Required := by
  refine collision 3 6 8 12 22 ?_
  decide +kernel

theorem step139569 : Forces 13 101 11 [1,7,0,9,10,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216762⟩, step216763⟩, True.intro⟩, step216764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216765 : Forces 13 101 12 [1,7,0,9,0,3,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step309603 : Forces 13 101 13 [1,7,11,9,0,3,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309604 : Forces 13 101 13 [1,7,11,9,12,3,10,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step309605 : Forces 13 101 13 [1,7,11,9,0,3,10,12,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step309606 : Forces 13 101 13 [1,7,11,9,0,3,10,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216766 : Forces 13 101 12 [1,7,11,9,0,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309604⟩, True.intro⟩, True.intro⟩, step309605⟩, True.intro⟩, step309606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309607 : Forces 13 101 13 [1,7,0,9,11,3,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309608 : Forces 13 101 13 [1,7,12,9,11,3,10,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step439525 : Forces 13 101 16 [1,7,0,9,11,3,10,12,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439526 : Forces 13 101 16 [1,7,15,9,11,3,10,12,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step439527 : Forces 13 101 16 [1,7,0,9,11,3,10,12,5,15,4,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step420677 : Forces 13 101 15 [1,7,0,9,11,3,10,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step439525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381332 : Forces 13 101 14 [1,7,0,9,11,3,10,12,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step420677
  decide +kernel

theorem step309609 : Forces 13 101 13 [1,7,0,9,11,3,10,12,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381332
  decide +kernel

theorem step309610 : Forces 13 101 13 [1,7,0,9,11,3,10,0,5,12,4,2] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step216767 : Forces 13 101 12 [1,7,0,9,11,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309609⟩, True.intro⟩, step309610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309611 : Forces 13 101 13 [1,7,0,9,0,3,10,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309612 : Forces 13 101 13 [1,7,12,9,0,3,10,11,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step309613 : Forces 13 101 13 [1,7,0,9,12,3,10,11,5,0,4,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step309614 : Forces 13 101 13 [1,7,0,9,0,3,10,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step216768 : Forces 13 101 12 [1,7,0,9,0,3,10,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step309611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309612⟩, True.intro⟩, step309613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309615 : Forces 13 101 13 [1,7,0,9,0,3,10,0,5,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step309616 : Forces 13 101 13 [1,7,12,9,0,3,10,0,5,11,4,2] [] Required := by
  refine collision 0 3 8 11 20 ?_
  decide +kernel

theorem step309617 : Forces 13 101 13 [1,7,0,9,12,3,10,0,5,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step309618 : Forces 13 101 13 [1,7,0,9,0,3,10,12,5,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step216769 : Forces 13 101 12 [1,7,0,9,0,3,10,0,5,11,4,2] [] Required := by
  refine splitGap ?_ step309615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309616⟩, True.intro⟩, step309617⟩, True.intro⟩, True.intro⟩, step309618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139570 : Forces 13 101 11 [1,7,0,9,0,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216766⟩, True.intro⟩, step216767⟩, True.intro⟩, True.intro⟩, step216768⟩, True.intro⟩, step216769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216770 : Forces 13 101 12 [1,7,0,9,0,3,0,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309619 : Forces 13 101 13 [1,7,11,9,0,3,0,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309620 : Forces 13 101 13 [1,7,11,9,12,3,0,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309621 : Forces 13 101 13 [1,7,11,9,0,3,12,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309622 : Forces 13 101 13 [1,7,11,9,0,3,0,10,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216771 : Forces 13 101 12 [1,7,11,9,0,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step309619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309620⟩, True.intro⟩, step309621⟩, True.intro⟩, True.intro⟩, step309622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309623 : Forces 13 101 13 [1,7,0,9,11,3,0,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309624 : Forces 13 101 13 [1,7,12,9,11,3,0,10,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step309625 : Forces 13 101 13 [1,7,0,9,11,3,12,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309626 : Forces 13 101 13 [1,7,0,9,11,3,0,10,5,12,4,2] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step216772 : Forces 13 101 12 [1,7,0,9,11,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step309623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309625⟩, True.intro⟩, True.intro⟩, step309626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309627 : Forces 13 101 13 [1,7,0,9,0,3,11,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309628 : Forces 13 101 13 [1,7,12,9,0,3,11,10,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step309629 : Forces 13 101 13 [1,7,0,9,12,3,11,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309630 : Forces 13 101 13 [1,7,0,9,0,3,11,10,5,12,4,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step216773 : Forces 13 101 12 [1,7,0,9,0,3,11,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step309627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309628⟩, True.intro⟩, step309629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216774 : Forces 13 101 12 [1,7,0,9,0,3,0,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step139571 : Forces 13 101 11 [1,7,0,9,0,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step216770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216771⟩, True.intro⟩, step216772⟩, True.intro⟩, step216773⟩, True.intro⟩, True.intro⟩, step216774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139572 : Forces 13 101 11 [1,7,0,9,0,3,0,0,5,10,4,2] [] Required := by
  refine priced 9998 [(833,p 0x65324e61e394824418820c2),(1250,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step79170 : Forces 13 101 10 [1,7,0,9,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step139567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139568⟩, True.intro⟩, step139569⟩, True.intro⟩, step139570⟩, step139571⟩, True.intro⟩, step139572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139573 : Forces 13 101 11 [1,7,0,0,9,3,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step216775 : Forces 13 101 12 [1,7,10,0,9,3,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step216776 : Forces 13 101 12 [1,7,10,11,9,3,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step381333 : Forces 13 101 14 [1,7,10,0,9,3,11,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step381334 : Forces 13 101 14 [1,7,10,13,9,3,11,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step381335 : Forces 13 101 14 [1,7,10,0,9,3,11,13,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step381336 : Forces 13 101 14 [1,7,10,0,9,3,11,0,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309631 : Forces 13 101 13 [1,7,10,0,9,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381335⟩, True.intro⟩, step381336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216777 : Forces 13 101 12 [1,7,10,0,9,3,11,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309631
  decide +kernel

theorem step381337 : Forces 13 101 14 [1,7,10,0,9,3,0,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step420678 : Forces 13 101 15 [1,7,10,13,9,3,0,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step420679 : Forces 13 101 15 [1,7,10,13,9,3,14,11,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step420680 : Forces 13 101 15 [1,7,10,13,9,3,0,11,5,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step381338 : Forces 13 101 14 [1,7,10,13,9,3,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step420678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420679⟩, True.intro⟩, True.intro⟩, step420680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381339 : Forces 13 101 14 [1,7,10,0,9,3,13,11,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step381340 : Forces 13 101 14 [1,7,10,0,9,3,0,11,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309632 : Forces 13 101 13 [1,7,10,0,9,3,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step381337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381338⟩, True.intro⟩, True.intro⟩, step381339⟩, True.intro⟩, True.intro⟩, step381340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216778 : Forces 13 101 12 [1,7,10,0,9,3,0,11,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309632
  decide +kernel

theorem step216779 : Forces 13 101 12 [1,7,10,0,9,3,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step139574 : Forces 13 101 11 [1,7,10,0,9,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216776⟩, True.intro⟩, True.intro⟩, step216777⟩, step216778⟩, True.intro⟩, step216779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216780 : Forces 13 101 12 [1,7,0,10,9,3,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step216781 : Forces 13 101 12 [1,7,11,10,9,3,0,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step381341 : Forces 13 101 14 [1,7,0,10,9,3,11,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381342 : Forces 13 101 14 [1,7,13,10,9,3,11,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step439528 : Forces 13 101 16 [1,7,0,10,9,3,11,13,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439529 : Forces 13 101 16 [1,7,15,10,9,3,11,13,5,0,4,2] [] Required := by
  refine collision 1 4 5 9 32 ?_
  decide +kernel

theorem step439530 : Forces 13 101 16 [1,7,0,10,9,3,11,13,5,15,4,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step420681 : Forces 13 101 15 [1,7,0,10,9,3,11,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step439528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381343 : Forces 13 101 14 [1,7,0,10,9,3,11,13,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step420681
  decide +kernel

theorem step381344 : Forces 13 101 14 [1,7,0,10,9,3,11,0,5,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step309633 : Forces 13 101 13 [1,7,0,10,9,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381343⟩, True.intro⟩, step381344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216782 : Forces 13 101 12 [1,7,0,10,9,3,11,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309633
  decide +kernel

theorem step381345 : Forces 13 101 14 [1,7,0,10,9,3,0,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step381346 : Forces 13 101 14 [1,7,13,10,9,3,0,11,5,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step381347 : Forces 13 101 14 [1,7,0,10,9,3,13,11,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step381348 : Forces 13 101 14 [1,7,0,10,9,3,0,11,5,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step309634 : Forces 13 101 13 [1,7,0,10,9,3,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step381345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381347⟩, True.intro⟩, True.intro⟩, step381348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216783 : Forces 13 101 12 [1,7,0,10,9,3,0,11,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309634
  decide +kernel

theorem step216784 : Forces 13 101 12 [1,7,0,10,9,3,0,0,5,11,4,2] [] Required := by
  refine collision 3 6 8 12 22 ?_
  decide +kernel

theorem step139575 : Forces 13 101 11 [1,7,0,10,9,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216782⟩, step216783⟩, True.intro⟩, step216784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216785 : Forces 13 101 12 [1,7,0,0,9,3,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step420682 : Forces 13 101 15 [1,7,11,0,9,3,10,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439531 : Forces 13 101 16 [1,7,11,14,9,3,10,0,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439532 : Forces 13 101 16 [1,7,11,14,9,3,10,15,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step439533 : Forces 13 101 16 [1,7,11,14,9,3,10,0,5,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step420683 : Forces 13 101 15 [1,7,11,14,9,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step439531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439532⟩, True.intro⟩, step439533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420684 : Forces 13 101 15 [1,7,11,0,9,3,10,14,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step420685 : Forces 13 101 15 [1,7,11,0,9,3,10,0,5,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step381349 : Forces 13 101 14 [1,7,11,0,9,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step420682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420684⟩, True.intro⟩, step420685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309635 : Forces 13 101 13 [1,7,11,0,9,3,10,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381349
  decide +kernel

theorem step216786 : Forces 13 101 12 [1,7,11,0,9,3,10,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309635
  decide +kernel

theorem step420686 : Forces 13 101 15 [1,7,0,11,9,3,10,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step420687 : Forces 13 101 15 [1,7,14,11,9,3,10,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step439534 : Forces 13 101 16 [1,7,0,11,9,3,10,14,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439535 : Forces 13 101 16 [1,7,15,11,9,3,10,14,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 22 ?_
  decide +kernel

theorem step439536 : Forces 13 101 16 [1,7,0,11,9,3,10,14,5,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step420688 : Forces 13 101 15 [1,7,0,11,9,3,10,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step439534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420689 : Forces 13 101 15 [1,7,0,11,9,3,10,0,5,14,4,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step381350 : Forces 13 101 14 [1,7,0,11,9,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step420686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420688⟩, True.intro⟩, step420689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309636 : Forces 13 101 13 [1,7,0,11,9,3,10,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381350
  decide +kernel

theorem step216787 : Forces 13 101 12 [1,7,0,11,9,3,10,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309636
  decide +kernel

theorem step420690 : Forces 13 101 15 [1,7,0,0,9,3,10,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step420691 : Forces 13 101 15 [1,7,14,0,9,3,10,11,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step420692 : Forces 13 101 15 [1,7,0,14,9,3,10,11,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step420693 : Forces 13 101 15 [1,7,0,0,9,3,10,11,5,14,4,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step381351 : Forces 13 101 14 [1,7,0,0,9,3,10,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step420690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420691⟩, step420692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309637 : Forces 13 101 13 [1,7,0,0,9,3,10,11,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381351
  decide +kernel

theorem step216788 : Forces 13 101 12 [1,7,0,0,9,3,10,11,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309637
  decide +kernel

theorem step216789 : Forces 13 101 12 [1,7,0,0,9,3,10,0,5,11,4,2] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step139576 : Forces 13 101 11 [1,7,0,0,9,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216786⟩, step216787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216788⟩, True.intro⟩, step216789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216790 : Forces 13 101 12 [1,7,0,0,9,3,0,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step381352 : Forces 13 101 14 [1,7,11,0,9,3,0,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step420694 : Forces 13 101 15 [1,7,11,13,9,3,0,10,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step420695 : Forces 13 101 15 [1,7,11,13,9,3,14,10,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step420696 : Forces 13 101 15 [1,7,11,13,9,3,0,10,5,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step381353 : Forces 13 101 14 [1,7,11,13,9,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step420694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420695⟩, True.intro⟩, True.intro⟩, step420696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420697 : Forces 13 101 15 [1,7,11,0,9,3,13,10,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step420698 : Forces 13 101 15 [1,7,11,14,9,3,13,10,5,0,4,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step420699 : Forces 13 101 15 [1,7,11,0,9,3,13,10,5,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step381354 : Forces 13 101 14 [1,7,11,0,9,3,13,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step420697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381355 : Forces 13 101 14 [1,7,11,0,9,3,0,10,5,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step309638 : Forces 13 101 13 [1,7,11,0,9,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step381352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381353⟩, True.intro⟩, True.intro⟩, step381354⟩, True.intro⟩, True.intro⟩, step381355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216791 : Forces 13 101 12 [1,7,11,0,9,3,0,10,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309638
  decide +kernel

theorem step381356 : Forces 13 101 14 [1,7,0,11,9,3,0,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step381357 : Forces 13 101 14 [1,7,13,11,9,3,0,10,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step381358 : Forces 13 101 14 [1,7,0,11,9,3,13,10,5,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step420700 : Forces 13 101 15 [1,7,0,11,9,3,0,10,5,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420701 : Forces 13 101 15 [1,7,14,11,9,3,0,10,5,13,4,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step420702 : Forces 13 101 15 [1,7,0,11,9,3,14,10,5,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step381359 : Forces 13 101 14 [1,7,0,11,9,3,0,10,5,13,4,2] [] Required := by
  refine splitGap ?_ step420700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309639 : Forces 13 101 13 [1,7,0,11,9,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step381356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381358⟩, True.intro⟩, True.intro⟩, step381359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216792 : Forces 13 101 12 [1,7,0,11,9,3,0,10,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309639
  decide +kernel

theorem step381360 : Forces 13 101 14 [1,7,0,0,9,3,11,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step381361 : Forces 13 101 14 [1,7,13,0,9,3,11,10,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step381362 : Forces 13 101 14 [1,7,0,13,9,3,11,10,5,0,4,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a40c51c5a8c3c618830c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step381363 : Forces 13 101 14 [1,7,0,0,9,3,11,10,5,13,4,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step309640 : Forces 13 101 13 [1,7,0,0,9,3,11,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step381360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381361⟩, step381362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216793 : Forces 13 101 12 [1,7,0,0,9,3,11,10,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step309640
  decide +kernel

theorem step216794 : Forces 13 101 12 [1,7,0,0,9,3,0,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step139577 : Forces 13 101 11 [1,7,0,0,9,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step216790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216791⟩, step216792⟩, True.intro⟩, True.intro⟩, step216793⟩, True.intro⟩, True.intro⟩, step216794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139578 : Forces 13 101 11 [1,7,0,0,9,3,0,0,5,10,4,2] [] Required := by
  refine priced 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step79171 : Forces 13 101 10 [1,7,0,0,9,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step139573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139574⟩, step139575⟩, True.intro⟩, True.intro⟩, step139576⟩, step139577⟩, True.intro⟩, step139578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139579 : Forces 13 101 11 [1,7,0,0,0,3,9,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step216795 : Forces 13 101 12 [1,7,10,0,0,3,9,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step381364 : Forces 13 101 14 [1,7,10,11,0,3,9,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step420703 : Forces 13 101 15 [1,7,10,11,13,3,9,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420704 : Forces 13 101 15 [1,7,10,11,13,3,9,14,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step420705 : Forces 13 101 15 [1,7,10,11,13,3,9,0,5,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step381365 : Forces 13 101 14 [1,7,10,11,13,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step420703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420704⟩, True.intro⟩, step420705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381366 : Forces 13 101 14 [1,7,10,11,0,3,9,13,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step381367 : Forces 13 101 14 [1,7,10,11,0,3,9,0,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309641 : Forces 13 101 13 [1,7,10,11,0,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381365⟩, True.intro⟩, True.intro⟩, step381366⟩, True.intro⟩, step381367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216796 : Forces 13 101 12 [1,7,10,11,0,3,9,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309641
  decide +kernel

theorem step381368 : Forces 13 101 14 [1,7,10,0,11,3,9,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step381369 : Forces 13 101 14 [1,7,10,13,11,3,9,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step381370 : Forces 13 101 14 [1,7,10,0,11,3,9,13,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step381371 : Forces 13 101 14 [1,7,10,0,11,3,9,0,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309642 : Forces 13 101 13 [1,7,10,0,11,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381370⟩, True.intro⟩, step381371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216797 : Forces 13 101 12 [1,7,10,0,11,3,9,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309642
  decide +kernel

theorem step381372 : Forces 13 101 14 [1,7,10,0,0,3,9,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step381373 : Forces 13 101 14 [1,7,10,13,0,3,9,11,5,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step381374 : Forces 13 101 14 [1,7,10,0,13,3,9,11,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step381375 : Forces 13 101 14 [1,7,10,0,0,3,9,11,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309643 : Forces 13 101 13 [1,7,10,0,0,3,9,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step381372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381373⟩, step381374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216798 : Forces 13 101 12 [1,7,10,0,0,3,9,11,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309643
  decide +kernel

theorem step216799 : Forces 13 101 12 [1,7,10,0,0,3,9,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step139580 : Forces 13 101 11 [1,7,10,0,0,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216796⟩, step216797⟩, True.intro⟩, True.intro⟩, step216798⟩, True.intro⟩, step216799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216800 : Forces 13 101 12 [1,7,0,10,0,3,9,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step381376 : Forces 13 101 14 [1,7,11,10,0,3,9,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step420706 : Forces 13 101 15 [1,7,11,10,13,3,9,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420707 : Forces 13 101 15 [1,7,11,10,13,3,9,14,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step420708 : Forces 13 101 15 [1,7,11,10,13,3,9,0,5,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step381377 : Forces 13 101 14 [1,7,11,10,13,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step420706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420707⟩, True.intro⟩, step420708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381378 : Forces 13 101 14 [1,7,11,10,0,3,9,13,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step381379 : Forces 13 101 14 [1,7,11,10,0,3,9,0,5,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step309644 : Forces 13 101 13 [1,7,11,10,0,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381377⟩, True.intro⟩, True.intro⟩, step381378⟩, True.intro⟩, step381379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216801 : Forces 13 101 12 [1,7,11,10,0,3,9,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309644
  decide +kernel

theorem step381380 : Forces 13 101 14 [1,7,0,10,11,3,9,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381381 : Forces 13 101 14 [1,7,13,10,11,3,9,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step439537 : Forces 13 101 16 [1,7,0,10,11,3,9,13,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439538 : Forces 13 101 16 [1,7,15,10,11,3,9,13,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step439539 : Forces 13 101 16 [1,7,0,10,11,3,9,13,5,15,4,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step420709 : Forces 13 101 15 [1,7,0,10,11,3,9,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step439537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381382 : Forces 13 101 14 [1,7,0,10,11,3,9,13,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step420709
  decide +kernel

theorem step381383 : Forces 13 101 14 [1,7,0,10,11,3,9,0,5,13,4,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step309645 : Forces 13 101 13 [1,7,0,10,11,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381382⟩, True.intro⟩, step381383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216802 : Forces 13 101 12 [1,7,0,10,11,3,9,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309645
  decide +kernel

theorem step381384 : Forces 13 101 14 [1,7,0,10,0,3,9,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381385 : Forces 13 101 14 [1,7,13,10,0,3,9,11,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step381386 : Forces 13 101 14 [1,7,0,10,13,3,9,11,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step381387 : Forces 13 101 14 [1,7,0,10,0,3,9,11,5,13,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step309646 : Forces 13 101 13 [1,7,0,10,0,3,9,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step381384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381385⟩, True.intro⟩, step381386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216803 : Forces 13 101 12 [1,7,0,10,0,3,9,11,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309646
  decide +kernel

theorem step216804 : Forces 13 101 12 [1,7,0,10,0,3,9,0,5,11,4,2] [] Required := by
  refine priced 20 [(1,p 0x2a4a0e25061e314824418820c2),(1,p 0x264a0e21061e314824418820c2),(2,p 0x26420e21061e314824318818c2)] ?_
  decide +kernel

theorem step139581 : Forces 13 101 11 [1,7,0,10,0,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216801⟩, True.intro⟩, step216802⟩, True.intro⟩, True.intro⟩, step216803⟩, True.intro⟩, step216804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216805 : Forces 13 101 12 [1,7,0,0,10,3,9,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step420710 : Forces 13 101 15 [1,7,11,0,10,3,9,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439540 : Forces 13 101 16 [1,7,11,14,10,3,9,0,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439541 : Forces 13 101 16 [1,7,11,14,10,3,9,15,5,0,4,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step439542 : Forces 13 101 16 [1,7,11,14,10,3,9,0,5,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step420711 : Forces 13 101 15 [1,7,11,14,10,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step439540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439541⟩, True.intro⟩, step439542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420712 : Forces 13 101 15 [1,7,11,0,10,3,9,14,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step420713 : Forces 13 101 15 [1,7,11,0,10,3,9,0,5,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step381388 : Forces 13 101 14 [1,7,11,0,10,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step420710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420712⟩, True.intro⟩, step420713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309647 : Forces 13 101 13 [1,7,11,0,10,3,9,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381388
  decide +kernel

theorem step216806 : Forces 13 101 12 [1,7,11,0,10,3,9,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309647
  decide +kernel

theorem step420714 : Forces 13 101 15 [1,7,0,11,10,3,9,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step420715 : Forces 13 101 15 [1,7,14,11,10,3,9,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step439543 : Forces 13 101 16 [1,7,0,11,10,3,9,14,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439544 : Forces 13 101 16 [1,7,15,11,10,3,9,14,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step439545 : Forces 13 101 16 [1,7,0,11,10,3,9,14,5,15,4,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step420716 : Forces 13 101 15 [1,7,0,11,10,3,9,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step439543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439546 : Forces 13 101 16 [1,7,0,11,10,3,9,0,5,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step439547 : Forces 13 101 16 [1,7,15,11,10,3,9,0,5,14,4,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step439548 : Forces 13 101 16 [1,7,0,11,10,3,9,15,5,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step420717 : Forces 13 101 15 [1,7,0,11,10,3,9,0,5,14,4,2] [] Required := by
  refine splitGap ?_ step439546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381389 : Forces 13 101 14 [1,7,0,11,10,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step420714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420716⟩, True.intro⟩, step420717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309648 : Forces 13 101 13 [1,7,0,11,10,3,9,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381389
  decide +kernel

theorem step216807 : Forces 13 101 12 [1,7,0,11,10,3,9,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309648
  decide +kernel

theorem step420718 : Forces 13 101 15 [1,7,0,0,10,3,9,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step420719 : Forces 13 101 15 [1,7,14,0,10,3,9,11,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step420720 : Forces 13 101 15 [1,7,0,14,10,3,9,11,5,0,4,2] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c628c3c618830c2)] ?_
  decide +kernel

theorem step420721 : Forces 13 101 15 [1,7,0,0,10,3,9,11,5,14,4,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step381390 : Forces 13 101 14 [1,7,0,0,10,3,9,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step420718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420719⟩, step420720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309649 : Forces 13 101 13 [1,7,0,0,10,3,9,11,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381390
  decide +kernel

theorem step216808 : Forces 13 101 12 [1,7,0,0,10,3,9,11,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309649
  decide +kernel

theorem step216809 : Forces 13 101 12 [1,7,0,0,10,3,9,0,5,11,4,2] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step139582 : Forces 13 101 11 [1,7,0,0,10,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216806⟩, step216807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216808⟩, True.intro⟩, step216809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216810 : Forces 13 101 12 [1,7,0,0,0,3,9,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step216811 : Forces 13 101 12 [1,7,11,0,0,3,9,10,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step381391 : Forces 13 101 14 [1,7,0,11,0,3,9,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381392 : Forces 13 101 14 [1,7,13,11,0,3,9,10,5,0,4,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step381393 : Forces 13 101 14 [1,7,0,11,13,3,9,10,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step381394 : Forces 13 101 14 [1,7,0,11,0,3,9,10,5,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step309650 : Forces 13 101 13 [1,7,0,11,0,3,9,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step381391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381392⟩, True.intro⟩, step381393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216812 : Forces 13 101 12 [1,7,0,11,0,3,9,10,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step309650
  decide +kernel

theorem step216813 : Forces 13 101 12 [1,7,0,0,11,3,9,10,5,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a48d24318818c2),(3333,p 0x1218c6)] ?_
  decide +kernel

theorem step216814 : Forces 13 101 12 [1,7,0,0,0,3,9,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step139583 : Forces 13 101 11 [1,7,0,0,0,3,9,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step216810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216811⟩, step216812⟩, step216813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139584 : Forces 13 101 11 [1,7,0,0,0,3,9,0,5,10,4,2] [] Required := by
  refine priced 10 [(1,p 0x54941c4a0c3cf24418820c2),(1,p 0x26420e3cb24318818c2)] ?_
  decide +kernel

theorem step79172 : Forces 13 101 10 [1,7,0,0,0,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step139579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139580⟩, step139581⟩, step139582⟩, True.intro⟩, True.intro⟩, step139583⟩, True.intro⟩, step139584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139585 : Forces 13 101 11 [1,7,0,0,0,3,0,9,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step216815 : Forces 13 101 12 [1,7,10,0,0,3,0,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step309651 : Forces 13 101 13 [1,7,10,11,0,3,0,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step381395 : Forces 13 101 14 [1,7,10,11,12,3,0,9,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step381396 : Forces 13 101 14 [1,7,10,11,12,3,13,9,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step381397 : Forces 13 101 14 [1,7,10,11,12,3,0,9,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309652 : Forces 13 101 13 [1,7,10,11,12,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step381395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381396⟩, True.intro⟩, True.intro⟩, step381397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309653 : Forces 13 101 13 [1,7,10,11,0,3,12,9,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step309654 : Forces 13 101 13 [1,7,10,11,0,3,0,9,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216816 : Forces 13 101 12 [1,7,10,11,0,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step309651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309652⟩, True.intro⟩, step309653⟩, True.intro⟩, True.intro⟩, step309654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216817 : Forces 13 101 12 [1,7,10,0,11,3,0,9,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step216818 : Forces 13 101 12 [1,7,10,0,0,3,11,9,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step216819 : Forces 13 101 12 [1,7,10,0,0,3,0,9,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step139586 : Forces 13 101 11 [1,7,10,0,0,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step216815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216816⟩, step216817⟩, True.intro⟩, step216818⟩, True.intro⟩, True.intro⟩, step216819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216820 : Forces 13 101 12 [1,7,0,10,0,3,0,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309655 : Forces 13 101 13 [1,7,11,10,0,3,0,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step381398 : Forces 13 101 14 [1,7,11,10,12,3,0,9,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step381399 : Forces 13 101 14 [1,7,11,10,12,3,13,9,5,0,4,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step381400 : Forces 13 101 14 [1,7,11,10,12,3,0,9,5,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step309656 : Forces 13 101 13 [1,7,11,10,12,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step381398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381399⟩, True.intro⟩, True.intro⟩, step381400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309657 : Forces 13 101 13 [1,7,11,10,0,3,12,9,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step309658 : Forces 13 101 13 [1,7,11,10,0,3,0,9,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216821 : Forces 13 101 12 [1,7,11,10,0,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step309655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309656⟩, True.intro⟩, step309657⟩, True.intro⟩, True.intro⟩, step309658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216822 : Forces 13 101 12 [1,7,0,10,11,3,0,9,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step216823 : Forces 13 101 12 [1,7,0,10,0,3,11,9,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step216824 : Forces 13 101 12 [1,7,0,10,0,3,0,9,5,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a314824318818c2)] ?_
  decide +kernel

theorem step139587 : Forces 13 101 11 [1,7,0,10,0,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step216820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216821⟩, True.intro⟩, step216822⟩, True.intro⟩, step216823⟩, True.intro⟩, True.intro⟩, step216824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216825 : Forces 13 101 12 [1,7,0,0,10,3,0,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step309659 : Forces 13 101 13 [1,7,11,0,10,3,0,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439549 : Forces 13 101 16 [1,7,11,12,10,3,0,9,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439550 : Forces 13 101 16 [1,7,11,12,10,3,15,9,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step439551 : Forces 13 101 16 [1,7,11,12,10,3,0,9,5,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step420722 : Forces 13 101 15 [1,7,11,12,10,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step439549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439550⟩, True.intro⟩, True.intro⟩, step439551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381401 : Forces 13 101 14 [1,7,11,12,10,3,0,9,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step420722
  decide +kernel

theorem step309660 : Forces 13 101 13 [1,7,11,12,10,3,0,9,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381401
  decide +kernel

theorem step447285 : Forces 13 101 17 [1,7,11,0,10,3,12,9,5,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447286 : Forces 13 101 17 [1,7,11,16,10,3,12,9,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step447287 : Forces 13 101 17 [1,7,11,0,10,3,12,9,5,16,4,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step439552 : Forces 13 101 16 [1,7,11,0,10,3,12,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step447285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420723 : Forces 13 101 15 [1,7,11,0,10,3,12,9,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step439552
  decide +kernel

theorem step381402 : Forces 13 101 14 [1,7,11,0,10,3,12,9,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step420723
  decide +kernel

theorem step309661 : Forces 13 101 13 [1,7,11,0,10,3,12,9,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381402
  decide +kernel

theorem step309662 : Forces 13 101 13 [1,7,11,0,10,3,0,9,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216826 : Forces 13 101 12 [1,7,11,0,10,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step309659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309660⟩, True.intro⟩, True.intro⟩, step309661⟩, True.intro⟩, True.intro⟩, step309662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309663 : Forces 13 101 13 [1,7,0,11,10,3,0,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step439553 : Forces 13 101 16 [1,7,12,11,10,3,0,9,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439554 : Forces 13 101 16 [1,7,12,11,10,3,15,9,5,0,4,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step439555 : Forces 13 101 16 [1,7,12,11,10,3,0,9,5,15,4,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step420724 : Forces 13 101 15 [1,7,12,11,10,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step439553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439554⟩, True.intro⟩, True.intro⟩, step439555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381403 : Forces 13 101 14 [1,7,12,11,10,3,0,9,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step420724
  decide +kernel

theorem step309664 : Forces 13 101 13 [1,7,12,11,10,3,0,9,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381403
  decide +kernel

theorem step309665 : Forces 13 101 13 [1,7,0,11,10,3,12,9,5,0,4,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step309666 : Forces 13 101 13 [1,7,0,11,10,3,0,9,5,12,4,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step216827 : Forces 13 101 12 [1,7,0,11,10,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step309663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309665⟩, True.intro⟩, True.intro⟩, step309666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216828 : Forces 13 101 12 [1,7,0,0,10,3,11,9,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step216829 : Forces 13 101 12 [1,7,0,0,10,3,0,9,5,11,4,2] [] Required := by
  refine priced 10000 [(1429,p 0x111ce60e728d24318818c2),(1428,p 0xf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step139588 : Forces 13 101 11 [1,7,0,0,10,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step216825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216826⟩, step216827⟩, True.intro⟩, True.intro⟩, step216828⟩, True.intro⟩, True.intro⟩, step216829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216830 : Forces 13 101 12 [1,7,0,0,0,3,10,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step216831 : Forces 13 101 12 [1,7,11,0,0,3,10,9,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step309667 : Forces 13 101 13 [1,7,0,11,0,3,10,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309668 : Forces 13 101 13 [1,7,12,11,0,3,10,9,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step309669 : Forces 13 101 13 [1,7,0,11,12,3,10,9,5,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c628c3c618830c2),(1333,p 0x18c6)] ?_
  decide +kernel

theorem step309670 : Forces 13 101 13 [1,7,0,11,0,3,10,9,5,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step216832 : Forces 13 101 12 [1,7,0,11,0,3,10,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step309667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309668⟩, True.intro⟩, step309669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216833 : Forces 13 101 12 [1,7,0,0,11,3,10,9,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step216834 : Forces 13 101 12 [1,7,0,0,0,3,10,9,5,11,4,2] [] Required := by
  refine collision 5 8 8 12 22 ?_
  decide +kernel

theorem step139589 : Forces 13 101 11 [1,7,0,0,0,3,10,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step216830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216831⟩, step216832⟩, step216833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139590 : Forces 13 101 11 [1,7,0,0,0,3,0,9,5,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step79173 : Forces 13 101 10 [1,7,0,0,0,3,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step139585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139586⟩, step139587⟩, step139588⟩, True.intro⟩, step139589⟩, True.intro⟩, True.intro⟩, step139590⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
