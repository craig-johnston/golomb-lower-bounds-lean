import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34725 : Forces 13 101 9 [1,4,0,3,0,6,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34726 : Forces 13 101 9 [1,4,8,3,0,6,0,0,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step34727 : Forces 13 101 9 [1,4,0,3,8,6,0,0,0,0,7,2] [] Required := by
  refine priced 9999 [(417,p 0x32cb2992730839439c834618830c2),(416,p 0x32caa990730839439c834618830c2),(2917,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step133763 : Forces 13 101 11 [1,4,0,3,0,6,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step133764 : Forces 13 101 11 [1,4,10,3,0,6,8,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step209654 : Forces 13 101 12 [1,4,0,3,10,6,8,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step209655 : Forces 13 101 12 [1,4,11,3,10,6,8,0,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step209656 : Forces 13 101 12 [1,4,0,3,10,6,8,11,0,0,7,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step301865 : Forces 13 101 13 [1,4,0,3,10,6,8,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step301866 : Forces 13 101 13 [1,4,12,3,10,6,8,0,11,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step301867 : Forces 13 101 13 [1,4,0,3,10,6,8,12,11,0,7,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c528c3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step301868 : Forces 13 101 13 [1,4,0,3,10,6,8,0,11,12,7,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step209657 : Forces 13 101 12 [1,4,0,3,10,6,8,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step301865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301867⟩, True.intro⟩, step301868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301869 : Forces 13 101 13 [1,4,0,3,10,6,8,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step301870 : Forces 13 101 13 [1,4,12,3,10,6,8,0,0,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step301871 : Forces 13 101 13 [1,4,0,3,10,6,8,12,0,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step438431 : Forces 13 101 16 [1,4,0,3,10,6,8,0,12,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step438432 : Forces 13 101 16 [1,4,15,3,10,6,8,0,12,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step438433 : Forces 13 101 16 [1,4,0,3,10,6,8,15,12,11,7,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step417904 : Forces 13 101 15 [1,4,0,3,10,6,8,0,12,11,7,2] [] Required := by
  refine splitGap ?_ step438431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376440 : Forces 13 101 14 [1,4,0,3,10,6,8,0,12,11,7,2] [] Required := by
  refine advance 5 7 ?_ step417904
  decide +kernel

theorem step301872 : Forces 13 101 13 [1,4,0,3,10,6,8,0,12,11,7,2] [] Required := by
  refine advance 3 5 ?_ step376440
  decide +kernel

theorem step209658 : Forces 13 101 12 [1,4,0,3,10,6,8,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step301869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301871⟩, step301872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133765 : Forces 13 101 11 [1,4,0,3,10,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step209654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209656⟩, step209657⟩, step209658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209659 : Forces 13 101 12 [1,4,0,3,0,6,8,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step209660 : Forces 13 101 12 [1,4,11,3,0,6,8,10,0,0,7,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step209661 : Forces 13 101 12 [1,4,0,3,11,6,8,10,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step301873 : Forces 13 101 13 [1,4,0,3,0,6,8,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301874 : Forces 13 101 13 [1,4,12,3,0,6,8,10,11,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step301875 : Forces 13 101 13 [1,4,0,3,12,6,8,10,11,0,7,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step301876 : Forces 13 101 13 [1,4,0,3,0,6,8,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step209662 : Forces 13 101 12 [1,4,0,3,0,6,8,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step301873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301874⟩, True.intro⟩, step301875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209663 : Forces 13 101 12 [1,4,0,3,0,6,8,10,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step133766 : Forces 13 101 11 [1,4,0,3,0,6,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step209659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209660⟩, True.intro⟩, step209661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209662⟩, step209663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209664 : Forces 13 101 12 [1,4,0,3,0,6,8,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step209665 : Forces 13 101 12 [1,4,11,3,0,6,8,0,10,0,7,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step209666 : Forces 13 101 12 [1,4,0,3,11,6,8,0,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step301877 : Forces 13 101 13 [1,4,0,3,0,6,8,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301878 : Forces 13 101 13 [1,4,12,3,0,6,8,11,10,0,7,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step301879 : Forces 13 101 13 [1,4,0,3,12,6,8,11,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step301880 : Forces 13 101 13 [1,4,0,3,0,6,8,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step209667 : Forces 13 101 12 [1,4,0,3,0,6,8,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step301877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301878⟩, True.intro⟩, step301879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301881 : Forces 13 101 13 [1,4,0,3,0,6,8,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step301882 : Forces 13 101 13 [1,4,12,3,0,6,8,0,10,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step301883 : Forces 13 101 13 [1,4,0,3,12,6,8,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step301884 : Forces 13 101 13 [1,4,0,3,0,6,8,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step209668 : Forces 13 101 12 [1,4,0,3,0,6,8,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step301881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301882⟩, True.intro⟩, step301883⟩, True.intro⟩, True.intro⟩, step301884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133767 : Forces 13 101 11 [1,4,0,3,0,6,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step209664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209665⟩, True.intro⟩, step209666⟩, True.intro⟩, True.intro⟩, step209667⟩, True.intro⟩, step209668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209669 : Forces 13 101 12 [1,4,0,3,0,6,8,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step209670 : Forces 13 101 12 [1,4,11,3,0,6,8,0,0,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step209671 : Forces 13 101 12 [1,4,0,3,11,6,8,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step209672 : Forces 13 101 12 [1,4,0,3,0,6,8,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step301885 : Forces 13 101 13 [1,4,0,3,0,6,8,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step301886 : Forces 13 101 13 [1,4,12,3,0,6,8,0,11,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step301887 : Forces 13 101 13 [1,4,0,3,12,6,8,0,11,10,7,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step376441 : Forces 13 101 14 [1,4,0,3,0,6,8,12,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376442 : Forces 13 101 14 [1,4,13,3,0,6,8,12,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376443 : Forces 13 101 14 [1,4,0,3,13,6,8,12,11,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step301888 : Forces 13 101 13 [1,4,0,3,0,6,8,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step376441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376442⟩, True.intro⟩, step376443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209673 : Forces 13 101 12 [1,4,0,3,0,6,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step301885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301886⟩, True.intro⟩, step301887⟩, True.intro⟩, True.intro⟩, step301888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133768 : Forces 13 101 11 [1,4,0,3,0,6,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step209669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209670⟩, True.intro⟩, step209671⟩, True.intro⟩, True.intro⟩, step209672⟩, step209673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74125 : Forces 13 101 10 [1,4,0,3,0,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step133763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133764⟩, True.intro⟩, step133765⟩, True.intro⟩, True.intro⟩, step133766⟩, step133767⟩, step133768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34728 : Forces 13 101 9 [1,4,0,3,0,6,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74125
  decide +kernel

theorem step133769 : Forces 13 101 11 [1,4,0,3,0,6,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133770 : Forces 13 101 11 [1,4,10,3,0,6,0,8,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step209674 : Forces 13 101 12 [1,4,0,3,10,6,0,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step209675 : Forces 13 101 12 [1,4,11,3,10,6,0,8,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step209676 : Forces 13 101 12 [1,4,0,3,10,6,11,8,0,0,7,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step209677 : Forces 13 101 12 [1,4,0,3,10,6,0,8,11,0,7,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step301889 : Forces 13 101 13 [1,4,0,3,10,6,0,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step301890 : Forces 13 101 13 [1,4,12,3,10,6,0,8,0,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step301891 : Forces 13 101 13 [1,4,0,3,10,6,12,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step301892 : Forces 13 101 13 [1,4,0,3,10,6,0,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step209678 : Forces 13 101 12 [1,4,0,3,10,6,0,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step301889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301891⟩, True.intro⟩, step301892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133771 : Forces 13 101 11 [1,4,0,3,10,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step209674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209676⟩, True.intro⟩, step209677⟩, step209678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209679 : Forces 13 101 12 [1,4,0,3,0,6,10,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step209680 : Forces 13 101 12 [1,4,11,3,0,6,10,8,0,0,7,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step301893 : Forces 13 101 13 [1,4,0,3,11,6,10,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step301894 : Forces 13 101 13 [1,4,12,3,11,6,10,8,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step301895 : Forces 13 101 13 [1,4,0,3,11,6,10,8,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step376444 : Forces 13 101 14 [1,4,0,3,11,6,10,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376445 : Forces 13 101 14 [1,4,13,3,11,6,10,8,0,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step376446 : Forces 13 101 14 [1,4,0,3,11,6,10,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step301896 : Forces 13 101 13 [1,4,0,3,11,6,10,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step376444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209681 : Forces 13 101 12 [1,4,0,3,11,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step301893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301895⟩, step301896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301897 : Forces 13 101 13 [1,4,0,3,0,6,10,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301898 : Forces 13 101 13 [1,4,12,3,0,6,10,8,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step301899 : Forces 13 101 13 [1,4,0,3,12,6,10,8,11,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step301900 : Forces 13 101 13 [1,4,0,3,0,6,10,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step209682 : Forces 13 101 12 [1,4,0,3,0,6,10,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step301897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301898⟩, True.intro⟩, step301899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209683 : Forces 13 101 12 [1,4,0,3,0,6,10,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step133772 : Forces 13 101 11 [1,4,0,3,0,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step209679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209680⟩, True.intro⟩, step209681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209682⟩, step209683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209684 : Forces 13 101 12 [1,4,0,3,0,6,0,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209685 : Forces 13 101 12 [1,4,11,3,0,6,0,8,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step301901 : Forces 13 101 13 [1,4,0,3,11,6,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step301902 : Forces 13 101 13 [1,4,12,3,11,6,0,8,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step301903 : Forces 13 101 13 [1,4,0,3,11,6,12,8,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step376447 : Forces 13 101 14 [1,4,0,3,11,6,0,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step376448 : Forces 13 101 14 [1,4,13,3,11,6,0,8,10,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step376449 : Forces 13 101 14 [1,4,0,3,11,6,13,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step301904 : Forces 13 101 13 [1,4,0,3,11,6,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step376447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209686 : Forces 13 101 12 [1,4,0,3,11,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step301901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301903⟩, True.intro⟩, True.intro⟩, step301904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301905 : Forces 13 101 13 [1,4,0,3,0,6,11,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301906 : Forces 13 101 13 [1,4,12,3,0,6,11,8,10,0,7,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step301907 : Forces 13 101 13 [1,4,0,3,12,6,11,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step301908 : Forces 13 101 13 [1,4,0,3,0,6,11,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step209687 : Forces 13 101 12 [1,4,0,3,0,6,11,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step301905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301906⟩, True.intro⟩, step301907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209688 : Forces 13 101 12 [1,4,0,3,0,6,0,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step133773 : Forces 13 101 11 [1,4,0,3,0,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step209684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209685⟩, True.intro⟩, step209686⟩, True.intro⟩, step209687⟩, True.intro⟩, True.intro⟩, step209688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209689 : Forces 13 101 12 [1,4,0,3,0,6,0,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209690 : Forces 13 101 12 [1,4,11,3,0,6,0,8,0,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step209691 : Forces 13 101 12 [1,4,0,3,11,6,0,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step209692 : Forces 13 101 12 [1,4,0,3,0,6,11,8,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step209693 : Forces 13 101 12 [1,4,0,3,0,6,0,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step133774 : Forces 13 101 11 [1,4,0,3,0,6,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step209689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209690⟩, True.intro⟩, step209691⟩, True.intro⟩, step209692⟩, True.intro⟩, step209693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74126 : Forces 13 101 10 [1,4,0,3,0,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step133769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133770⟩, True.intro⟩, step133771⟩, True.intro⟩, step133772⟩, True.intro⟩, step133773⟩, step133774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34729 : Forces 13 101 9 [1,4,0,3,0,6,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74126
  decide +kernel

theorem step133775 : Forces 13 101 11 [1,4,0,3,0,6,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133776 : Forces 13 101 11 [1,4,10,3,0,6,0,0,8,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step209694 : Forces 13 101 12 [1,4,0,3,10,6,0,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step209695 : Forces 13 101 12 [1,4,11,3,10,6,0,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step301909 : Forces 13 101 13 [1,4,0,3,10,6,11,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step301910 : Forces 13 101 13 [1,4,12,3,10,6,11,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step417905 : Forces 13 101 15 [1,4,0,3,10,6,11,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step417906 : Forces 13 101 15 [1,4,14,3,10,6,11,12,8,0,7,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step417907 : Forces 13 101 15 [1,4,0,3,10,6,11,12,8,14,7,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step376450 : Forces 13 101 14 [1,4,0,3,10,6,11,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step417905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301911 : Forces 13 101 13 [1,4,0,3,10,6,11,12,8,0,7,2] [] Required := by
  refine advance 3 5 ?_ step376450
  decide +kernel

theorem step301912 : Forces 13 101 13 [1,4,0,3,10,6,11,0,8,12,7,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step209696 : Forces 13 101 12 [1,4,0,3,10,6,11,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step301909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301911⟩, True.intro⟩, step301912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209697 : Forces 13 101 12 [1,4,0,3,10,6,0,11,8,0,7,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step209698 : Forces 13 101 12 [1,4,0,3,10,6,0,0,8,11,7,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step133777 : Forces 13 101 11 [1,4,0,3,10,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step209694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209696⟩, step209697⟩, True.intro⟩, step209698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209699 : Forces 13 101 12 [1,4,0,3,0,6,10,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step209700 : Forces 13 101 12 [1,4,11,3,0,6,10,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step301913 : Forces 13 101 13 [1,4,0,3,11,6,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step301914 : Forces 13 101 13 [1,4,12,3,11,6,10,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step301915 : Forces 13 101 13 [1,4,0,3,11,6,10,12,8,0,7,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step301916 : Forces 13 101 13 [1,4,0,3,11,6,10,0,8,12,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step209701 : Forces 13 101 12 [1,4,0,3,11,6,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step301913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301915⟩, True.intro⟩, step301916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301917 : Forces 13 101 13 [1,4,0,3,0,6,10,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301918 : Forces 13 101 13 [1,4,12,3,0,6,10,11,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step301919 : Forces 13 101 13 [1,4,0,3,12,6,10,11,8,0,7,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step301920 : Forces 13 101 13 [1,4,0,3,0,6,10,11,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step209702 : Forces 13 101 12 [1,4,0,3,0,6,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step301917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301918⟩, True.intro⟩, step301919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301921 : Forces 13 101 13 [1,4,0,3,0,6,10,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step301922 : Forces 13 101 13 [1,4,12,3,0,6,10,0,8,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step301923 : Forces 13 101 13 [1,4,0,3,12,6,10,0,8,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step301924 : Forces 13 101 13 [1,4,0,3,0,6,10,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step209703 : Forces 13 101 12 [1,4,0,3,0,6,10,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step301921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301922⟩, True.intro⟩, step301923⟩, True.intro⟩, True.intro⟩, step301924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133778 : Forces 13 101 11 [1,4,0,3,0,6,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step209699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209700⟩, True.intro⟩, step209701⟩, True.intro⟩, True.intro⟩, step209702⟩, True.intro⟩, step209703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209704 : Forces 13 101 12 [1,4,0,3,0,6,0,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209705 : Forces 13 101 12 [1,4,11,3,0,6,0,10,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step301925 : Forces 13 101 13 [1,4,0,3,11,6,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step301926 : Forces 13 101 13 [1,4,12,3,11,6,0,10,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step301927 : Forces 13 101 13 [1,4,0,3,11,6,12,10,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step301928 : Forces 13 101 13 [1,4,0,3,11,6,0,10,8,12,7,2] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step209706 : Forces 13 101 12 [1,4,0,3,11,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step301925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301927⟩, True.intro⟩, True.intro⟩, step301928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301929 : Forces 13 101 13 [1,4,0,3,0,6,11,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301930 : Forces 13 101 13 [1,4,12,3,0,6,11,10,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step301931 : Forces 13 101 13 [1,4,0,3,12,6,11,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step301932 : Forces 13 101 13 [1,4,0,3,0,6,11,10,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step209707 : Forces 13 101 12 [1,4,0,3,0,6,11,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step301929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301930⟩, True.intro⟩, step301931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209708 : Forces 13 101 12 [1,4,0,3,0,6,0,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step133779 : Forces 13 101 11 [1,4,0,3,0,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step209704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209705⟩, True.intro⟩, step209706⟩, True.intro⟩, step209707⟩, True.intro⟩, True.intro⟩, step209708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209709 : Forces 13 101 12 [1,4,0,3,0,6,0,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209710 : Forces 13 101 12 [1,4,11,3,0,6,0,0,8,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step209711 : Forces 13 101 12 [1,4,0,3,11,6,0,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step209712 : Forces 13 101 12 [1,4,0,3,0,6,11,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step209713 : Forces 13 101 12 [1,4,0,3,0,6,0,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step133780 : Forces 13 101 11 [1,4,0,3,0,6,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step209709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209710⟩, True.intro⟩, step209711⟩, True.intro⟩, step209712⟩, step209713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74127 : Forces 13 101 10 [1,4,0,3,0,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step133775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133776⟩, True.intro⟩, step133777⟩, True.intro⟩, step133778⟩, step133779⟩, True.intro⟩, step133780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34730 : Forces 13 101 9 [1,4,0,3,0,6,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74127
  decide +kernel

theorem step133781 : Forces 13 101 11 [1,4,0,3,0,6,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133782 : Forces 13 101 11 [1,4,10,3,0,6,0,0,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step209714 : Forces 13 101 12 [1,4,0,3,10,6,0,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step209715 : Forces 13 101 12 [1,4,11,3,10,6,0,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step209716 : Forces 13 101 12 [1,4,0,3,10,6,11,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step301933 : Forces 13 101 13 [1,4,0,3,10,6,0,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step301934 : Forces 13 101 13 [1,4,12,3,10,6,0,11,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step417908 : Forces 13 101 15 [1,4,0,3,10,6,12,11,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417909 : Forces 13 101 15 [1,4,14,3,10,6,12,11,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step417910 : Forces 13 101 15 [1,4,0,3,10,6,12,11,14,8,7,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step376451 : Forces 13 101 14 [1,4,0,3,10,6,12,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step417908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301935 : Forces 13 101 13 [1,4,0,3,10,6,12,11,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step376451
  decide +kernel

theorem step417911 : Forces 13 101 15 [1,4,0,3,10,6,0,11,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step417912 : Forces 13 101 15 [1,4,14,3,10,6,0,11,12,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step417913 : Forces 13 101 15 [1,4,0,3,10,6,14,11,12,8,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step376452 : Forces 13 101 14 [1,4,0,3,10,6,0,11,12,8,7,2] [] Required := by
  refine splitGap ?_ step417911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301936 : Forces 13 101 13 [1,4,0,3,10,6,0,11,12,8,7,2] [] Required := by
  refine advance 3 5 ?_ step376452
  decide +kernel

theorem step209717 : Forces 13 101 12 [1,4,0,3,10,6,0,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step301933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301935⟩, True.intro⟩, step301936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209718 : Forces 13 101 12 [1,4,0,3,10,6,0,0,11,8,7,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step133783 : Forces 13 101 11 [1,4,0,3,10,6,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step209714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209716⟩, step209717⟩, step209718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209719 : Forces 13 101 12 [1,4,0,3,0,6,10,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step209720 : Forces 13 101 12 [1,4,11,3,0,6,10,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step209721 : Forces 13 101 12 [1,4,0,3,11,6,10,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step301937 : Forces 13 101 13 [1,4,0,3,0,6,10,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step301938 : Forces 13 101 13 [1,4,12,3,0,6,10,11,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step301939 : Forces 13 101 13 [1,4,0,3,12,6,10,11,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step301940 : Forces 13 101 13 [1,4,0,3,0,6,10,11,12,8,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step209722 : Forces 13 101 12 [1,4,0,3,0,6,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step301937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301938⟩, True.intro⟩, step301939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301941 : Forces 13 101 13 [1,4,0,3,0,6,10,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step301942 : Forces 13 101 13 [1,4,12,3,0,6,10,0,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step301943 : Forces 13 101 13 [1,4,0,3,12,6,10,0,11,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step301944 : Forces 13 101 13 [1,4,0,3,0,6,10,12,11,8,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step209723 : Forces 13 101 12 [1,4,0,3,0,6,10,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step301941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301942⟩, True.intro⟩, step301943⟩, True.intro⟩, True.intro⟩, step301944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133784 : Forces 13 101 11 [1,4,0,3,0,6,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step209719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209720⟩, True.intro⟩, step209721⟩, True.intro⟩, True.intro⟩, step209722⟩, step209723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209724 : Forces 13 101 12 [1,4,0,3,0,6,0,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209725 : Forces 13 101 12 [1,4,11,3,0,6,0,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step209726 : Forces 13 101 12 [1,4,0,3,11,6,0,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step209727 : Forces 13 101 12 [1,4,0,3,0,6,11,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step301945 : Forces 13 101 13 [1,4,0,3,0,6,0,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step301946 : Forces 13 101 13 [1,4,12,3,0,6,0,10,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step301947 : Forces 13 101 13 [1,4,0,3,12,6,0,10,11,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step301948 : Forces 13 101 13 [1,4,0,3,0,6,12,10,11,8,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step209728 : Forces 13 101 12 [1,4,0,3,0,6,0,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step301945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301946⟩, True.intro⟩, step301947⟩, True.intro⟩, step301948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133785 : Forces 13 101 11 [1,4,0,3,0,6,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step209724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209725⟩, True.intro⟩, step209726⟩, True.intro⟩, step209727⟩, True.intro⟩, step209728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209729 : Forces 13 101 12 [1,4,0,3,0,6,0,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209730 : Forces 13 101 12 [1,4,11,3,0,6,0,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step209731 : Forces 13 101 12 [1,4,0,3,11,6,0,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step209732 : Forces 13 101 12 [1,4,0,3,0,6,11,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step301949 : Forces 13 101 13 [1,4,0,3,0,6,0,11,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step301950 : Forces 13 101 13 [1,4,12,3,0,6,0,11,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step301951 : Forces 13 101 13 [1,4,0,3,12,6,0,11,10,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step301952 : Forces 13 101 13 [1,4,0,3,0,6,12,11,10,8,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step209733 : Forces 13 101 12 [1,4,0,3,0,6,0,11,10,8,7,2] [] Required := by
  refine splitGap ?_ step301949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301950⟩, True.intro⟩, step301951⟩, True.intro⟩, step301952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133786 : Forces 13 101 11 [1,4,0,3,0,6,0,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step209729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209730⟩, True.intro⟩, step209731⟩, True.intro⟩, step209732⟩, step209733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74128 : Forces 13 101 10 [1,4,0,3,0,6,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step133781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133782⟩, True.intro⟩, step133783⟩, True.intro⟩, step133784⟩, step133785⟩, step133786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34731 : Forces 13 101 9 [1,4,0,3,0,6,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step74128
  decide +kernel

theorem step15475 : Forces 13 101 8 [1,4,0,3,0,6,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step34725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34726⟩, True.intro⟩, step34727⟩, True.intro⟩, step34728⟩, step34729⟩, step34730⟩, step34731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15476 : Forces 13 101 8 [1,4,0,3,0,0,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step15477 : Forces 13 101 8 [1,4,7,3,0,0,6,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

theorem step15478 : Forces 13 101 8 [1,4,0,3,7,0,6,0,0,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0xcb2cae520e44831441882c518828c2),(555,p 0xcb2caa4a0e44731439882c518828c2),(1111,p 0x6554c8420318c)] ?_
  decide +kernel

end Pure13L101
