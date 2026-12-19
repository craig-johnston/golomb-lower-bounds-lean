import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87000 : Forces 13 101 10 [1,6,0,4,0,0,0,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step87001 : Forces 13 101 10 [1,6,9,4,0,0,0,0,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step87002 : Forces 13 101 10 [1,6,0,4,9,0,0,0,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step148760 : Forces 13 101 11 [1,6,0,4,0,9,0,0,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step148761 : Forces 13 101 11 [1,6,10,4,0,9,0,0,0,8,3,2] [] Required := by
  refine priced 3 [(1,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step148762 : Forces 13 101 11 [1,6,0,4,10,9,0,0,0,8,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x65344839839ca2c418820c2),(2857,p 0x9a239ce)] ?_
  decide +kernel

theorem step319681 : Forces 13 101 13 [1,6,0,4,0,9,10,0,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step319682 : Forces 13 101 13 [1,6,12,4,0,9,10,0,0,8,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step319683 : Forces 13 101 13 [1,6,0,4,12,9,10,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step424899 : Forces 13 101 15 [1,6,0,4,0,9,10,12,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424900 : Forces 13 101 15 [1,6,14,4,0,9,10,12,0,8,3,2] [] Required := by
  refine priced 5 [(1,p 0x1925281a3148)] ?_
  decide +kernel

theorem step441731 : Forces 13 101 16 [1,6,0,4,14,9,10,12,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441732 : Forces 13 101 16 [1,6,15,4,14,9,10,12,0,8,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step441733 : Forces 13 101 16 [1,6,0,4,14,9,10,12,15,8,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step424901 : Forces 13 101 15 [1,6,0,4,14,9,10,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step441731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424902 : Forces 13 101 15 [1,6,0,4,0,9,10,12,14,8,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step388286 : Forces 13 101 14 [1,6,0,4,0,9,10,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step424899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424900⟩, True.intro⟩, step424901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319684 : Forces 13 101 13 [1,6,0,4,0,9,10,12,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388286
  decide +kernel

theorem step319685 : Forces 13 101 13 [1,6,0,4,0,9,10,0,12,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1321071a314824418820c2),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step226694 : Forces 13 101 12 [1,6,0,4,0,9,10,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step319681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319682⟩, True.intro⟩, step319683⟩, True.intro⟩, True.intro⟩, step319684⟩, step319685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148763 : Forces 13 101 11 [1,6,0,4,0,9,10,0,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step226694
  decide +kernel

theorem step319686 : Forces 13 101 13 [1,6,0,4,0,9,0,10,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319687 : Forces 13 101 13 [1,6,12,4,0,9,0,10,0,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step319688 : Forces 13 101 13 [1,6,0,4,12,9,0,10,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step424903 : Forces 13 101 15 [1,6,0,4,0,9,12,10,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424904 : Forces 13 101 15 [1,6,14,4,0,9,12,10,0,8,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step441734 : Forces 13 101 16 [1,6,0,4,14,9,12,10,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441735 : Forces 13 101 16 [1,6,15,4,14,9,12,10,0,8,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step441736 : Forces 13 101 16 [1,6,0,4,14,9,12,10,15,8,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step424905 : Forces 13 101 15 [1,6,0,4,14,9,12,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step441734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424906 : Forces 13 101 15 [1,6,0,4,0,9,12,10,14,8,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step388287 : Forces 13 101 14 [1,6,0,4,0,9,12,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step424903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424904⟩, True.intro⟩, step424905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319689 : Forces 13 101 13 [1,6,0,4,0,9,12,10,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388287
  decide +kernel

theorem step319690 : Forces 13 101 13 [1,6,0,4,0,9,0,10,12,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step226695 : Forces 13 101 12 [1,6,0,4,0,9,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step319686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319687⟩, True.intro⟩, step319688⟩, True.intro⟩, step319689⟩, True.intro⟩, step319690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148764 : Forces 13 101 11 [1,6,0,4,0,9,0,10,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step226695
  decide +kernel

theorem step148765 : Forces 13 101 11 [1,6,0,4,0,9,0,0,10,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] ?_
  decide +kernel

theorem step87003 : Forces 13 101 10 [1,6,0,4,0,9,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step148760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148761⟩, True.intro⟩, step148762⟩, True.intro⟩, step148763⟩, step148764⟩, step148765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148766 : Forces 13 101 11 [1,6,0,4,0,0,9,0,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step148767 : Forces 13 101 11 [1,6,10,4,0,0,9,0,0,8,3,2] [] Required := by
  refine priced 10005 [(303,p 0xcb2620e4d11ca40e51852882942),(152,p 0xcb2620e4511ca40c51852882942),(1060,p 0x1744841c79a2948),(1061,p 0x4d121071e294a)] ?_
  decide +kernel

theorem step148768 : Forces 13 101 11 [1,6,0,4,10,0,9,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x990840631818c6)] ?_
  decide +kernel

theorem step319691 : Forces 13 101 13 [1,6,0,4,0,10,9,0,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step319692 : Forces 13 101 13 [1,6,12,4,0,10,9,0,0,8,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step319693 : Forces 13 101 13 [1,6,0,4,12,10,9,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step424907 : Forces 13 101 15 [1,6,0,4,0,10,9,12,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424908 : Forces 13 101 15 [1,6,14,4,0,10,9,12,0,8,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step441737 : Forces 13 101 16 [1,6,0,4,14,10,9,12,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441738 : Forces 13 101 16 [1,6,15,4,14,10,9,12,0,8,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step441739 : Forces 13 101 16 [1,6,0,4,14,10,9,12,15,8,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step424909 : Forces 13 101 15 [1,6,0,4,14,10,9,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step441737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441740 : Forces 13 101 16 [1,6,0,4,0,10,9,12,14,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441741 : Forces 13 101 16 [1,6,15,4,0,10,9,12,14,8,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step441742 : Forces 13 101 16 [1,6,0,4,15,10,9,12,14,8,3,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step424910 : Forces 13 101 15 [1,6,0,4,0,10,9,12,14,8,3,2] [] Required := by
  refine splitGap ?_ step441740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441741⟩, True.intro⟩, step441742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388288 : Forces 13 101 14 [1,6,0,4,0,10,9,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step424907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424908⟩, True.intro⟩, step424909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319694 : Forces 13 101 13 [1,6,0,4,0,10,9,12,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388288
  decide +kernel

theorem step319695 : Forces 13 101 13 [1,6,0,4,0,10,9,0,12,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1321071a314824418820c2),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step226696 : Forces 13 101 12 [1,6,0,4,0,10,9,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step319691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319692⟩, True.intro⟩, step319693⟩, True.intro⟩, True.intro⟩, step319694⟩, step319695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148769 : Forces 13 101 11 [1,6,0,4,0,10,9,0,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step226696
  decide +kernel

theorem step319696 : Forces 13 101 13 [1,6,0,4,0,0,9,10,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step319697 : Forces 13 101 13 [1,6,12,4,0,0,9,10,0,8,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step319698 : Forces 13 101 13 [1,6,0,4,12,0,9,10,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step424911 : Forces 13 101 15 [1,6,0,4,0,12,9,10,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424912 : Forces 13 101 15 [1,6,14,4,0,12,9,10,0,8,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step441743 : Forces 13 101 16 [1,6,0,4,14,12,9,10,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441744 : Forces 13 101 16 [1,6,15,4,14,12,9,10,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441745 : Forces 13 101 16 [1,6,0,4,14,12,9,10,15,8,3,2] [] Required := by
  refine collision 4 6 8 11 26 ?_
  decide +kernel

theorem step424913 : Forces 13 101 15 [1,6,0,4,14,12,9,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step441743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441746 : Forces 13 101 16 [1,6,0,4,0,12,9,10,14,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441747 : Forces 13 101 16 [1,6,15,4,0,12,9,10,14,8,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step441748 : Forces 13 101 16 [1,6,0,4,15,12,9,10,14,8,3,2] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step424914 : Forces 13 101 15 [1,6,0,4,0,12,9,10,14,8,3,2] [] Required := by
  refine splitGap ?_ step441746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441747⟩, True.intro⟩, step441748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388289 : Forces 13 101 14 [1,6,0,4,0,12,9,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step424911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424912⟩, True.intro⟩, step424913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319699 : Forces 13 101 13 [1,6,0,4,0,12,9,10,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388289
  decide +kernel

theorem step319700 : Forces 13 101 13 [1,6,0,4,0,0,9,10,12,8,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] ?_
  decide +kernel

theorem step226697 : Forces 13 101 12 [1,6,0,4,0,0,9,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step319696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319697⟩, True.intro⟩, step319698⟩, step319699⟩, True.intro⟩, True.intro⟩, step319700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148770 : Forces 13 101 11 [1,6,0,4,0,0,9,10,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step226697
  decide +kernel

theorem step148771 : Forces 13 101 11 [1,6,0,4,0,0,9,0,10,8,3,2] [] Required := by
  refine priced 9998 [(769,p 0x5c941c89e31482c418820c2),(769,p 0x4c841c79a314824418820c2),(2308,p 0x21081a294a)] ?_
  decide +kernel

theorem step87004 : Forces 13 101 10 [1,6,0,4,0,0,9,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step148766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148767⟩, True.intro⟩, step148768⟩, step148769⟩, True.intro⟩, step148770⟩, step148771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148772 : Forces 13 101 11 [1,6,0,4,0,0,0,9,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step148773 : Forces 13 101 11 [1,6,10,4,0,0,0,9,0,8,3,2] [] Required := by
  refine priced 3 [(1,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step148774 : Forces 13 101 11 [1,6,0,4,10,0,0,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c631818c6)] ?_
  decide +kernel

theorem step319701 : Forces 13 101 13 [1,6,0,4,0,10,0,9,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319702 : Forces 13 101 13 [1,6,12,4,0,10,0,9,0,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step319703 : Forces 13 101 13 [1,6,0,4,12,10,0,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step424915 : Forces 13 101 15 [1,6,0,4,0,10,12,9,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424916 : Forces 13 101 15 [1,6,14,4,0,10,12,9,0,8,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step441749 : Forces 13 101 16 [1,6,0,4,14,10,12,9,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441750 : Forces 13 101 16 [1,6,15,4,14,10,12,9,0,8,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step441751 : Forces 13 101 16 [1,6,0,4,14,10,12,9,15,8,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step424917 : Forces 13 101 15 [1,6,0,4,14,10,12,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step441749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424918 : Forces 13 101 15 [1,6,0,4,0,10,12,9,14,8,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step388290 : Forces 13 101 14 [1,6,0,4,0,10,12,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step424915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424916⟩, True.intro⟩, step424917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319704 : Forces 13 101 13 [1,6,0,4,0,10,12,9,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388290
  decide +kernel

theorem step319705 : Forces 13 101 13 [1,6,0,4,0,10,0,9,12,8,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61a31482c418820c2),(2857,p 0x739c294a)] ?_
  decide +kernel

theorem step226698 : Forces 13 101 12 [1,6,0,4,0,10,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step319701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319702⟩, True.intro⟩, step319703⟩, True.intro⟩, step319704⟩, True.intro⟩, step319705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148775 : Forces 13 101 11 [1,6,0,4,0,10,0,9,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step226698
  decide +kernel

theorem step319706 : Forces 13 101 13 [1,6,0,4,0,0,10,9,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step319707 : Forces 13 101 13 [1,6,12,4,0,0,10,9,0,8,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step319708 : Forces 13 101 13 [1,6,0,4,12,0,10,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step424919 : Forces 13 101 15 [1,6,0,4,0,12,10,9,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441752 : Forces 13 101 16 [1,6,14,4,0,12,10,9,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step441753 : Forces 13 101 16 [1,6,14,4,15,12,10,9,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step441754 : Forces 13 101 16 [1,6,14,4,0,12,10,9,15,8,3,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step424920 : Forces 13 101 15 [1,6,14,4,0,12,10,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step441752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441755 : Forces 13 101 16 [1,6,0,4,14,12,10,9,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441756 : Forces 13 101 16 [1,6,15,4,14,12,10,9,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441757 : Forces 13 101 16 [1,6,0,4,14,12,10,9,15,8,3,2] [] Required := by
  refine collision 4 6 8 11 26 ?_
  decide +kernel

theorem step424921 : Forces 13 101 15 [1,6,0,4,14,12,10,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step441755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424922 : Forces 13 101 15 [1,6,0,4,0,12,10,9,14,8,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step388291 : Forces 13 101 14 [1,6,0,4,0,12,10,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step424919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424920⟩, True.intro⟩, step424921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319709 : Forces 13 101 13 [1,6,0,4,0,12,10,9,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388291
  decide +kernel

theorem step319710 : Forces 13 101 13 [1,6,0,4,0,0,10,9,12,8,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] ?_
  decide +kernel

theorem step226699 : Forces 13 101 12 [1,6,0,4,0,0,10,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step319706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319707⟩, True.intro⟩, step319708⟩, step319709⟩, True.intro⟩, True.intro⟩, step319710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148776 : Forces 13 101 11 [1,6,0,4,0,0,10,9,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step226699
  decide +kernel

theorem step148777 : Forces 13 101 11 [1,6,0,4,0,0,0,9,10,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step87005 : Forces 13 101 10 [1,6,0,4,0,0,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step148772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148773⟩, True.intro⟩, step148774⟩, step148775⟩, step148776⟩, True.intro⟩, step148777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87006 : Forces 13 101 10 [1,6,0,4,0,0,0,0,9,8,3,2] [] Required := by
  refine priced 10000 [(526,p 0xca689e31482c418820c2),(1053,p 0x9a279a314824418820c2),(2632,p 0x2279a294a)] ?_
  decide +kernel

theorem step42072 : Forces 13 101 9 [1,6,0,4,0,0,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step87000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87001⟩, True.intro⟩, step87002⟩, step87003⟩, step87004⟩, step87005⟩, step87006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
