import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72544 : Forces 13 101 10 [1,3,0,8,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step72545 : Forces 13 101 10 [1,3,9,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step131674 : Forces 13 101 11 [1,3,0,8,9,6,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step131675 : Forces 13 101 11 [1,3,10,8,9,6,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step206998 : Forces 13 101 12 [1,3,0,8,9,6,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206999 : Forces 13 101 12 [1,3,11,8,9,6,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step298579 : Forces 13 101 13 [1,3,0,8,9,6,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298580 : Forces 13 101 13 [1,3,12,8,9,6,10,11,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step298581 : Forces 13 101 13 [1,3,0,8,9,6,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step298582 : Forces 13 101 13 [1,3,0,8,9,6,10,11,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207000 : Forces 13 101 12 [1,3,0,8,9,6,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step298579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298581⟩, step298582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298583 : Forces 13 101 13 [1,3,0,8,9,6,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298584 : Forces 13 101 13 [1,3,12,8,9,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step298585 : Forces 13 101 13 [1,3,0,8,9,6,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step298586 : Forces 13 101 13 [1,3,0,8,9,6,10,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207001 : Forces 13 101 12 [1,3,0,8,9,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step298583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298585⟩, True.intro⟩, step298586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207002 : Forces 13 101 12 [1,3,0,8,9,6,10,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131676 : Forces 13 101 11 [1,3,0,8,9,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207000⟩, step207001⟩, step207002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207003 : Forces 13 101 12 [1,3,0,8,9,6,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step207004 : Forces 13 101 12 [1,3,11,8,9,6,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step207005 : Forces 13 101 12 [1,3,0,8,9,6,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step298587 : Forces 13 101 13 [1,3,0,8,9,6,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298588 : Forces 13 101 13 [1,3,12,8,9,6,0,10,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step374828 : Forces 13 101 14 [1,3,0,8,9,6,12,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374829 : Forces 13 101 14 [1,3,13,8,9,6,12,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step374830 : Forces 13 101 14 [1,3,0,8,9,6,12,10,11,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step298589 : Forces 13 101 13 [1,3,0,8,9,6,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step374828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298590 : Forces 13 101 13 [1,3,0,8,9,6,0,10,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207006 : Forces 13 101 12 [1,3,0,8,9,6,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step298587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298589⟩, True.intro⟩, True.intro⟩, step298590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298591 : Forces 13 101 13 [1,3,0,8,9,6,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step298592 : Forces 13 101 13 [1,3,12,8,9,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298593 : Forces 13 101 13 [1,3,0,8,9,6,12,10,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step298594 : Forces 13 101 13 [1,3,0,8,9,6,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step207007 : Forces 13 101 12 [1,3,0,8,9,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step298591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298593⟩, True.intro⟩, step298594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131677 : Forces 13 101 11 [1,3,0,8,9,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207005⟩, True.intro⟩, step207006⟩, step207007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207008 : Forces 13 101 12 [1,3,0,8,9,6,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step207009 : Forces 13 101 12 [1,3,11,8,9,6,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step207010 : Forces 13 101 12 [1,3,0,8,9,6,11,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step298595 : Forces 13 101 13 [1,3,0,8,9,6,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298596 : Forces 13 101 13 [1,3,12,8,9,6,0,11,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step298597 : Forces 13 101 13 [1,3,0,8,9,6,12,11,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step298598 : Forces 13 101 13 [1,3,0,8,9,6,0,11,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207011 : Forces 13 101 12 [1,3,0,8,9,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step298595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298597⟩, True.intro⟩, True.intro⟩, step298598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298599 : Forces 13 101 13 [1,3,0,8,9,6,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step298600 : Forces 13 101 13 [1,3,12,8,9,6,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298601 : Forces 13 101 13 [1,3,0,8,9,6,12,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step374831 : Forces 13 101 14 [1,3,0,8,9,6,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374832 : Forces 13 101 14 [1,3,13,8,9,6,0,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374833 : Forces 13 101 14 [1,3,0,8,9,6,13,12,10,11,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step298602 : Forces 13 101 13 [1,3,0,8,9,6,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step374831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207012 : Forces 13 101 12 [1,3,0,8,9,6,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step298599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298601⟩, step298602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131678 : Forces 13 101 11 [1,3,0,8,9,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207010⟩, step207011⟩, True.intro⟩, step207012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131679 : Forces 13 101 11 [1,3,0,8,9,6,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72546 : Forces 13 101 10 [1,3,0,8,9,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131676⟩, step131677⟩, step131678⟩, step131679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131680 : Forces 13 101 11 [1,3,0,8,0,6,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step131681 : Forces 13 101 11 [1,3,10,8,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step207013 : Forces 13 101 12 [1,3,0,8,10,6,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step207014 : Forces 13 101 12 [1,3,11,8,10,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step298603 : Forces 13 101 13 [1,3,0,8,10,6,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298604 : Forces 13 101 13 [1,3,12,8,10,6,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step374834 : Forces 13 101 14 [1,3,0,8,10,6,9,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374835 : Forces 13 101 14 [1,3,13,8,10,6,9,11,12,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step374836 : Forces 13 101 14 [1,3,0,8,10,6,9,11,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298605 : Forces 13 101 13 [1,3,0,8,10,6,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step374834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374837 : Forces 13 101 14 [1,3,0,8,10,6,9,11,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374838 : Forces 13 101 14 [1,3,13,8,10,6,9,11,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374839 : Forces 13 101 14 [1,3,0,8,10,6,9,11,13,12,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step298606 : Forces 13 101 13 [1,3,0,8,10,6,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step374837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207015 : Forces 13 101 12 [1,3,0,8,10,6,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step298603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298605⟩, step298606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298607 : Forces 13 101 13 [1,3,0,8,10,6,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298608 : Forces 13 101 13 [1,3,12,8,10,6,9,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step374840 : Forces 13 101 14 [1,3,0,8,10,6,9,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374841 : Forces 13 101 14 [1,3,13,8,10,6,9,12,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step374842 : Forces 13 101 14 [1,3,0,8,10,6,9,12,11,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step298609 : Forces 13 101 13 [1,3,0,8,10,6,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step374840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374843 : Forces 13 101 14 [1,3,0,8,10,6,9,0,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step374844 : Forces 13 101 14 [1,3,13,8,10,6,9,0,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374845 : Forces 13 101 14 [1,3,0,8,10,6,9,13,11,12,5,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step298610 : Forces 13 101 13 [1,3,0,8,10,6,9,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step374843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207016 : Forces 13 101 12 [1,3,0,8,10,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step298607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298609⟩, True.intro⟩, step298610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207017 : Forces 13 101 12 [1,3,0,8,10,6,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131682 : Forces 13 101 11 [1,3,0,8,10,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step207013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207015⟩, step207016⟩, step207017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207018 : Forces 13 101 12 [1,3,0,8,0,6,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207019 : Forces 13 101 12 [1,3,11,8,0,6,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step207020 : Forces 13 101 12 [1,3,0,8,11,6,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step298611 : Forces 13 101 13 [1,3,0,8,0,6,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298612 : Forces 13 101 13 [1,3,12,8,0,6,9,10,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step374846 : Forces 13 101 14 [1,3,0,8,12,6,9,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374847 : Forces 13 101 14 [1,3,13,8,12,6,9,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step374848 : Forces 13 101 14 [1,3,0,8,12,6,9,10,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step298613 : Forces 13 101 13 [1,3,0,8,12,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step374846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298614 : Forces 13 101 13 [1,3,0,8,0,6,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207021 : Forces 13 101 12 [1,3,0,8,0,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step298611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298612⟩, True.intro⟩, step298613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298615 : Forces 13 101 13 [1,3,0,8,0,6,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step298616 : Forces 13 101 13 [1,3,12,8,0,6,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298617 : Forces 13 101 13 [1,3,0,8,12,6,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step374849 : Forces 13 101 14 [1,3,0,8,0,6,9,10,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374850 : Forces 13 101 14 [1,3,13,8,0,6,9,10,12,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374851 : Forces 13 101 14 [1,3,0,8,13,6,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step298618 : Forces 13 101 13 [1,3,0,8,0,6,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step374849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374850⟩, True.intro⟩, step374851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207022 : Forces 13 101 12 [1,3,0,8,0,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step298615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298616⟩, True.intro⟩, step298617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131683 : Forces 13 101 11 [1,3,0,8,0,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207019⟩, True.intro⟩, step207020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207021⟩, step207022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207023 : Forces 13 101 12 [1,3,0,8,0,6,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step207024 : Forces 13 101 12 [1,3,11,8,0,6,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step298619 : Forces 13 101 13 [1,3,0,8,11,6,9,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298620 : Forces 13 101 13 [1,3,12,8,11,6,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step374852 : Forces 13 101 14 [1,3,0,8,11,6,9,12,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374853 : Forces 13 101 14 [1,3,13,8,11,6,9,12,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step416939 : Forces 13 101 15 [1,3,0,8,11,6,9,12,10,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step416940 : Forces 13 101 15 [1,3,14,8,11,6,9,12,10,13,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step374854 : Forces 13 101 14 [1,3,0,8,11,6,9,12,10,13,5,2] [] Required := by
  refine splitGap ?_ step416939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298621 : Forces 13 101 13 [1,3,0,8,11,6,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step374852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298622 : Forces 13 101 13 [1,3,0,8,11,6,9,0,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207025 : Forces 13 101 12 [1,3,0,8,11,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step298619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298621⟩, True.intro⟩, step298622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298623 : Forces 13 101 13 [1,3,0,8,0,6,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298624 : Forces 13 101 13 [1,3,12,8,0,6,9,11,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step298625 : Forces 13 101 13 [1,3,0,8,12,6,9,11,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step374855 : Forces 13 101 14 [1,3,0,8,0,6,9,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374856 : Forces 13 101 14 [1,3,13,8,0,6,9,11,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374857 : Forces 13 101 14 [1,3,0,8,13,6,9,11,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step298626 : Forces 13 101 13 [1,3,0,8,0,6,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step374855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374856⟩, True.intro⟩, step374857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207026 : Forces 13 101 12 [1,3,0,8,0,6,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step298623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298624⟩, True.intro⟩, step298625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298627 : Forces 13 101 13 [1,3,0,8,0,6,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step298628 : Forces 13 101 13 [1,3,12,8,0,6,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298629 : Forces 13 101 13 [1,3,0,8,12,6,9,0,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step298630 : Forces 13 101 13 [1,3,0,8,0,6,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step207027 : Forces 13 101 12 [1,3,0,8,0,6,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step298627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298628⟩, True.intro⟩, step298629⟩, True.intro⟩, True.intro⟩, step298630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131684 : Forces 13 101 11 [1,3,0,8,0,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207024⟩, True.intro⟩, step207025⟩, True.intro⟩, True.intro⟩, step207026⟩, True.intro⟩, step207027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131685 : Forces 13 101 11 [1,3,0,8,0,6,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72547 : Forces 13 101 10 [1,3,0,8,0,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131681⟩, True.intro⟩, step131682⟩, True.intro⟩, True.intro⟩, step131683⟩, step131684⟩, step131685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131686 : Forces 13 101 11 [1,3,0,8,0,6,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131687 : Forces 13 101 11 [1,3,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step207028 : Forces 13 101 12 [1,3,0,8,10,6,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step207029 : Forces 13 101 12 [1,3,11,8,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step298631 : Forces 13 101 13 [1,3,0,8,10,6,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298632 : Forces 13 101 13 [1,3,12,8,10,6,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step374858 : Forces 13 101 14 [1,3,0,8,10,6,11,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374859 : Forces 13 101 14 [1,3,13,8,10,6,11,9,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step374860 : Forces 13 101 14 [1,3,0,8,10,6,11,9,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298633 : Forces 13 101 13 [1,3,0,8,10,6,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step374858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298634 : Forces 13 101 13 [1,3,0,8,10,6,11,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207030 : Forces 13 101 12 [1,3,0,8,10,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step298631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298633⟩, step298634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298635 : Forces 13 101 13 [1,3,0,8,10,6,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298636 : Forces 13 101 13 [1,3,12,8,10,6,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step298637 : Forces 13 101 13 [1,3,0,8,10,6,12,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step374861 : Forces 13 101 14 [1,3,0,8,10,6,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374862 : Forces 13 101 14 [1,3,13,8,10,6,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374863 : Forces 13 101 14 [1,3,0,8,10,6,13,9,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step298638 : Forces 13 101 13 [1,3,0,8,10,6,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step374861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207031 : Forces 13 101 12 [1,3,0,8,10,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step298635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298637⟩, True.intro⟩, True.intro⟩, step298638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207032 : Forces 13 101 12 [1,3,0,8,10,6,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131688 : Forces 13 101 11 [1,3,0,8,10,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207030⟩, True.intro⟩, step207031⟩, step207032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207033 : Forces 13 101 12 [1,3,0,8,0,6,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207034 : Forces 13 101 12 [1,3,11,8,0,6,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step207035 : Forces 13 101 12 [1,3,0,8,11,6,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step298639 : Forces 13 101 13 [1,3,0,8,0,6,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298640 : Forces 13 101 13 [1,3,12,8,0,6,10,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step298641 : Forces 13 101 13 [1,3,0,8,12,6,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step298642 : Forces 13 101 13 [1,3,0,8,0,6,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207036 : Forces 13 101 12 [1,3,0,8,0,6,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step298639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298640⟩, True.intro⟩, step298641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207037 : Forces 13 101 12 [1,3,0,8,0,6,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131689 : Forces 13 101 11 [1,3,0,8,0,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207034⟩, True.intro⟩, step207035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207036⟩, step207037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207038 : Forces 13 101 12 [1,3,0,8,0,6,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207039 : Forces 13 101 12 [1,3,11,8,0,6,0,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step207040 : Forces 13 101 12 [1,3,0,8,11,6,0,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step298643 : Forces 13 101 13 [1,3,0,8,0,6,11,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298644 : Forces 13 101 13 [1,3,12,8,0,6,11,9,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step298645 : Forces 13 101 13 [1,3,0,8,12,6,11,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step298646 : Forces 13 101 13 [1,3,0,8,0,6,11,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207041 : Forces 13 101 12 [1,3,0,8,0,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step298643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298644⟩, True.intro⟩, step298645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298647 : Forces 13 101 13 [1,3,0,8,0,6,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step298648 : Forces 13 101 13 [1,3,12,8,0,6,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298649 : Forces 13 101 13 [1,3,0,8,12,6,0,9,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step298650 : Forces 13 101 13 [1,3,0,8,0,6,12,9,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step207042 : Forces 13 101 12 [1,3,0,8,0,6,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step298647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298648⟩, True.intro⟩, step298649⟩, True.intro⟩, step298650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131690 : Forces 13 101 11 [1,3,0,8,0,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step207038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207039⟩, True.intro⟩, step207040⟩, True.intro⟩, step207041⟩, True.intro⟩, True.intro⟩, step207042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207043 : Forces 13 101 12 [1,3,0,8,0,6,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207044 : Forces 13 101 12 [1,3,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step207045 : Forces 13 101 12 [1,3,0,8,11,6,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step207046 : Forces 13 101 12 [1,3,0,8,0,6,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step298651 : Forces 13 101 13 [1,3,0,8,0,6,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step298652 : Forces 13 101 13 [1,3,12,8,0,6,0,9,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step298653 : Forces 13 101 13 [1,3,0,8,12,6,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step298654 : Forces 13 101 13 [1,3,0,8,0,6,12,9,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step207047 : Forces 13 101 12 [1,3,0,8,0,6,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step298651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298652⟩, True.intro⟩, step298653⟩, True.intro⟩, step298654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131691 : Forces 13 101 11 [1,3,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step207043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207044⟩, True.intro⟩, step207045⟩, True.intro⟩, step207046⟩, True.intro⟩, step207047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72548 : Forces 13 101 10 [1,3,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131687⟩, True.intro⟩, step131688⟩, True.intro⟩, step131689⟩, True.intro⟩, step131690⟩, step131691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131692 : Forces 13 101 11 [1,3,0,8,0,6,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207048 : Forces 13 101 12 [1,3,10,8,0,6,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step207049 : Forces 13 101 12 [1,3,10,8,11,6,0,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step298655 : Forces 13 101 13 [1,3,10,8,0,6,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step298656 : Forces 13 101 13 [1,3,10,8,12,6,11,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step298657 : Forces 13 101 13 [1,3,10,8,0,6,11,12,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step298658 : Forces 13 101 13 [1,3,10,8,0,6,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207050 : Forces 13 101 12 [1,3,10,8,0,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298656⟩, True.intro⟩, True.intro⟩, step298657⟩, True.intro⟩, step298658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298659 : Forces 13 101 13 [1,3,10,8,0,6,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step298660 : Forces 13 101 13 [1,3,10,8,12,6,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step298661 : Forces 13 101 13 [1,3,10,8,0,6,12,11,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step298662 : Forces 13 101 13 [1,3,10,8,0,6,0,11,9,12,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step207051 : Forces 13 101 12 [1,3,10,8,0,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298660⟩, True.intro⟩, step298661⟩, True.intro⟩, True.intro⟩, step298662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207052 : Forces 13 101 12 [1,3,10,8,0,6,0,0,9,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step131693 : Forces 13 101 11 [1,3,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207049⟩, True.intro⟩, step207050⟩, step207051⟩, True.intro⟩, step207052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207053 : Forces 13 101 12 [1,3,0,8,10,6,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step207054 : Forces 13 101 12 [1,3,11,8,10,6,0,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step298663 : Forces 13 101 13 [1,3,0,8,10,6,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298664 : Forces 13 101 13 [1,3,12,8,10,6,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step374864 : Forces 13 101 14 [1,3,0,8,10,6,11,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374865 : Forces 13 101 14 [1,3,13,8,10,6,11,12,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step374866 : Forces 13 101 14 [1,3,0,8,10,6,11,12,9,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step298665 : Forces 13 101 13 [1,3,0,8,10,6,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step374864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298666 : Forces 13 101 13 [1,3,0,8,10,6,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207055 : Forces 13 101 12 [1,3,0,8,10,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298665⟩, True.intro⟩, step298666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298667 : Forces 13 101 13 [1,3,0,8,10,6,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298668 : Forces 13 101 13 [1,3,12,8,10,6,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step298669 : Forces 13 101 13 [1,3,0,8,10,6,12,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step374867 : Forces 13 101 14 [1,3,0,8,10,6,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374868 : Forces 13 101 14 [1,3,13,8,10,6,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374869 : Forces 13 101 14 [1,3,0,8,10,6,13,11,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step298670 : Forces 13 101 13 [1,3,0,8,10,6,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step374867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207056 : Forces 13 101 12 [1,3,0,8,10,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298669⟩, True.intro⟩, True.intro⟩, step298670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207057 : Forces 13 101 12 [1,3,0,8,10,6,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step131694 : Forces 13 101 11 [1,3,0,8,10,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207055⟩, step207056⟩, True.intro⟩, step207057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207058 : Forces 13 101 12 [1,3,0,8,0,6,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step298671 : Forces 13 101 13 [1,3,11,8,0,6,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step298672 : Forces 13 101 13 [1,3,11,8,12,6,10,0,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a),(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step298673 : Forces 13 101 13 [1,3,11,8,0,6,10,12,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step298674 : Forces 13 101 13 [1,3,11,8,0,6,10,0,9,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step207059 : Forces 13 101 12 [1,3,11,8,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298672⟩, True.intro⟩, True.intro⟩, step298673⟩, True.intro⟩, step298674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298675 : Forces 13 101 13 [1,3,0,8,11,6,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298676 : Forces 13 101 13 [1,3,12,8,11,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step374870 : Forces 13 101 14 [1,3,0,8,11,6,10,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374871 : Forces 13 101 14 [1,3,13,8,11,6,10,12,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step374872 : Forces 13 101 14 [1,3,0,8,11,6,10,12,9,13,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step298677 : Forces 13 101 13 [1,3,0,8,11,6,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step374870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298678 : Forces 13 101 13 [1,3,0,8,11,6,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207060 : Forces 13 101 12 [1,3,0,8,11,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298677⟩, True.intro⟩, step298678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298679 : Forces 13 101 13 [1,3,0,8,0,6,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298680 : Forces 13 101 13 [1,3,12,8,0,6,10,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step298681 : Forces 13 101 13 [1,3,0,8,12,6,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step298682 : Forces 13 101 13 [1,3,0,8,0,6,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step207061 : Forces 13 101 12 [1,3,0,8,0,6,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298680⟩, True.intro⟩, step298681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207062 : Forces 13 101 12 [1,3,0,8,0,6,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131695 : Forces 13 101 11 [1,3,0,8,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207059⟩, True.intro⟩, step207060⟩, True.intro⟩, True.intro⟩, step207061⟩, True.intro⟩, step207062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207063 : Forces 13 101 12 [1,3,0,8,0,6,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207064 : Forces 13 101 12 [1,3,11,8,0,6,0,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step207065 : Forces 13 101 12 [1,3,0,8,11,6,0,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step298683 : Forces 13 101 13 [1,3,0,8,0,6,11,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step374873 : Forces 13 101 14 [1,3,12,8,0,6,11,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step374874 : Forces 13 101 14 [1,3,12,8,13,6,11,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step374875 : Forces 13 101 14 [1,3,12,8,0,6,11,10,9,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step298684 : Forces 13 101 13 [1,3,12,8,0,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step374873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374876 : Forces 13 101 14 [1,3,0,8,12,6,11,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374877 : Forces 13 101 14 [1,3,13,8,12,6,11,10,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step374878 : Forces 13 101 14 [1,3,0,8,12,6,11,10,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step298685 : Forces 13 101 13 [1,3,0,8,12,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step374876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298686 : Forces 13 101 13 [1,3,0,8,0,6,11,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207066 : Forces 13 101 12 [1,3,0,8,0,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step298683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298684⟩, True.intro⟩, step298685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298687 : Forces 13 101 13 [1,3,0,8,0,6,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step298688 : Forces 13 101 13 [1,3,12,8,0,6,0,10,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298689 : Forces 13 101 13 [1,3,0,8,12,6,0,10,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step298690 : Forces 13 101 13 [1,3,0,8,0,6,12,10,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step207067 : Forces 13 101 12 [1,3,0,8,0,6,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step298687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298688⟩, True.intro⟩, step298689⟩, True.intro⟩, step298690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131696 : Forces 13 101 11 [1,3,0,8,0,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step207063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207064⟩, True.intro⟩, step207065⟩, True.intro⟩, step207066⟩, True.intro⟩, True.intro⟩, step207067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207068 : Forces 13 101 12 [1,3,0,8,0,6,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207069 : Forces 13 101 12 [1,3,11,8,0,6,0,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step207070 : Forces 13 101 12 [1,3,0,8,11,6,0,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step207071 : Forces 13 101 12 [1,3,0,8,0,6,11,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step298691 : Forces 13 101 13 [1,3,0,8,0,6,0,11,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step298692 : Forces 13 101 13 [1,3,12,8,0,6,0,11,9,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step298693 : Forces 13 101 13 [1,3,0,8,12,6,0,11,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step374879 : Forces 13 101 14 [1,3,0,8,0,6,12,11,9,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374880 : Forces 13 101 14 [1,3,13,8,0,6,12,11,9,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374881 : Forces 13 101 14 [1,3,0,8,13,6,12,11,9,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step298694 : Forces 13 101 13 [1,3,0,8,0,6,12,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step374879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374880⟩, True.intro⟩, step374881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207072 : Forces 13 101 12 [1,3,0,8,0,6,0,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step298691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298692⟩, True.intro⟩, step298693⟩, True.intro⟩, step298694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131697 : Forces 13 101 11 [1,3,0,8,0,6,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step207068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207069⟩, True.intro⟩, step207070⟩, True.intro⟩, step207071⟩, step207072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72549 : Forces 13 101 10 [1,3,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131693⟩, True.intro⟩, step131694⟩, True.intro⟩, step131695⟩, step131696⟩, True.intro⟩, step131697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131698 : Forces 13 101 11 [1,3,0,8,0,6,0,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131699 : Forces 13 101 11 [1,3,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step131700 : Forces 13 101 11 [1,3,0,8,10,6,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step131701 : Forces 13 101 11 [1,3,0,8,0,6,10,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step207073 : Forces 13 101 12 [1,3,0,8,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207074 : Forces 13 101 12 [1,3,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step298695 : Forces 13 101 13 [1,3,0,8,11,6,0,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step298696 : Forces 13 101 13 [1,3,12,8,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374882 : Forces 13 101 14 [1,3,0,8,11,6,12,10,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374883 : Forces 13 101 14 [1,3,13,8,11,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374884 : Forces 13 101 14 [1,3,0,8,11,6,12,10,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step298697 : Forces 13 101 13 [1,3,0,8,11,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step374882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374885 : Forces 13 101 14 [1,3,0,8,11,6,0,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374886 : Forces 13 101 14 [1,3,13,8,11,6,0,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374887 : Forces 13 101 14 [1,3,0,8,11,6,13,10,12,9,5,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step298698 : Forces 13 101 13 [1,3,0,8,11,6,0,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step374885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207075 : Forces 13 101 12 [1,3,0,8,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step298695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298697⟩, True.intro⟩, step298698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298699 : Forces 13 101 13 [1,3,0,8,0,6,11,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step298700 : Forces 13 101 13 [1,3,12,8,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374888 : Forces 13 101 14 [1,3,0,8,12,6,11,10,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374889 : Forces 13 101 14 [1,3,13,8,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374890 : Forces 13 101 14 [1,3,0,8,12,6,11,10,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step298701 : Forces 13 101 13 [1,3,0,8,12,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step374888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298702 : Forces 13 101 13 [1,3,0,8,0,6,11,10,12,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step207076 : Forces 13 101 12 [1,3,0,8,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step298699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298700⟩, True.intro⟩, step298701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298703 : Forces 13 101 13 [1,3,0,8,0,6,0,10,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step298704 : Forces 13 101 13 [1,3,12,8,0,6,0,10,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298705 : Forces 13 101 13 [1,3,0,8,12,6,0,10,11,9,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step374891 : Forces 13 101 14 [1,3,0,8,0,6,12,10,11,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374892 : Forces 13 101 14 [1,3,13,8,0,6,12,10,11,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374893 : Forces 13 101 14 [1,3,0,8,13,6,12,10,11,9,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step298706 : Forces 13 101 13 [1,3,0,8,0,6,12,10,11,9,5,2] [] Required := by
  refine splitGap ?_ step374891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374892⟩, True.intro⟩, step374893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207077 : Forces 13 101 12 [1,3,0,8,0,6,0,10,11,9,5,2] [] Required := by
  refine splitGap ?_ step298703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298704⟩, True.intro⟩, step298705⟩, True.intro⟩, step298706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131702 : Forces 13 101 11 [1,3,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step207073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207074⟩, True.intro⟩, step207075⟩, True.intro⟩, step207076⟩, True.intro⟩, step207077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207078 : Forces 13 101 12 [1,3,0,8,0,6,0,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207079 : Forces 13 101 12 [1,3,11,8,0,6,0,0,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step207080 : Forces 13 101 12 [1,3,0,8,11,6,0,0,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step298707 : Forces 13 101 13 [1,3,0,8,0,6,11,0,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step298708 : Forces 13 101 13 [1,3,12,8,0,6,11,0,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298709 : Forces 13 101 13 [1,3,0,8,12,6,11,0,10,9,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step374894 : Forces 13 101 14 [1,3,0,8,0,6,11,12,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374895 : Forces 13 101 14 [1,3,13,8,0,6,11,12,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374896 : Forces 13 101 14 [1,3,0,8,13,6,11,12,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step298710 : Forces 13 101 13 [1,3,0,8,0,6,11,12,10,9,5,2] [] Required := by
  refine splitGap ?_ step374894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374895⟩, True.intro⟩, step374896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207081 : Forces 13 101 12 [1,3,0,8,0,6,11,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step298707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298708⟩, True.intro⟩, step298709⟩, True.intro⟩, True.intro⟩, step298710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298711 : Forces 13 101 13 [1,3,0,8,0,6,0,11,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step298712 : Forces 13 101 13 [1,3,12,8,0,6,0,11,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298713 : Forces 13 101 13 [1,3,0,8,12,6,0,11,10,9,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step374897 : Forces 13 101 14 [1,3,0,8,0,6,12,11,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374898 : Forces 13 101 14 [1,3,13,8,0,6,12,11,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374899 : Forces 13 101 14 [1,3,0,8,13,6,12,11,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step298714 : Forces 13 101 13 [1,3,0,8,0,6,12,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step374897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374898⟩, True.intro⟩, step374899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207082 : Forces 13 101 12 [1,3,0,8,0,6,0,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step298711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298712⟩, True.intro⟩, step298713⟩, True.intro⟩, step298714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131703 : Forces 13 101 11 [1,3,0,8,0,6,0,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step207078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207079⟩, True.intro⟩, step207080⟩, True.intro⟩, step207081⟩, step207082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72550 : Forces 13 101 10 [1,3,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step131698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131699⟩, True.intro⟩, step131700⟩, True.intro⟩, step131701⟩, step131702⟩, step131703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33650 : Forces 13 101 9 [1,3,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72545⟩, True.intro⟩, step72546⟩, True.intro⟩, step72547⟩, step72548⟩, step72549⟩, step72550⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
