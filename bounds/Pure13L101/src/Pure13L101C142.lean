import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23999 : Forces 13 101 9 [1,2,0,0,0,6,0,5,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24000 : Forces 13 101 9 [1,2,8,0,0,6,0,5,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step53688 : Forces 13 101 10 [1,2,0,8,0,6,0,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53689 : Forces 13 101 10 [1,2,9,8,0,6,0,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53690 : Forces 13 101 10 [1,2,0,8,9,6,0,5,0,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step104653 : Forces 13 101 11 [1,2,0,8,0,6,9,5,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step104654 : Forces 13 101 11 [1,2,10,8,0,6,9,5,0,0,7,4] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step104655 : Forces 13 101 11 [1,2,0,8,10,6,9,5,0,0,7,4] [] Required := by
  refine priced 16 [(1,p 0x659312816938a4984a4a34618830c2),(1,p 0xca64a5024318818c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step104656 : Forces 13 101 11 [1,2,0,8,0,6,9,5,10,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step257870 : Forces 13 101 13 [1,2,0,8,0,6,9,5,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257871 : Forces 13 101 13 [1,2,12,8,0,6,9,5,0,10,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257872 : Forces 13 101 13 [1,2,0,8,12,6,9,5,0,10,7,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step257873 : Forces 13 101 13 [1,2,0,8,0,6,9,5,12,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170218 : Forces 13 101 12 [1,2,0,8,0,6,9,5,0,10,7,4] [] Required := by
  refine splitGap ?_ step257870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257871⟩, True.intro⟩, step257872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104657 : Forces 13 101 11 [1,2,0,8,0,6,9,5,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step170218
  decide +kernel

theorem step53691 : Forces 13 101 10 [1,2,0,8,0,6,9,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step104653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104654⟩, True.intro⟩, step104655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104656⟩, step104657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104658 : Forces 13 101 11 [1,2,0,8,0,6,0,5,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104659 : Forces 13 101 11 [1,2,10,8,0,6,0,5,9,0,7,4] [] Required := by
  refine priced 10000 [(476,p 0xc98a48c520992731118a40c51862883142),(1429,p 0xc94a49120e61a2948),(476,p 0x39ce)] ?_
  decide +kernel

theorem step104660 : Forces 13 101 11 [1,2,0,8,10,6,0,5,9,0,7,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step104661 : Forces 13 101 11 [1,2,0,8,0,6,10,5,9,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step104662 : Forces 13 101 11 [1,2,0,8,0,6,0,5,9,10,7,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53692 : Forces 13 101 10 [1,2,0,8,0,6,0,5,9,0,7,4] [] Required := by
  refine splitGap ?_ step104658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104659⟩, True.intro⟩, step104660⟩, True.intro⟩, step104661⟩, True.intro⟩, True.intro⟩, step104662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104663 : Forces 13 101 11 [1,2,0,8,0,6,0,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104664 : Forces 13 101 11 [1,2,10,8,0,6,0,5,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step104665 : Forces 13 101 11 [1,2,0,8,10,6,0,5,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step104666 : Forces 13 101 11 [1,2,0,8,0,6,10,5,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step104667 : Forces 13 101 11 [1,2,0,8,0,6,0,5,10,9,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step53693 : Forces 13 101 10 [1,2,0,8,0,6,0,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step104663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104664⟩, True.intro⟩, step104665⟩, True.intro⟩, step104666⟩, True.intro⟩, step104667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24001 : Forces 13 101 9 [1,2,0,8,0,6,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step53688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53689⟩, True.intro⟩, step53690⟩, True.intro⟩, step53691⟩, True.intro⟩, step53692⟩, step53693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53694 : Forces 13 101 10 [1,2,0,0,8,6,0,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step53695 : Forces 13 101 10 [1,2,9,0,8,6,0,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53696 : Forces 13 101 10 [1,2,0,9,8,6,0,5,0,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step53697 : Forces 13 101 10 [1,2,0,0,8,6,9,5,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step53698 : Forces 13 101 10 [1,2,0,0,8,6,0,5,9,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step104668 : Forces 13 101 11 [1,2,0,0,8,6,0,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104669 : Forces 13 101 11 [1,2,10,0,8,6,0,5,0,9,7,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step257874 : Forces 13 101 13 [1,2,0,10,8,6,0,5,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step257875 : Forces 13 101 13 [1,2,12,10,8,6,0,5,0,9,7,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step257876 : Forces 13 101 13 [1,2,0,10,8,6,12,5,0,9,7,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step350799 : Forces 13 101 14 [1,2,0,10,8,6,0,5,12,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step350800 : Forces 13 101 14 [1,2,13,10,8,6,0,5,12,9,7,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step350801 : Forces 13 101 14 [1,2,0,10,8,6,13,5,12,9,7,4] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step257877 : Forces 13 101 13 [1,2,0,10,8,6,0,5,12,9,7,4] [] Required := by
  refine splitGap ?_ step350799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170219 : Forces 13 101 12 [1,2,0,10,8,6,0,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step257874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257876⟩, True.intro⟩, step257877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104670 : Forces 13 101 11 [1,2,0,10,8,6,0,5,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step170219
  decide +kernel

theorem step104671 : Forces 13 101 11 [1,2,0,0,8,6,10,5,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step257878 : Forces 13 101 13 [1,2,0,0,8,6,0,5,10,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step257879 : Forces 13 101 13 [1,2,12,0,8,6,0,5,10,9,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257880 : Forces 13 101 13 [1,2,0,12,8,6,0,5,10,9,7,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step257881 : Forces 13 101 13 [1,2,0,0,8,6,12,5,10,9,7,4] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step170220 : Forces 13 101 12 [1,2,0,0,8,6,0,5,10,9,7,4] [] Required := by
  refine splitGap ?_ step257878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257879⟩, step257880⟩, True.intro⟩, True.intro⟩, step257881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104672 : Forces 13 101 11 [1,2,0,0,8,6,0,5,10,9,7,4] [] Required := by
  refine advance 10 12 ?_ step170220
  decide +kernel

theorem step53699 : Forces 13 101 10 [1,2,0,0,8,6,0,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step104668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104669⟩, step104670⟩, True.intro⟩, True.intro⟩, step104671⟩, True.intro⟩, step104672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24002 : Forces 13 101 9 [1,2,0,0,8,6,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step53694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53695⟩, step53696⟩, True.intro⟩, True.intro⟩, step53697⟩, True.intro⟩, step53698⟩, step53699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53700 : Forces 13 101 10 [1,2,0,0,0,6,8,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step53701 : Forces 13 101 10 [1,2,9,0,0,6,8,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104673 : Forces 13 101 11 [1,2,0,9,0,6,8,5,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step104674 : Forces 13 101 11 [1,2,10,9,0,6,8,5,0,0,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104675 : Forces 13 101 11 [1,2,0,9,10,6,8,5,0,0,7,4] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step104676 : Forces 13 101 11 [1,2,0,9,0,6,8,5,10,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step257882 : Forces 13 101 13 [1,2,0,9,0,6,8,5,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257883 : Forces 13 101 13 [1,2,12,9,0,6,8,5,0,10,7,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step257884 : Forces 13 101 13 [1,2,0,9,12,6,8,5,0,10,7,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step257885 : Forces 13 101 13 [1,2,0,9,0,6,8,5,12,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170221 : Forces 13 101 12 [1,2,0,9,0,6,8,5,0,10,7,4] [] Required := by
  refine splitGap ?_ step257882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257883⟩, True.intro⟩, step257884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104677 : Forces 13 101 11 [1,2,0,9,0,6,8,5,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step170221
  decide +kernel

theorem step53702 : Forces 13 101 10 [1,2,0,9,0,6,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step104673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104674⟩, True.intro⟩, step104675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104676⟩, step104677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53703 : Forces 13 101 10 [1,2,0,0,9,6,8,5,0,0,7,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step53704 : Forces 13 101 10 [1,2,0,0,0,6,8,5,9,0,7,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step104678 : Forces 13 101 11 [1,2,0,0,0,6,8,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step104679 : Forces 13 101 11 [1,2,10,0,0,6,8,5,0,9,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step257886 : Forces 13 101 13 [1,2,0,10,0,6,8,5,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257887 : Forces 13 101 13 [1,2,12,10,0,6,8,5,0,9,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step432587 : Forces 13 101 16 [1,2,0,10,12,6,8,5,0,9,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432588 : Forces 13 101 16 [1,2,15,10,12,6,8,5,0,9,7,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step432589 : Forces 13 101 16 [1,2,0,10,12,6,8,5,15,9,7,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step404767 : Forces 13 101 15 [1,2,0,10,12,6,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step432587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350802 : Forces 13 101 14 [1,2,0,10,12,6,8,5,0,9,7,4] [] Required := by
  refine advance 5 7 ?_ step404767
  decide +kernel

theorem step257888 : Forces 13 101 13 [1,2,0,10,12,6,8,5,0,9,7,4] [] Required := by
  refine advance 6 8 ?_ step350802
  decide +kernel

theorem step257889 : Forces 13 101 13 [1,2,0,10,0,6,8,5,12,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step170222 : Forces 13 101 12 [1,2,0,10,0,6,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step257886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257887⟩, True.intro⟩, step257888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104680 : Forces 13 101 11 [1,2,0,10,0,6,8,5,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step170222
  decide +kernel

theorem step104681 : Forces 13 101 11 [1,2,0,0,10,6,8,5,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step104682 : Forces 13 101 11 [1,2,0,0,0,6,8,5,10,9,7,4] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step53705 : Forces 13 101 10 [1,2,0,0,0,6,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step104678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104679⟩, step104680⟩, step104681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24003 : Forces 13 101 9 [1,2,0,0,0,6,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step53700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53701⟩, step53702⟩, step53703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53704⟩, step53705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53706 : Forces 13 101 10 [1,2,0,0,0,6,0,5,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step53707 : Forces 13 101 10 [1,2,9,0,0,6,0,5,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104683 : Forces 13 101 11 [1,2,0,9,0,6,0,5,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104684 : Forces 13 101 11 [1,2,10,9,0,6,0,5,8,0,7,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step104685 : Forces 13 101 11 [1,2,0,9,10,6,0,5,8,0,7,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step104686 : Forces 13 101 11 [1,2,0,9,0,6,10,5,8,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step104687 : Forces 13 101 11 [1,2,0,9,0,6,0,5,8,10,7,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53708 : Forces 13 101 10 [1,2,0,9,0,6,0,5,8,0,7,4] [] Required := by
  refine splitGap ?_ step104683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104684⟩, True.intro⟩, step104685⟩, True.intro⟩, step104686⟩, True.intro⟩, True.intro⟩, step104687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104688 : Forces 13 101 11 [1,2,0,0,9,6,0,5,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step104689 : Forces 13 101 11 [1,2,10,0,9,6,0,5,8,0,7,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step104690 : Forces 13 101 11 [1,2,0,10,9,6,0,5,8,0,7,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step104691 : Forces 13 101 11 [1,2,0,0,9,6,10,5,8,0,7,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step104692 : Forces 13 101 11 [1,2,0,0,9,6,0,5,8,10,7,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step53709 : Forces 13 101 10 [1,2,0,0,9,6,0,5,8,0,7,4] [] Required := by
  refine splitGap ?_ step104688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104689⟩, step104690⟩, True.intro⟩, True.intro⟩, step104691⟩, True.intro⟩, True.intro⟩, step104692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53710 : Forces 13 101 10 [1,2,0,0,0,6,9,5,8,0,7,4] [] Required := by
  refine priced 9998 [(80,p 0x19314918a40b51c528c4d33c718838c2),(1205,p 0x64c524529044d24418820c2),(201,p 0x2e52923cd24418820c2),(120,p 0x3491c318818c2)] ?_
  decide +kernel

theorem step53711 : Forces 13 101 10 [1,2,0,0,0,6,0,5,8,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24004 : Forces 13 101 9 [1,2,0,0,0,6,0,5,8,0,7,4] [] Required := by
  refine splitGap ?_ step53706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53707⟩, step53708⟩, step53709⟩, True.intro⟩, step53710⟩, True.intro⟩, True.intro⟩, step53711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53712 : Forces 13 101 10 [1,2,0,0,0,6,0,5,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step53713 : Forces 13 101 10 [1,2,9,0,0,6,0,5,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104693 : Forces 13 101 11 [1,2,0,9,0,6,0,5,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104694 : Forces 13 101 11 [1,2,10,9,0,6,0,5,0,8,7,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step104695 : Forces 13 101 11 [1,2,0,9,10,6,0,5,0,8,7,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step104696 : Forces 13 101 11 [1,2,0,9,0,6,10,5,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step104697 : Forces 13 101 11 [1,2,0,9,0,6,0,5,10,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53714 : Forces 13 101 10 [1,2,0,9,0,6,0,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step104693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104694⟩, True.intro⟩, step104695⟩, True.intro⟩, step104696⟩, True.intro⟩, step104697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53715 : Forces 13 101 10 [1,2,0,0,9,6,0,5,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step53716 : Forces 13 101 10 [1,2,0,0,0,6,9,5,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step53717 : Forces 13 101 10 [1,2,0,0,0,6,0,5,9,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24005 : Forces 13 101 9 [1,2,0,0,0,6,0,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step53712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53713⟩, step53714⟩, step53715⟩, True.intro⟩, step53716⟩, True.intro⟩, step53717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10908 : Forces 13 101 8 [1,2,0,0,0,6,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step23999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24000⟩, step24001⟩, step24002⟩, True.intro⟩, step24003⟩, True.intro⟩, step24004⟩, step24005⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
