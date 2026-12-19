import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24706 : Forces 13 101 9 [1,2,0,7,0,0,0,0,0,6,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step24707 : Forces 13 101 9 [1,2,8,7,0,0,0,0,0,6,5,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step24708 : Forces 13 101 9 [1,2,0,7,8,0,0,0,0,6,5,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step106989 : Forces 13 101 11 [1,2,0,7,0,8,0,0,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106990 : Forces 13 101 11 [1,2,10,7,0,8,0,0,0,6,5,4] [] Required := by
  refine priced 5 [(1,p 0x5a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step261746 : Forces 13 101 13 [1,2,0,7,10,8,0,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step261747 : Forces 13 101 13 [1,2,12,7,10,8,0,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step261748 : Forces 13 101 13 [1,2,0,7,10,8,12,0,0,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0xca6420e24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step352629 : Forces 13 101 14 [1,2,0,7,10,8,0,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352630 : Forces 13 101 14 [1,2,13,7,10,8,0,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352631 : Forces 13 101 14 [1,2,0,7,10,8,13,12,0,6,5,4] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step352632 : Forces 13 101 14 [1,2,0,7,10,8,0,12,13,6,5,4] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step261749 : Forces 13 101 13 [1,2,0,7,10,8,0,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step352629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352631⟩, True.intro⟩, step352632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261750 : Forces 13 101 13 [1,2,0,7,10,8,0,0,12,6,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step173614 : Forces 13 101 12 [1,2,0,7,10,8,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step261746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261748⟩, step261749⟩, step261750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106991 : Forces 13 101 11 [1,2,0,7,10,8,0,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173614
  decide +kernel

theorem step261751 : Forces 13 101 13 [1,2,0,7,0,8,10,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step261752 : Forces 13 101 13 [1,2,12,7,0,8,10,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352633 : Forces 13 101 14 [1,2,0,7,12,8,10,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352634 : Forces 13 101 14 [1,2,13,7,12,8,10,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405616 : Forces 13 101 15 [1,2,0,7,12,8,10,13,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405617 : Forces 13 101 15 [1,2,14,7,12,8,10,13,0,6,5,4] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step405618 : Forces 13 101 15 [1,2,0,7,12,8,10,13,14,6,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step352635 : Forces 13 101 14 [1,2,0,7,12,8,10,13,0,6,5,4] [] Required := by
  refine splitGap ?_ step405616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352636 : Forces 13 101 14 [1,2,0,7,12,8,10,0,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step261753 : Forces 13 101 13 [1,2,0,7,12,8,10,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step352633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352635⟩, step352636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352637 : Forces 13 101 14 [1,2,0,7,0,8,10,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352638 : Forces 13 101 14 [1,2,13,7,0,8,10,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405619 : Forces 13 101 15 [1,2,0,7,13,8,10,12,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405620 : Forces 13 101 15 [1,2,14,7,13,8,10,12,0,6,5,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step405621 : Forces 13 101 15 [1,2,0,7,13,8,10,12,14,6,5,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step352639 : Forces 13 101 14 [1,2,0,7,13,8,10,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step405619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352640 : Forces 13 101 14 [1,2,0,7,0,8,10,12,13,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step261754 : Forces 13 101 13 [1,2,0,7,0,8,10,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step352637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352638⟩, True.intro⟩, step352639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261755 : Forces 13 101 13 [1,2,0,7,0,8,10,0,12,6,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step173615 : Forces 13 101 12 [1,2,0,7,0,8,10,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step261751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261752⟩, True.intro⟩, step261753⟩, True.intro⟩, True.intro⟩, step261754⟩, step261755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106992 : Forces 13 101 11 [1,2,0,7,0,8,10,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173615
  decide +kernel

theorem step261756 : Forces 13 101 13 [1,2,0,7,0,8,0,10,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step261757 : Forces 13 101 13 [1,2,12,7,0,8,0,10,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352641 : Forces 13 101 14 [1,2,0,7,12,8,0,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352642 : Forces 13 101 14 [1,2,13,7,12,8,0,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405622 : Forces 13 101 15 [1,2,0,7,12,8,13,10,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405623 : Forces 13 101 15 [1,2,14,7,12,8,13,10,0,6,5,4] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step405624 : Forces 13 101 15 [1,2,0,7,12,8,13,10,14,6,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step352643 : Forces 13 101 14 [1,2,0,7,12,8,13,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step405622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352644 : Forces 13 101 14 [1,2,0,7,12,8,0,10,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step261758 : Forces 13 101 13 [1,2,0,7,12,8,0,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352643⟩, True.intro⟩, step352644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352645 : Forces 13 101 14 [1,2,0,7,0,8,12,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352646 : Forces 13 101 14 [1,2,13,7,0,8,12,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352647 : Forces 13 101 14 [1,2,0,7,13,8,12,10,0,6,5,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step352648 : Forces 13 101 14 [1,2,0,7,0,8,12,10,13,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step261759 : Forces 13 101 13 [1,2,0,7,0,8,12,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352646⟩, True.intro⟩, step352647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261760 : Forces 13 101 13 [1,2,0,7,0,8,0,10,12,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step173616 : Forces 13 101 12 [1,2,0,7,0,8,0,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step261756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261757⟩, True.intro⟩, step261758⟩, True.intro⟩, step261759⟩, True.intro⟩, step261760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106993 : Forces 13 101 11 [1,2,0,7,0,8,0,10,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173616
  decide +kernel

theorem step106994 : Forces 13 101 11 [1,2,0,7,0,8,0,0,10,6,5,4] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e314824418820c2),(417,p 0x4d11ce61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step55082 : Forces 13 101 10 [1,2,0,7,0,8,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step106989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106990⟩, True.intro⟩, step106991⟩, True.intro⟩, step106992⟩, step106993⟩, step106994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24709 : Forces 13 101 9 [1,2,0,7,0,8,0,0,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55082
  decide +kernel

theorem step106995 : Forces 13 101 11 [1,2,0,7,0,0,8,0,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step106996 : Forces 13 101 11 [1,2,10,7,0,0,8,0,0,6,5,4] [] Required := by
  refine priced 5 [(1,p 0x5a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step261761 : Forces 13 101 13 [1,2,0,7,10,0,8,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step261762 : Forces 13 101 13 [1,2,12,7,10,0,8,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352649 : Forces 13 101 14 [1,2,0,7,10,12,8,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352650 : Forces 13 101 14 [1,2,13,7,10,12,8,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405625 : Forces 13 101 15 [1,2,0,7,10,12,8,13,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405626 : Forces 13 101 15 [1,2,14,7,10,12,8,13,0,6,5,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step405627 : Forces 13 101 15 [1,2,0,7,10,12,8,13,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step352651 : Forces 13 101 14 [1,2,0,7,10,12,8,13,0,6,5,4] [] Required := by
  refine splitGap ?_ step405625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405628 : Forces 13 101 15 [1,2,0,7,10,12,8,0,13,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405629 : Forces 13 101 15 [1,2,14,7,10,12,8,0,13,6,5,4] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step405630 : Forces 13 101 15 [1,2,0,7,10,12,8,14,13,6,5,4] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step352652 : Forces 13 101 14 [1,2,0,7,10,12,8,0,13,6,5,4] [] Required := by
  refine splitGap ?_ step405628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261763 : Forces 13 101 13 [1,2,0,7,10,12,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step352649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352651⟩, step352652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352653 : Forces 13 101 14 [1,2,0,7,10,0,8,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352654 : Forces 13 101 14 [1,2,13,7,10,0,8,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405631 : Forces 13 101 15 [1,2,0,7,10,13,8,12,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405632 : Forces 13 101 15 [1,2,14,7,10,13,8,12,0,6,5,4] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step405633 : Forces 13 101 15 [1,2,0,7,10,13,8,12,14,6,5,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step352655 : Forces 13 101 14 [1,2,0,7,10,13,8,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step405631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405634 : Forces 13 101 15 [1,2,0,7,10,0,8,12,13,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405635 : Forces 13 101 15 [1,2,14,7,10,0,8,12,13,6,5,4] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step405636 : Forces 13 101 15 [1,2,0,7,10,14,8,12,13,6,5,4] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step352656 : Forces 13 101 14 [1,2,0,7,10,0,8,12,13,6,5,4] [] Required := by
  refine splitGap ?_ step405634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405635⟩, True.intro⟩, True.intro⟩, step405636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261764 : Forces 13 101 13 [1,2,0,7,10,0,8,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step352653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352654⟩, True.intro⟩, True.intro⟩, step352655⟩, True.intro⟩, True.intro⟩, step352656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352657 : Forces 13 101 14 [1,2,0,7,10,0,8,0,12,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step352658 : Forces 13 101 14 [1,2,13,7,10,0,8,0,12,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352659 : Forces 13 101 14 [1,2,0,7,10,13,8,0,12,6,5,4] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step405637 : Forces 13 101 15 [1,2,0,7,10,0,8,13,12,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405638 : Forces 13 101 15 [1,2,14,7,10,0,8,13,12,6,5,4] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step405639 : Forces 13 101 15 [1,2,0,7,10,14,8,13,12,6,5,4] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step352660 : Forces 13 101 14 [1,2,0,7,10,0,8,13,12,6,5,4] [] Required := by
  refine splitGap ?_ step405637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405638⟩, True.intro⟩, True.intro⟩, step405639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261765 : Forces 13 101 13 [1,2,0,7,10,0,8,0,12,6,5,4] [] Required := by
  refine splitGap ?_ step352657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352658⟩, True.intro⟩, True.intro⟩, step352659⟩, True.intro⟩, step352660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173617 : Forces 13 101 12 [1,2,0,7,10,0,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step261761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261762⟩, True.intro⟩, True.intro⟩, step261763⟩, True.intro⟩, step261764⟩, step261765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106997 : Forces 13 101 11 [1,2,0,7,10,0,8,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173617
  decide +kernel

theorem step261766 : Forces 13 101 13 [1,2,0,7,0,10,8,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step261767 : Forces 13 101 13 [1,2,12,7,0,10,8,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352661 : Forces 13 101 14 [1,2,0,7,12,10,8,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352662 : Forces 13 101 14 [1,2,13,7,12,10,8,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405640 : Forces 13 101 15 [1,2,0,7,12,10,8,13,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405641 : Forces 13 101 15 [1,2,14,7,12,10,8,13,0,6,5,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step405642 : Forces 13 101 15 [1,2,0,7,12,10,8,13,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step352663 : Forces 13 101 14 [1,2,0,7,12,10,8,13,0,6,5,4] [] Required := by
  refine splitGap ?_ step405640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352664 : Forces 13 101 14 [1,2,0,7,12,10,8,0,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step261768 : Forces 13 101 13 [1,2,0,7,12,10,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step352661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352663⟩, step352664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352665 : Forces 13 101 14 [1,2,0,7,0,10,8,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352666 : Forces 13 101 14 [1,2,13,7,0,10,8,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352667 : Forces 13 101 14 [1,2,0,7,13,10,8,12,0,6,5,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step405643 : Forces 13 101 15 [1,2,0,7,0,10,8,12,13,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405644 : Forces 13 101 15 [1,2,14,7,0,10,8,12,13,6,5,4] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step405645 : Forces 13 101 15 [1,2,0,7,14,10,8,12,13,6,5,4] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step352668 : Forces 13 101 14 [1,2,0,7,0,10,8,12,13,6,5,4] [] Required := by
  refine splitGap ?_ step405643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405644⟩, True.intro⟩, step405645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261769 : Forces 13 101 13 [1,2,0,7,0,10,8,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step352665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352666⟩, True.intro⟩, step352667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261770 : Forces 13 101 13 [1,2,0,7,0,10,8,0,12,6,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step173618 : Forces 13 101 12 [1,2,0,7,0,10,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step261766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261767⟩, True.intro⟩, step261768⟩, True.intro⟩, True.intro⟩, step261769⟩, step261770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106998 : Forces 13 101 11 [1,2,0,7,0,10,8,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173618
  decide +kernel

theorem step261771 : Forces 13 101 13 [1,2,0,7,0,0,8,10,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step261772 : Forces 13 101 13 [1,2,12,7,0,0,8,10,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352669 : Forces 13 101 14 [1,2,0,7,12,0,8,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352670 : Forces 13 101 14 [1,2,13,7,12,0,8,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405646 : Forces 13 101 15 [1,2,0,7,12,13,8,10,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405647 : Forces 13 101 15 [1,2,14,7,12,13,8,10,0,6,5,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step405648 : Forces 13 101 15 [1,2,0,7,12,13,8,10,14,6,5,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step352671 : Forces 13 101 14 [1,2,0,7,12,13,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step405646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352672 : Forces 13 101 14 [1,2,0,7,12,0,8,10,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step261773 : Forces 13 101 13 [1,2,0,7,12,0,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352670⟩, True.intro⟩, True.intro⟩, step352671⟩, True.intro⟩, True.intro⟩, step352672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352673 : Forces 13 101 14 [1,2,0,7,0,12,8,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352674 : Forces 13 101 14 [1,2,13,7,0,12,8,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352675 : Forces 13 101 14 [1,2,0,7,13,12,8,10,0,6,5,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step352676 : Forces 13 101 14 [1,2,0,7,0,12,8,10,13,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step261774 : Forces 13 101 13 [1,2,0,7,0,12,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352674⟩, True.intro⟩, step352675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261775 : Forces 13 101 13 [1,2,0,7,0,0,8,10,12,6,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step173619 : Forces 13 101 12 [1,2,0,7,0,0,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step261771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261772⟩, True.intro⟩, step261773⟩, step261774⟩, True.intro⟩, True.intro⟩, step261775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106999 : Forces 13 101 11 [1,2,0,7,0,0,8,10,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173619
  decide +kernel

theorem step107000 : Forces 13 101 11 [1,2,0,7,0,0,8,0,10,6,5,4] [] Required := by
  refine priced 10002 [(833,p 0x5c941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step55083 : Forces 13 101 10 [1,2,0,7,0,0,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step106995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106996⟩, True.intro⟩, step106997⟩, step106998⟩, True.intro⟩, step106999⟩, step107000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24710 : Forces 13 101 9 [1,2,0,7,0,0,8,0,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55083
  decide +kernel

theorem step107001 : Forces 13 101 11 [1,2,0,7,0,0,0,8,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step107002 : Forces 13 101 11 [1,2,10,7,0,0,0,8,0,6,5,4] [] Required := by
  refine priced 9999 [(251,p 0xc9894154d118a40c51862882942),(171,p 0xc9894134d118a40c51862882942),(251,p 0xc94941344f14a40a51852882942),(164,p 0x6494a09a278a520528c2944),(178,p 0x1525282689e2948),(105,p 0x1525282289a2948),(171,p 0x5494a08a2314a),(181,p 0x5494a089e314a),(101,p 0x4c94a089e314a),(181,p 0x94a489e314a),(321,p 0x94a479a294a)] ?_
  decide +kernel

theorem step261776 : Forces 13 101 13 [1,2,0,7,10,0,0,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step261777 : Forces 13 101 13 [1,2,12,7,10,0,0,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352677 : Forces 13 101 14 [1,2,0,7,10,12,0,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352678 : Forces 13 101 14 [1,2,13,7,10,12,0,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405649 : Forces 13 101 15 [1,2,0,7,10,12,13,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405650 : Forces 13 101 15 [1,2,14,7,10,12,13,8,0,6,5,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step405651 : Forces 13 101 15 [1,2,0,7,10,12,13,8,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step352679 : Forces 13 101 14 [1,2,0,7,10,12,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352680 : Forces 13 101 14 [1,2,0,7,10,12,0,8,13,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x2239cc24418820c2)] ?_
  decide +kernel

theorem step261778 : Forces 13 101 13 [1,2,0,7,10,12,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352679⟩, True.intro⟩, step352680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352681 : Forces 13 101 14 [1,2,0,7,10,0,12,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352682 : Forces 13 101 14 [1,2,13,7,10,0,12,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405652 : Forces 13 101 15 [1,2,0,7,10,13,12,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405653 : Forces 13 101 15 [1,2,14,7,10,13,12,8,0,6,5,4] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step405654 : Forces 13 101 15 [1,2,0,7,10,13,12,8,14,6,5,4] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step352683 : Forces 13 101 14 [1,2,0,7,10,13,12,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352684 : Forces 13 101 14 [1,2,0,7,10,0,12,8,13,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step261779 : Forces 13 101 13 [1,2,0,7,10,0,12,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352682⟩, True.intro⟩, True.intro⟩, step352683⟩, True.intro⟩, True.intro⟩, step352684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261780 : Forces 13 101 13 [1,2,0,7,10,0,0,8,12,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step173620 : Forces 13 101 12 [1,2,0,7,10,0,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step261776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261777⟩, True.intro⟩, True.intro⟩, step261778⟩, step261779⟩, True.intro⟩, step261780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107003 : Forces 13 101 11 [1,2,0,7,10,0,0,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173620
  decide +kernel

theorem step261781 : Forces 13 101 13 [1,2,0,7,0,10,0,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step261782 : Forces 13 101 13 [1,2,12,7,0,10,0,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352685 : Forces 13 101 14 [1,2,0,7,12,10,0,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352686 : Forces 13 101 14 [1,2,13,7,12,10,0,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405655 : Forces 13 101 15 [1,2,0,7,12,10,13,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405656 : Forces 13 101 15 [1,2,14,7,12,10,13,8,0,6,5,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step405657 : Forces 13 101 15 [1,2,0,7,12,10,13,8,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step352687 : Forces 13 101 14 [1,2,0,7,12,10,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352688 : Forces 13 101 14 [1,2,0,7,12,10,0,8,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step261783 : Forces 13 101 13 [1,2,0,7,12,10,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352687⟩, True.intro⟩, step352688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352689 : Forces 13 101 14 [1,2,0,7,0,10,12,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352690 : Forces 13 101 14 [1,2,13,7,0,10,12,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352691 : Forces 13 101 14 [1,2,0,7,13,10,12,8,0,6,5,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step352692 : Forces 13 101 14 [1,2,0,7,0,10,12,8,13,6,5,4] [] Required := by
  refine priced 9999 [(1304,p 0x1e314824418820c2),(435,p 0x16294824418818c2),(2609,p 0x294a)] ?_
  decide +kernel

theorem step261784 : Forces 13 101 13 [1,2,0,7,0,10,12,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352690⟩, True.intro⟩, step352691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261785 : Forces 13 101 13 [1,2,0,7,0,10,0,8,12,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step173621 : Forces 13 101 12 [1,2,0,7,0,10,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step261781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261782⟩, True.intro⟩, step261783⟩, True.intro⟩, step261784⟩, True.intro⟩, step261785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107004 : Forces 13 101 11 [1,2,0,7,0,10,0,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173621
  decide +kernel

theorem step261786 : Forces 13 101 13 [1,2,0,7,0,0,10,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step261787 : Forces 13 101 13 [1,2,12,7,0,0,10,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352693 : Forces 13 101 14 [1,2,0,7,12,0,10,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352694 : Forces 13 101 14 [1,2,13,7,12,0,10,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405658 : Forces 13 101 15 [1,2,0,7,12,13,10,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405659 : Forces 13 101 15 [1,2,14,7,12,13,10,8,0,6,5,4] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step405660 : Forces 13 101 15 [1,2,0,7,12,13,10,8,14,6,5,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step352695 : Forces 13 101 14 [1,2,0,7,12,13,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352696 : Forces 13 101 14 [1,2,0,7,12,0,10,8,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step261788 : Forces 13 101 13 [1,2,0,7,12,0,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352694⟩, True.intro⟩, True.intro⟩, step352695⟩, True.intro⟩, True.intro⟩, step352696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352697 : Forces 13 101 14 [1,2,0,7,0,12,10,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352698 : Forces 13 101 14 [1,2,13,7,0,12,10,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405661 : Forces 13 101 15 [1,2,0,7,13,12,10,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405662 : Forces 13 101 15 [1,2,14,7,13,12,10,8,0,6,5,4] [] Required := by
  refine priced 4 [(1,p 0x2a4a50),(1,p 0x4a52)] ?_
  decide +kernel

theorem step405663 : Forces 13 101 15 [1,2,0,7,13,12,10,8,14,6,5,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step352699 : Forces 13 101 14 [1,2,0,7,13,12,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352700 : Forces 13 101 14 [1,2,0,7,0,12,10,8,13,6,5,4] [] Required := by
  refine priced 9999 [(1304,p 0x1e314824418820c2),(435,p 0x16294824418818c2),(2609,p 0x294a)] ?_
  decide +kernel

theorem step261789 : Forces 13 101 13 [1,2,0,7,0,12,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352698⟩, True.intro⟩, step352699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261790 : Forces 13 101 13 [1,2,0,7,0,0,10,8,12,6,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step173622 : Forces 13 101 12 [1,2,0,7,0,0,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step261786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261787⟩, True.intro⟩, step261788⟩, step261789⟩, True.intro⟩, True.intro⟩, step261790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107005 : Forces 13 101 11 [1,2,0,7,0,0,10,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173622
  decide +kernel

theorem step107006 : Forces 13 101 11 [1,2,0,7,0,0,0,8,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step55084 : Forces 13 101 10 [1,2,0,7,0,0,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step107001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107002⟩, True.intro⟩, step107003⟩, step107004⟩, step107005⟩, True.intro⟩, step107006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24711 : Forces 13 101 9 [1,2,0,7,0,0,0,8,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55084
  decide +kernel

theorem step24712 : Forces 13 101 9 [1,2,0,7,0,0,0,0,8,6,5,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step11087 : Forces 13 101 8 [1,2,0,7,0,0,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step24706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24707⟩, True.intro⟩, step24708⟩, step24709⟩, step24710⟩, step24711⟩, step24712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
