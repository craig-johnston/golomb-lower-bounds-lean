import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72495 : Forces 13 101 10 [1,3,0,6,0,0,0,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step72496 : Forces 13 101 10 [1,3,9,6,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step72497 : Forces 13 101 10 [1,3,0,6,9,0,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step131476 : Forces 13 101 11 [1,3,0,6,0,9,0,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131477 : Forces 13 101 11 [1,3,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step206433 : Forces 13 101 12 [1,3,0,6,10,9,0,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step206434 : Forces 13 101 12 [1,3,11,6,10,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297683 : Forces 13 101 13 [1,3,0,6,10,9,11,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step297684 : Forces 13 101 13 [1,3,12,6,10,9,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416726 : Forces 13 101 15 [1,3,0,6,10,9,11,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416727 : Forces 13 101 15 [1,3,14,6,10,9,11,12,0,8,5,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step449743 : Forces 13 101 18 [1,3,0,6,10,9,11,12,14,8,5,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449744 : Forces 13 101 18 [1,3,17,6,10,9,11,12,14,8,5,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step446208 : Forces 13 101 17 [1,3,0,6,10,9,11,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step449743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437602 : Forces 13 101 16 [1,3,0,6,10,9,11,12,14,8,5,2] [] Required := by
  refine advance 3 5 ?_ step446208
  decide +kernel

theorem step416728 : Forces 13 101 15 [1,3,0,6,10,9,11,12,14,8,5,2] [] Required := by
  refine advance 9 12 ?_ step437602
  decide +kernel

theorem step374428 : Forces 13 101 14 [1,3,0,6,10,9,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step416726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297685 : Forces 13 101 13 [1,3,0,6,10,9,11,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374428
  decide +kernel

theorem step297686 : Forces 13 101 13 [1,3,0,6,10,9,11,0,12,8,5,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step206435 : Forces 13 101 12 [1,3,0,6,10,9,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step297683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297685⟩, step297686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297687 : Forces 13 101 13 [1,3,0,6,10,9,0,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297688 : Forces 13 101 13 [1,3,12,6,10,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416729 : Forces 13 101 15 [1,3,0,6,10,9,12,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416730 : Forces 13 101 15 [1,3,14,6,10,9,12,11,0,8,5,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step416731 : Forces 13 101 15 [1,3,0,6,10,9,12,11,14,8,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step374429 : Forces 13 101 14 [1,3,0,6,10,9,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step416729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297689 : Forces 13 101 13 [1,3,0,6,10,9,12,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374429
  decide +kernel

theorem step297690 : Forces 13 101 13 [1,3,0,6,10,9,0,11,12,8,5,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step206436 : Forces 13 101 12 [1,3,0,6,10,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step297687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297689⟩, True.intro⟩, step297690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206437 : Forces 13 101 12 [1,3,0,6,10,9,0,0,11,8,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step131478 : Forces 13 101 11 [1,3,0,6,10,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step206433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206435⟩, step206436⟩, step206437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206438 : Forces 13 101 12 [1,3,0,6,0,9,10,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step206439 : Forces 13 101 12 [1,3,11,6,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297691 : Forces 13 101 13 [1,3,0,6,11,9,10,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step297692 : Forces 13 101 13 [1,3,12,6,11,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416732 : Forces 13 101 15 [1,3,0,6,11,9,10,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416733 : Forces 13 101 15 [1,3,14,6,11,9,10,12,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step416734 : Forces 13 101 15 [1,3,0,6,11,9,10,12,14,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step374430 : Forces 13 101 14 [1,3,0,6,11,9,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step416732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297693 : Forces 13 101 13 [1,3,0,6,11,9,10,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374430
  decide +kernel

theorem step297694 : Forces 13 101 13 [1,3,0,6,11,9,10,0,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step206440 : Forces 13 101 12 [1,3,0,6,11,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step297691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297693⟩, step297694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297695 : Forces 13 101 13 [1,3,0,6,0,9,10,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297696 : Forces 13 101 13 [1,3,12,6,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297697 : Forces 13 101 13 [1,3,0,6,12,9,10,11,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step416735 : Forces 13 101 15 [1,3,0,6,0,9,10,11,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step416736 : Forces 13 101 15 [1,3,14,6,0,9,10,11,12,8,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step416737 : Forces 13 101 15 [1,3,0,6,14,9,10,11,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step374431 : Forces 13 101 14 [1,3,0,6,0,9,10,11,12,8,5,2] [] Required := by
  refine splitGap ?_ step416735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416736⟩, True.intro⟩, step416737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297698 : Forces 13 101 13 [1,3,0,6,0,9,10,11,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374431
  decide +kernel

theorem step206441 : Forces 13 101 12 [1,3,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step297695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297696⟩, True.intro⟩, step297697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206442 : Forces 13 101 12 [1,3,0,6,0,9,10,0,11,8,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step131479 : Forces 13 101 11 [1,3,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step206438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206439⟩, True.intro⟩, step206440⟩, True.intro⟩, True.intro⟩, step206441⟩, step206442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206443 : Forces 13 101 12 [1,3,0,6,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206444 : Forces 13 101 12 [1,3,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297699 : Forces 13 101 13 [1,3,0,6,11,9,0,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297700 : Forces 13 101 13 [1,3,12,6,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416738 : Forces 13 101 15 [1,3,0,6,11,9,12,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416739 : Forces 13 101 15 [1,3,14,6,11,9,12,10,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step416740 : Forces 13 101 15 [1,3,0,6,11,9,12,10,14,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step374432 : Forces 13 101 14 [1,3,0,6,11,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step416738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297701 : Forces 13 101 13 [1,3,0,6,11,9,12,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374432
  decide +kernel

theorem step297702 : Forces 13 101 13 [1,3,0,6,11,9,0,10,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step206445 : Forces 13 101 12 [1,3,0,6,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step297699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297701⟩, True.intro⟩, step297702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297703 : Forces 13 101 13 [1,3,0,6,0,9,11,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297704 : Forces 13 101 13 [1,3,12,6,0,9,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297705 : Forces 13 101 13 [1,3,0,6,12,9,11,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step297706 : Forces 13 101 13 [1,3,0,6,0,9,11,10,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step206446 : Forces 13 101 12 [1,3,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step297703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297704⟩, True.intro⟩, step297705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297707 : Forces 13 101 13 [1,3,0,6,0,9,0,10,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297708 : Forces 13 101 13 [1,3,12,6,0,9,0,10,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297709 : Forces 13 101 13 [1,3,0,6,12,9,0,10,11,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step297710 : Forces 13 101 13 [1,3,0,6,0,9,12,10,11,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step206447 : Forces 13 101 12 [1,3,0,6,0,9,0,10,11,8,5,2] [] Required := by
  refine splitGap ?_ step297707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297708⟩, True.intro⟩, step297709⟩, True.intro⟩, step297710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131480 : Forces 13 101 11 [1,3,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step206443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206444⟩, True.intro⟩, step206445⟩, True.intro⟩, step206446⟩, True.intro⟩, step206447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206448 : Forces 13 101 12 [1,3,0,6,0,9,0,0,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206449 : Forces 13 101 12 [1,3,11,6,0,9,0,0,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297711 : Forces 13 101 13 [1,3,0,6,11,9,0,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step297712 : Forces 13 101 13 [1,3,12,6,11,9,0,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416741 : Forces 13 101 15 [1,3,0,6,11,9,12,0,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step416742 : Forces 13 101 15 [1,3,14,6,11,9,12,0,10,8,5,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step416743 : Forces 13 101 15 [1,3,0,6,11,9,12,14,10,8,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step374433 : Forces 13 101 14 [1,3,0,6,11,9,12,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step416741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297713 : Forces 13 101 13 [1,3,0,6,11,9,12,0,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374433
  decide +kernel

theorem step416744 : Forces 13 101 15 [1,3,0,6,11,9,0,12,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step416745 : Forces 13 101 15 [1,3,14,6,11,9,0,12,10,8,5,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step416746 : Forces 13 101 15 [1,3,0,6,11,9,14,12,10,8,5,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step374434 : Forces 13 101 14 [1,3,0,6,11,9,0,12,10,8,5,2] [] Required := by
  refine splitGap ?_ step416744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297714 : Forces 13 101 13 [1,3,0,6,11,9,0,12,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374434
  decide +kernel

theorem step206450 : Forces 13 101 12 [1,3,0,6,11,9,0,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step297711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297713⟩, step297714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297715 : Forces 13 101 13 [1,3,0,6,0,9,11,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297716 : Forces 13 101 13 [1,3,12,6,0,9,11,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297717 : Forces 13 101 13 [1,3,0,6,12,9,11,0,10,8,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step297718 : Forces 13 101 13 [1,3,0,6,0,9,11,12,10,8,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step206451 : Forces 13 101 12 [1,3,0,6,0,9,11,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step297715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297716⟩, True.intro⟩, step297717⟩, True.intro⟩, True.intro⟩, step297718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297719 : Forces 13 101 13 [1,3,0,6,0,9,0,11,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297720 : Forces 13 101 13 [1,3,12,6,0,9,0,11,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297721 : Forces 13 101 13 [1,3,0,6,12,9,0,11,10,8,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step297722 : Forces 13 101 13 [1,3,0,6,0,9,12,11,10,8,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step206452 : Forces 13 101 12 [1,3,0,6,0,9,0,11,10,8,5,2] [] Required := by
  refine splitGap ?_ step297719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297720⟩, True.intro⟩, step297721⟩, True.intro⟩, step297722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131481 : Forces 13 101 11 [1,3,0,6,0,9,0,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step206448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206449⟩, True.intro⟩, step206450⟩, True.intro⟩, step206451⟩, step206452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72498 : Forces 13 101 10 [1,3,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step131476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131477⟩, True.intro⟩, step131478⟩, True.intro⟩, step131479⟩, step131480⟩, step131481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131482 : Forces 13 101 11 [1,3,0,6,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step131483 : Forces 13 101 11 [1,3,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step206453 : Forces 13 101 12 [1,3,0,6,10,0,9,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206454 : Forces 13 101 12 [1,3,11,6,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297723 : Forces 13 101 13 [1,3,0,6,10,11,9,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step297724 : Forces 13 101 13 [1,3,12,6,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297725 : Forces 13 101 13 [1,3,0,6,10,11,9,12,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step297726 : Forces 13 101 13 [1,3,0,6,10,11,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step206455 : Forces 13 101 12 [1,3,0,6,10,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step297723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297725⟩, step297726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297727 : Forces 13 101 13 [1,3,0,6,10,0,9,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297728 : Forces 13 101 13 [1,3,12,6,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416747 : Forces 13 101 15 [1,3,0,6,10,12,9,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416748 : Forces 13 101 15 [1,3,14,6,10,12,9,11,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step416749 : Forces 13 101 15 [1,3,0,6,10,12,9,11,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step374435 : Forces 13 101 14 [1,3,0,6,10,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step416747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297729 : Forces 13 101 13 [1,3,0,6,10,12,9,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374435
  decide +kernel

theorem step297730 : Forces 13 101 13 [1,3,0,6,10,0,9,11,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step206456 : Forces 13 101 12 [1,3,0,6,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step297727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297728⟩, True.intro⟩, True.intro⟩, step297729⟩, True.intro⟩, True.intro⟩, step297730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297731 : Forces 13 101 13 [1,3,0,6,10,0,9,0,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297732 : Forces 13 101 13 [1,3,12,6,10,0,9,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416750 : Forces 13 101 15 [1,3,0,6,10,12,9,0,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step416751 : Forces 13 101 15 [1,3,14,6,10,12,9,0,11,8,5,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step449745 : Forces 13 101 18 [1,3,0,6,10,12,9,14,11,8,5,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449746 : Forces 13 101 18 [1,3,17,6,10,12,9,14,11,8,5,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step446209 : Forces 13 101 17 [1,3,0,6,10,12,9,14,11,8,5,2] [] Required := by
  refine splitGap ?_ step449745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437603 : Forces 13 101 16 [1,3,0,6,10,12,9,14,11,8,5,2] [] Required := by
  refine advance 3 5 ?_ step446209
  decide +kernel

theorem step416752 : Forces 13 101 15 [1,3,0,6,10,12,9,14,11,8,5,2] [] Required := by
  refine advance 9 12 ?_ step437603
  decide +kernel

theorem step374436 : Forces 13 101 14 [1,3,0,6,10,12,9,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step416750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297733 : Forces 13 101 13 [1,3,0,6,10,12,9,0,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374436
  decide +kernel

theorem step416753 : Forces 13 101 15 [1,3,0,6,10,0,9,12,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416754 : Forces 13 101 15 [1,3,14,6,10,0,9,12,11,8,5,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step416755 : Forces 13 101 15 [1,3,0,6,10,14,9,12,11,8,5,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step374437 : Forces 13 101 14 [1,3,0,6,10,0,9,12,11,8,5,2] [] Required := by
  refine splitGap ?_ step416753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416754⟩, True.intro⟩, True.intro⟩, step416755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297734 : Forces 13 101 13 [1,3,0,6,10,0,9,12,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374437
  decide +kernel

theorem step206457 : Forces 13 101 12 [1,3,0,6,10,0,9,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step297731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297732⟩, True.intro⟩, True.intro⟩, step297733⟩, True.intro⟩, step297734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131484 : Forces 13 101 11 [1,3,0,6,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step206453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206454⟩, True.intro⟩, True.intro⟩, step206455⟩, True.intro⟩, step206456⟩, step206457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206458 : Forces 13 101 12 [1,3,0,6,0,10,9,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step206459 : Forces 13 101 12 [1,3,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297735 : Forces 13 101 13 [1,3,0,6,11,10,9,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step297736 : Forces 13 101 13 [1,3,12,6,11,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297737 : Forces 13 101 13 [1,3,0,6,11,10,9,12,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step297738 : Forces 13 101 13 [1,3,0,6,11,10,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step206460 : Forces 13 101 12 [1,3,0,6,11,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step297735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297737⟩, step297738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297739 : Forces 13 101 13 [1,3,0,6,0,10,9,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297740 : Forces 13 101 13 [1,3,12,6,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416756 : Forces 13 101 15 [1,3,0,6,12,10,9,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416757 : Forces 13 101 15 [1,3,14,6,12,10,9,11,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step416758 : Forces 13 101 15 [1,3,0,6,12,10,9,11,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step374438 : Forces 13 101 14 [1,3,0,6,12,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step416756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297741 : Forces 13 101 13 [1,3,0,6,12,10,9,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374438
  decide +kernel

theorem step297742 : Forces 13 101 13 [1,3,0,6,0,10,9,11,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step206461 : Forces 13 101 12 [1,3,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step297739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297740⟩, True.intro⟩, step297741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206462 : Forces 13 101 12 [1,3,0,6,0,10,9,0,11,8,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step131485 : Forces 13 101 11 [1,3,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step206458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206459⟩, True.intro⟩, step206460⟩, True.intro⟩, True.intro⟩, step206461⟩, step206462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206463 : Forces 13 101 12 [1,3,0,6,0,0,9,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step206464 : Forces 13 101 12 [1,3,11,6,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297743 : Forces 13 101 13 [1,3,0,6,11,0,9,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297744 : Forces 13 101 13 [1,3,12,6,11,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416759 : Forces 13 101 15 [1,3,0,6,11,12,9,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416760 : Forces 13 101 15 [1,3,14,6,11,12,9,10,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step416761 : Forces 13 101 15 [1,3,0,6,11,12,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step374439 : Forces 13 101 14 [1,3,0,6,11,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step416759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297745 : Forces 13 101 13 [1,3,0,6,11,12,9,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374439
  decide +kernel

theorem step416762 : Forces 13 101 15 [1,3,0,6,11,0,9,10,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416763 : Forces 13 101 15 [1,3,14,6,11,0,9,10,12,8,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step416764 : Forces 13 101 15 [1,3,0,6,11,14,9,10,12,8,5,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step374440 : Forces 13 101 14 [1,3,0,6,11,0,9,10,12,8,5,2] [] Required := by
  refine splitGap ?_ step416762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416763⟩, True.intro⟩, True.intro⟩, step416764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297746 : Forces 13 101 13 [1,3,0,6,11,0,9,10,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374440
  decide +kernel

theorem step206465 : Forces 13 101 12 [1,3,0,6,11,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step297743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297744⟩, True.intro⟩, True.intro⟩, step297745⟩, True.intro⟩, True.intro⟩, step297746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297747 : Forces 13 101 13 [1,3,0,6,0,11,9,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297748 : Forces 13 101 13 [1,3,12,6,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416765 : Forces 13 101 15 [1,3,0,6,12,11,9,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416766 : Forces 13 101 15 [1,3,14,6,12,11,9,10,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step416767 : Forces 13 101 15 [1,3,0,6,12,11,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step374441 : Forces 13 101 14 [1,3,0,6,12,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step416765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297749 : Forces 13 101 13 [1,3,0,6,12,11,9,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374441
  decide +kernel

theorem step297750 : Forces 13 101 13 [1,3,0,6,0,11,9,10,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step206466 : Forces 13 101 12 [1,3,0,6,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step297747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297748⟩, True.intro⟩, step297749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206467 : Forces 13 101 12 [1,3,0,6,0,0,9,10,11,8,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131486 : Forces 13 101 11 [1,3,0,6,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step206463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206464⟩, True.intro⟩, step206465⟩, step206466⟩, True.intro⟩, True.intro⟩, step206467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206468 : Forces 13 101 12 [1,3,0,6,0,0,9,0,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step206469 : Forces 13 101 12 [1,3,11,6,0,0,9,0,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297751 : Forces 13 101 13 [1,3,0,6,11,0,9,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297752 : Forces 13 101 13 [1,3,12,6,11,0,9,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297753 : Forces 13 101 13 [1,3,0,6,11,12,9,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step416768 : Forces 13 101 15 [1,3,0,6,11,0,9,12,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416769 : Forces 13 101 15 [1,3,14,6,11,0,9,12,10,8,5,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step416770 : Forces 13 101 15 [1,3,0,6,11,14,9,12,10,8,5,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step374442 : Forces 13 101 14 [1,3,0,6,11,0,9,12,10,8,5,2] [] Required := by
  refine splitGap ?_ step416768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416769⟩, True.intro⟩, True.intro⟩, step416770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297754 : Forces 13 101 13 [1,3,0,6,11,0,9,12,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374442
  decide +kernel

theorem step206470 : Forces 13 101 12 [1,3,0,6,11,0,9,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step297751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297752⟩, True.intro⟩, True.intro⟩, step297753⟩, True.intro⟩, step297754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297755 : Forces 13 101 13 [1,3,0,6,0,11,9,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297756 : Forces 13 101 13 [1,3,12,6,0,11,9,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297757 : Forces 13 101 13 [1,3,0,6,12,11,9,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step416771 : Forces 13 101 15 [1,3,0,6,0,11,9,12,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step416772 : Forces 13 101 15 [1,3,14,6,0,11,9,12,10,8,5,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step416773 : Forces 13 101 15 [1,3,0,6,14,11,9,12,10,8,5,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step374443 : Forces 13 101 14 [1,3,0,6,0,11,9,12,10,8,5,2] [] Required := by
  refine splitGap ?_ step416771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416772⟩, True.intro⟩, step416773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297758 : Forces 13 101 13 [1,3,0,6,0,11,9,12,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374443
  decide +kernel

theorem step206471 : Forces 13 101 12 [1,3,0,6,0,11,9,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step297755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297756⟩, True.intro⟩, step297757⟩, True.intro⟩, True.intro⟩, step297758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297759 : Forces 13 101 13 [1,3,0,6,0,0,9,11,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step297760 : Forces 13 101 13 [1,3,12,6,0,0,9,11,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297761 : Forces 13 101 13 [1,3,0,6,12,0,9,11,10,8,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step297762 : Forces 13 101 13 [1,3,0,6,0,12,9,11,10,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step206472 : Forces 13 101 12 [1,3,0,6,0,0,9,11,10,8,5,2] [] Required := by
  refine splitGap ?_ step297759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297760⟩, True.intro⟩, step297761⟩, step297762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131487 : Forces 13 101 11 [1,3,0,6,0,0,9,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step206468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206469⟩, True.intro⟩, step206470⟩, step206471⟩, True.intro⟩, step206472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72499 : Forces 13 101 10 [1,3,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step131482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131483⟩, True.intro⟩, step131484⟩, step131485⟩, True.intro⟩, step131486⟩, step131487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131488 : Forces 13 101 11 [1,3,0,6,0,0,0,9,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step131489 : Forces 13 101 11 [1,3,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step206473 : Forces 13 101 12 [1,3,0,6,10,0,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step206474 : Forces 13 101 12 [1,3,11,6,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297763 : Forces 13 101 13 [1,3,0,6,10,11,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297764 : Forces 13 101 13 [1,3,12,6,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297765 : Forces 13 101 13 [1,3,0,6,10,11,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step297766 : Forces 13 101 13 [1,3,0,6,10,11,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step206475 : Forces 13 101 12 [1,3,0,6,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step297763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297765⟩, True.intro⟩, step297766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297767 : Forces 13 101 13 [1,3,0,6,10,0,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297768 : Forces 13 101 13 [1,3,12,6,10,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416774 : Forces 13 101 15 [1,3,0,6,10,12,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416775 : Forces 13 101 15 [1,3,14,6,10,12,11,9,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step416776 : Forces 13 101 15 [1,3,0,6,10,12,11,9,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step374444 : Forces 13 101 14 [1,3,0,6,10,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step416774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297769 : Forces 13 101 13 [1,3,0,6,10,12,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374444
  decide +kernel

theorem step297770 : Forces 13 101 13 [1,3,0,6,10,0,11,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step206476 : Forces 13 101 12 [1,3,0,6,10,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step297767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297768⟩, True.intro⟩, True.intro⟩, step297769⟩, True.intro⟩, True.intro⟩, step297770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297771 : Forces 13 101 13 [1,3,0,6,10,0,0,9,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297772 : Forces 13 101 13 [1,3,12,6,10,0,0,9,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297773 : Forces 13 101 13 [1,3,0,6,10,12,0,9,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step416777 : Forces 13 101 15 [1,3,0,6,10,0,12,9,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416778 : Forces 13 101 15 [1,3,14,6,10,0,12,9,11,8,5,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step416779 : Forces 13 101 15 [1,3,0,6,10,14,12,9,11,8,5,2] [] Required := by
  refine collision 5 7 8 12 26 ?_
  decide +kernel

theorem step374445 : Forces 13 101 14 [1,3,0,6,10,0,12,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step416777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416778⟩, True.intro⟩, True.intro⟩, step416779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297774 : Forces 13 101 13 [1,3,0,6,10,0,12,9,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374445
  decide +kernel

theorem step206477 : Forces 13 101 12 [1,3,0,6,10,0,0,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step297771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297772⟩, True.intro⟩, True.intro⟩, step297773⟩, step297774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131490 : Forces 13 101 11 [1,3,0,6,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step206473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206474⟩, True.intro⟩, True.intro⟩, step206475⟩, step206476⟩, True.intro⟩, step206477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206478 : Forces 13 101 12 [1,3,0,6,0,10,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206479 : Forces 13 101 12 [1,3,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297775 : Forces 13 101 13 [1,3,0,6,11,10,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297776 : Forces 13 101 13 [1,3,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297777 : Forces 13 101 13 [1,3,0,6,11,10,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step297778 : Forces 13 101 13 [1,3,0,6,11,10,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step206480 : Forces 13 101 12 [1,3,0,6,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step297775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297777⟩, True.intro⟩, step297778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297779 : Forces 13 101 13 [1,3,0,6,0,10,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297780 : Forces 13 101 13 [1,3,12,6,0,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416780 : Forces 13 101 15 [1,3,0,6,12,10,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416781 : Forces 13 101 15 [1,3,14,6,12,10,11,9,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step416782 : Forces 13 101 15 [1,3,0,6,12,10,11,9,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step374446 : Forces 13 101 14 [1,3,0,6,12,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step416780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297781 : Forces 13 101 13 [1,3,0,6,12,10,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374446
  decide +kernel

theorem step297782 : Forces 13 101 13 [1,3,0,6,0,10,11,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step206481 : Forces 13 101 12 [1,3,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step297779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297780⟩, True.intro⟩, step297781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297783 : Forces 13 101 13 [1,3,0,6,0,10,0,9,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297784 : Forces 13 101 13 [1,3,12,6,0,10,0,9,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297785 : Forces 13 101 13 [1,3,0,6,12,10,0,9,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step416783 : Forces 13 101 15 [1,3,0,6,0,10,12,9,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step416784 : Forces 13 101 15 [1,3,14,6,0,10,12,9,11,8,5,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step416785 : Forces 13 101 15 [1,3,0,6,14,10,12,9,11,8,5,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step374447 : Forces 13 101 14 [1,3,0,6,0,10,12,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step416783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416784⟩, True.intro⟩, step416785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297786 : Forces 13 101 13 [1,3,0,6,0,10,12,9,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374447
  decide +kernel

theorem step206482 : Forces 13 101 12 [1,3,0,6,0,10,0,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step297783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297784⟩, True.intro⟩, step297785⟩, True.intro⟩, step297786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131491 : Forces 13 101 11 [1,3,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step206478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206479⟩, True.intro⟩, step206480⟩, True.intro⟩, step206481⟩, True.intro⟩, step206482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206483 : Forces 13 101 12 [1,3,0,6,0,0,10,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step206484 : Forces 13 101 12 [1,3,11,6,0,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297787 : Forces 13 101 13 [1,3,0,6,11,0,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297788 : Forces 13 101 13 [1,3,12,6,11,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416786 : Forces 13 101 15 [1,3,0,6,11,12,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416787 : Forces 13 101 15 [1,3,14,6,11,12,10,9,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step416788 : Forces 13 101 15 [1,3,0,6,11,12,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step374448 : Forces 13 101 14 [1,3,0,6,11,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step416786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297789 : Forces 13 101 13 [1,3,0,6,11,12,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374448
  decide +kernel

theorem step416789 : Forces 13 101 15 [1,3,0,6,11,0,10,9,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416790 : Forces 13 101 15 [1,3,14,6,11,0,10,9,12,8,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step416791 : Forces 13 101 15 [1,3,0,6,11,14,10,9,12,8,5,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step374449 : Forces 13 101 14 [1,3,0,6,11,0,10,9,12,8,5,2] [] Required := by
  refine splitGap ?_ step416789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416790⟩, True.intro⟩, True.intro⟩, step416791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297790 : Forces 13 101 13 [1,3,0,6,11,0,10,9,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374449
  decide +kernel

theorem step206485 : Forces 13 101 12 [1,3,0,6,11,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step297787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297788⟩, True.intro⟩, True.intro⟩, step297789⟩, True.intro⟩, True.intro⟩, step297790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297791 : Forces 13 101 13 [1,3,0,6,0,11,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297792 : Forces 13 101 13 [1,3,12,6,0,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416792 : Forces 13 101 15 [1,3,0,6,12,11,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416793 : Forces 13 101 15 [1,3,14,6,12,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step416794 : Forces 13 101 15 [1,3,0,6,12,11,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step374450 : Forces 13 101 14 [1,3,0,6,12,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step416792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297793 : Forces 13 101 13 [1,3,0,6,12,11,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374450
  decide +kernel

theorem step297794 : Forces 13 101 13 [1,3,0,6,0,11,10,9,12,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step206486 : Forces 13 101 12 [1,3,0,6,0,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step297791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297792⟩, True.intro⟩, step297793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206487 : Forces 13 101 12 [1,3,0,6,0,0,10,9,11,8,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131492 : Forces 13 101 11 [1,3,0,6,0,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step206483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206484⟩, True.intro⟩, step206485⟩, step206486⟩, True.intro⟩, True.intro⟩, step206487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206488 : Forces 13 101 12 [1,3,0,6,0,0,0,9,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step206489 : Forces 13 101 12 [1,3,11,6,0,0,0,9,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297795 : Forces 13 101 13 [1,3,0,6,11,0,0,9,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297796 : Forces 13 101 13 [1,3,12,6,11,0,0,9,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297797 : Forces 13 101 13 [1,3,0,6,11,12,0,9,10,8,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step416795 : Forces 13 101 15 [1,3,0,6,11,0,12,9,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416796 : Forces 13 101 15 [1,3,14,6,11,0,12,9,10,8,5,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step416797 : Forces 13 101 15 [1,3,0,6,11,14,12,9,10,8,5,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step374451 : Forces 13 101 14 [1,3,0,6,11,0,12,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step416795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416796⟩, True.intro⟩, True.intro⟩, step416797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297798 : Forces 13 101 13 [1,3,0,6,11,0,12,9,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374451
  decide +kernel

theorem step206490 : Forces 13 101 12 [1,3,0,6,11,0,0,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step297795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297796⟩, True.intro⟩, True.intro⟩, step297797⟩, step297798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206491 : Forces 13 101 12 [1,3,0,6,0,11,0,9,10,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step206492 : Forces 13 101 12 [1,3,0,6,0,0,11,9,10,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step131493 : Forces 13 101 11 [1,3,0,6,0,0,0,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step206488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206489⟩, True.intro⟩, step206490⟩, step206491⟩, step206492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72500 : Forces 13 101 10 [1,3,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131489⟩, True.intro⟩, step131490⟩, step131491⟩, step131492⟩, True.intro⟩, step131493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131494 : Forces 13 101 11 [1,3,0,6,0,0,0,0,9,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step131495 : Forces 13 101 11 [1,3,10,6,0,0,0,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step206493 : Forces 13 101 12 [1,3,0,6,10,0,0,0,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step206494 : Forces 13 101 12 [1,3,11,6,10,0,0,0,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step297799 : Forces 13 101 13 [1,3,0,6,10,11,0,0,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step297800 : Forces 13 101 13 [1,3,12,6,10,11,0,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416798 : Forces 13 101 15 [1,3,0,6,10,11,12,0,9,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step416799 : Forces 13 101 15 [1,3,14,6,10,11,12,0,9,8,5,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step416800 : Forces 13 101 15 [1,3,0,6,10,11,12,14,9,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step374452 : Forces 13 101 14 [1,3,0,6,10,11,12,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step416798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297801 : Forces 13 101 13 [1,3,0,6,10,11,12,0,9,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374452
  decide +kernel

theorem step297802 : Forces 13 101 13 [1,3,0,6,10,11,0,12,9,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step206495 : Forces 13 101 12 [1,3,0,6,10,11,0,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step297799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297801⟩, step297802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297803 : Forces 13 101 13 [1,3,0,6,10,0,11,0,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297804 : Forces 13 101 13 [1,3,12,6,10,0,11,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297805 : Forces 13 101 13 [1,3,0,6,10,12,11,0,9,8,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step416801 : Forces 13 101 15 [1,3,0,6,10,0,11,12,9,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416802 : Forces 13 101 15 [1,3,14,6,10,0,11,12,9,8,5,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step416803 : Forces 13 101 15 [1,3,0,6,10,14,11,12,9,8,5,2] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step374453 : Forces 13 101 14 [1,3,0,6,10,0,11,12,9,8,5,2] [] Required := by
  refine splitGap ?_ step416801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416802⟩, True.intro⟩, True.intro⟩, step416803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297806 : Forces 13 101 13 [1,3,0,6,10,0,11,12,9,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374453
  decide +kernel

theorem step206496 : Forces 13 101 12 [1,3,0,6,10,0,11,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step297803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297804⟩, True.intro⟩, True.intro⟩, step297805⟩, True.intro⟩, step297806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297807 : Forces 13 101 13 [1,3,0,6,10,0,0,11,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297808 : Forces 13 101 13 [1,3,12,6,10,0,0,11,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297809 : Forces 13 101 13 [1,3,0,6,10,12,0,11,9,8,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step416804 : Forces 13 101 15 [1,3,0,6,10,0,12,11,9,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416805 : Forces 13 101 15 [1,3,14,6,10,0,12,11,9,8,5,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step416806 : Forces 13 101 15 [1,3,0,6,10,14,12,11,9,8,5,2] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step374454 : Forces 13 101 14 [1,3,0,6,10,0,12,11,9,8,5,2] [] Required := by
  refine splitGap ?_ step416804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416805⟩, True.intro⟩, True.intro⟩, step416806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297810 : Forces 13 101 13 [1,3,0,6,10,0,12,11,9,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374454
  decide +kernel

theorem step206497 : Forces 13 101 12 [1,3,0,6,10,0,0,11,9,8,5,2] [] Required := by
  refine splitGap ?_ step297807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297808⟩, True.intro⟩, True.intro⟩, step297809⟩, step297810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131496 : Forces 13 101 11 [1,3,0,6,10,0,0,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step206493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206494⟩, True.intro⟩, True.intro⟩, step206495⟩, step206496⟩, step206497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206498 : Forces 13 101 12 [1,3,0,6,0,10,0,0,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206499 : Forces 13 101 12 [1,3,11,6,0,10,0,0,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step206500 : Forces 13 101 12 [1,3,0,6,11,10,0,0,9,8,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step297811 : Forces 13 101 13 [1,3,0,6,0,10,11,0,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297812 : Forces 13 101 13 [1,3,12,6,0,10,11,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step297813 : Forces 13 101 13 [1,3,0,6,12,10,11,0,9,8,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step297814 : Forces 13 101 13 [1,3,0,6,0,10,11,12,9,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step206501 : Forces 13 101 12 [1,3,0,6,0,10,11,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step297811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297812⟩, True.intro⟩, step297813⟩, True.intro⟩, True.intro⟩, step297814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206502 : Forces 13 101 12 [1,3,0,6,0,10,0,11,9,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step131497 : Forces 13 101 11 [1,3,0,6,0,10,0,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step206498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206499⟩, True.intro⟩, step206500⟩, True.intro⟩, step206501⟩, step206502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206503 : Forces 13 101 12 [1,3,0,6,0,0,10,0,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step206504 : Forces 13 101 12 [1,3,11,6,0,0,10,0,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step206505 : Forces 13 101 12 [1,3,0,6,11,0,10,0,9,8,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step297815 : Forces 13 101 13 [1,3,0,6,0,11,10,0,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297816 : Forces 13 101 13 [1,3,12,6,0,11,10,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416807 : Forces 13 101 15 [1,3,0,6,12,11,10,0,9,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step416808 : Forces 13 101 15 [1,3,14,6,12,11,10,0,9,8,5,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step416809 : Forces 13 101 15 [1,3,0,6,12,11,10,14,9,8,5,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step374455 : Forces 13 101 14 [1,3,0,6,12,11,10,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step416807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297817 : Forces 13 101 13 [1,3,0,6,12,11,10,0,9,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374455
  decide +kernel

theorem step297818 : Forces 13 101 13 [1,3,0,6,0,11,10,12,9,8,5,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step206506 : Forces 13 101 12 [1,3,0,6,0,11,10,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step297815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297816⟩, True.intro⟩, step297817⟩, True.intro⟩, True.intro⟩, step297818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297819 : Forces 13 101 13 [1,3,0,6,0,0,10,11,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step297820 : Forces 13 101 13 [1,3,12,6,0,0,10,11,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416810 : Forces 13 101 15 [1,3,0,6,12,0,10,11,9,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416811 : Forces 13 101 15 [1,3,14,6,12,0,10,11,9,8,5,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step416812 : Forces 13 101 15 [1,3,0,6,12,14,10,11,9,8,5,2] [] Required := by
  refine collision 5 7 8 12 24 ?_
  decide +kernel

theorem step374456 : Forces 13 101 14 [1,3,0,6,12,0,10,11,9,8,5,2] [] Required := by
  refine splitGap ?_ step416810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416811⟩, True.intro⟩, True.intro⟩, step416812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297821 : Forces 13 101 13 [1,3,0,6,12,0,10,11,9,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374456
  decide +kernel

theorem step297822 : Forces 13 101 13 [1,3,0,6,0,12,10,11,9,8,5,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step206507 : Forces 13 101 12 [1,3,0,6,0,0,10,11,9,8,5,2] [] Required := by
  refine splitGap ?_ step297819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297820⟩, True.intro⟩, step297821⟩, step297822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131498 : Forces 13 101 11 [1,3,0,6,0,0,10,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step206503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206504⟩, True.intro⟩, step206505⟩, step206506⟩, True.intro⟩, step206507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131499 : Forces 13 101 11 [1,3,0,6,0,0,0,10,9,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step72501 : Forces 13 101 10 [1,3,0,6,0,0,0,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step131494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131495⟩, True.intro⟩, step131496⟩, step131497⟩, step131498⟩, step131499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33639 : Forces 13 101 9 [1,3,0,6,0,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step72495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72496⟩, True.intro⟩, step72497⟩, step72498⟩, step72499⟩, step72500⟩, step72501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33640 : Forces 13 101 9 [1,3,0,0,6,0,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step33641 : Forces 13 101 9 [1,3,8,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x154d13c63182108)] ?_
  decide +kernel

theorem step72502 : Forces 13 101 10 [1,3,0,8,6,0,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step72503 : Forces 13 101 10 [1,3,9,8,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

end Pure13L101
