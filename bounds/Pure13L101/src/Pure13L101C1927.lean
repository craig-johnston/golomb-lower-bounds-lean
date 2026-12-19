import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95215 : Forces 13 101 10 [3,1,0,0,7,5,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step95216 : Forces 13 101 10 [3,1,9,0,7,5,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x32caa992730839478c41862083102),(416,p 0x32caa890730739468c41862082902),(4167,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step159607 : Forces 13 101 11 [3,1,0,9,7,5,0,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step159608 : Forces 13 101 11 [3,1,10,9,7,5,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step243676 : Forces 13 101 12 [3,1,0,9,7,5,10,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step243677 : Forces 13 101 12 [3,1,11,9,7,5,10,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step243678 : Forces 13 101 12 [3,1,0,9,7,5,10,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step398747 : Forces 13 101 14 [3,1,0,9,7,5,10,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398748 : Forces 13 101 14 [3,1,13,9,7,5,10,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step430145 : Forces 13 101 15 [3,1,0,9,7,5,10,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430146 : Forces 13 101 15 [3,1,14,9,7,5,10,13,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step430147 : Forces 13 101 15 [3,1,0,9,7,5,10,13,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step398749 : Forces 13 101 14 [3,1,0,9,7,5,10,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step430145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398750 : Forces 13 101 14 [3,1,0,9,7,5,10,0,11,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step339582 : Forces 13 101 13 [3,1,0,9,7,5,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step398747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398749⟩, True.intro⟩, step398750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243679 : Forces 13 101 12 [3,1,0,9,7,5,10,0,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339582
  decide +kernel

theorem step398751 : Forces 13 101 14 [3,1,0,9,7,5,10,0,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step398752 : Forces 13 101 14 [3,1,13,9,7,5,10,0,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430148 : Forces 13 101 15 [3,1,0,9,7,5,10,13,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430149 : Forces 13 101 15 [3,1,14,9,7,5,10,13,0,11,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step430150 : Forces 13 101 15 [3,1,0,9,7,5,10,13,14,11,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step398753 : Forces 13 101 14 [3,1,0,9,7,5,10,13,0,11,6,2] [] Required := by
  refine splitGap ?_ step430148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430151 : Forces 13 101 15 [3,1,0,9,7,5,10,0,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430152 : Forces 13 101 15 [3,1,14,9,7,5,10,0,13,11,6,2] [] Required := by
  refine collision 2 5 8 11 30 ?_
  decide +kernel

theorem step430153 : Forces 13 101 15 [3,1,0,9,7,5,10,14,13,11,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step398754 : Forces 13 101 14 [3,1,0,9,7,5,10,0,13,11,6,2] [] Required := by
  refine splitGap ?_ step430151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339583 : Forces 13 101 13 [3,1,0,9,7,5,10,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step398751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398753⟩, step398754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243680 : Forces 13 101 12 [3,1,0,9,7,5,10,0,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step339583
  decide +kernel

theorem step159609 : Forces 13 101 11 [3,1,0,9,7,5,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step243676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243678⟩, step243679⟩, step243680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243681 : Forces 13 101 12 [3,1,0,9,7,5,0,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step243682 : Forces 13 101 12 [3,1,11,9,7,5,0,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step243683 : Forces 13 101 12 [3,1,0,9,7,5,11,10,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step243684 : Forces 13 101 12 [3,1,0,9,7,5,0,10,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step398755 : Forces 13 101 14 [3,1,0,9,7,5,0,10,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step398756 : Forces 13 101 14 [3,1,13,9,7,5,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430154 : Forces 13 101 15 [3,1,0,9,7,5,13,10,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430155 : Forces 13 101 15 [3,1,14,9,7,5,13,10,0,11,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step430156 : Forces 13 101 15 [3,1,0,9,7,5,13,10,14,11,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step398757 : Forces 13 101 14 [3,1,0,9,7,5,13,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step430154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430157 : Forces 13 101 15 [3,1,0,9,7,5,0,10,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step430158 : Forces 13 101 15 [3,1,14,9,7,5,0,10,13,11,6,2] [] Required := by
  refine collision 2 5 8 11 30 ?_
  decide +kernel

theorem step430159 : Forces 13 101 15 [3,1,0,9,7,5,14,10,13,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step398758 : Forces 13 101 14 [3,1,0,9,7,5,0,10,13,11,6,2] [] Required := by
  refine splitGap ?_ step430157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339584 : Forces 13 101 13 [3,1,0,9,7,5,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step398755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398757⟩, True.intro⟩, step398758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243685 : Forces 13 101 12 [3,1,0,9,7,5,0,10,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step339584
  decide +kernel

theorem step159610 : Forces 13 101 11 [3,1,0,9,7,5,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step243681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243683⟩, True.intro⟩, step243684⟩, step243685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243686 : Forces 13 101 12 [3,1,0,9,7,5,0,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243687 : Forces 13 101 12 [3,1,11,9,7,5,0,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step243688 : Forces 13 101 12 [3,1,0,9,7,5,11,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step243689 : Forces 13 101 12 [3,1,0,9,7,5,0,11,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step243690 : Forces 13 101 12 [3,1,0,9,7,5,0,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step159611 : Forces 13 101 11 [3,1,0,9,7,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step243686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243688⟩, step243689⟩, True.intro⟩, step243690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159612 : Forces 13 101 11 [3,1,0,9,7,5,0,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step95217 : Forces 13 101 10 [3,1,0,9,7,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step159607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159609⟩, step159610⟩, step159611⟩, step159612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159613 : Forces 13 101 11 [3,1,0,0,7,5,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step159614 : Forces 13 101 11 [3,1,10,0,7,5,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step243691 : Forces 13 101 12 [3,1,0,10,7,5,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step243692 : Forces 13 101 12 [3,1,11,10,7,5,9,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step398759 : Forces 13 101 14 [3,1,0,10,7,5,9,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step398760 : Forces 13 101 14 [3,1,13,10,7,5,9,11,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step398761 : Forces 13 101 14 [3,1,0,10,7,5,9,11,13,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step398762 : Forces 13 101 14 [3,1,0,10,7,5,9,11,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step339585 : Forces 13 101 13 [3,1,0,10,7,5,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step398759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398761⟩, step398762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243693 : Forces 13 101 12 [3,1,0,10,7,5,9,11,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339585
  decide +kernel

theorem step398763 : Forces 13 101 14 [3,1,0,10,7,5,9,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398764 : Forces 13 101 14 [3,1,13,10,7,5,9,0,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step398765 : Forces 13 101 14 [3,1,0,10,7,5,9,13,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step398766 : Forces 13 101 14 [3,1,0,10,7,5,9,0,11,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step339586 : Forces 13 101 13 [3,1,0,10,7,5,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step398763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398765⟩, True.intro⟩, step398766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243694 : Forces 13 101 12 [3,1,0,10,7,5,9,0,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339586
  decide +kernel

theorem step243695 : Forces 13 101 12 [3,1,0,10,7,5,9,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step159615 : Forces 13 101 11 [3,1,0,10,7,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step243691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243693⟩, step243694⟩, step243695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243696 : Forces 13 101 12 [3,1,0,0,7,5,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step243697 : Forces 13 101 12 [3,1,11,0,7,5,9,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step243698 : Forces 13 101 12 [3,1,0,11,7,5,9,10,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x65931281493894984a4a34618830c2),(1111,p 0xca64a501c318818c2),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step243699 : Forces 13 101 12 [3,1,0,0,7,5,9,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step243700 : Forces 13 101 12 [3,1,0,0,7,5,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step159616 : Forces 13 101 11 [3,1,0,0,7,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step243696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243697⟩, step243698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243699⟩, step243700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243701 : Forces 13 101 12 [3,1,0,0,7,5,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step243702 : Forces 13 101 12 [3,1,11,0,7,5,9,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398767 : Forces 13 101 14 [3,1,0,11,7,5,9,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398768 : Forces 13 101 14 [3,1,13,11,7,5,9,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step398769 : Forces 13 101 14 [3,1,0,11,7,5,9,13,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step398770 : Forces 13 101 14 [3,1,0,11,7,5,9,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step339587 : Forces 13 101 13 [3,1,0,11,7,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step398767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398769⟩, True.intro⟩, step398770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243703 : Forces 13 101 12 [3,1,0,11,7,5,9,0,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339587
  decide +kernel

theorem step243704 : Forces 13 101 12 [3,1,0,0,7,5,9,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step243705 : Forces 13 101 12 [3,1,0,0,7,5,9,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step159617 : Forces 13 101 11 [3,1,0,0,7,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step243701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243702⟩, step243703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243704⟩, True.intro⟩, step243705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159618 : Forces 13 101 11 [3,1,0,0,7,5,9,0,0,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step95218 : Forces 13 101 10 [3,1,0,0,7,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step159613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159614⟩, step159615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159616⟩, step159617⟩, step159618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159619 : Forces 13 101 11 [3,1,0,0,7,5,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step159620 : Forces 13 101 11 [3,1,10,0,7,5,0,9,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0992730939478c41862083102),(555,p 0x2e4a523c73982108),(1667,p 0xb92948739c2108),(555,p 0xa92948739c2108),(1111,p 0x94a439ce)] ?_
  decide +kernel

theorem step243706 : Forces 13 101 12 [3,1,0,10,7,5,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step243707 : Forces 13 101 12 [3,1,11,10,7,5,0,9,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398771 : Forces 13 101 14 [3,1,0,10,7,5,11,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step398772 : Forces 13 101 14 [3,1,13,10,7,5,11,9,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step398773 : Forces 13 101 14 [3,1,0,10,7,5,11,9,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step430160 : Forces 13 101 15 [3,1,0,10,7,5,11,9,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430161 : Forces 13 101 15 [3,1,14,10,7,5,11,9,0,13,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step430162 : Forces 13 101 15 [3,1,0,10,7,5,11,9,14,13,6,2] [] Required := by
  refine collision 3 7 8 11 33 ?_
  decide +kernel

theorem step398774 : Forces 13 101 14 [3,1,0,10,7,5,11,9,0,13,6,2] [] Required := by
  refine splitGap ?_ step430160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339588 : Forces 13 101 13 [3,1,0,10,7,5,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step398771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398773⟩, step398774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243708 : Forces 13 101 12 [3,1,0,10,7,5,11,9,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339588
  decide +kernel

theorem step398775 : Forces 13 101 14 [3,1,0,10,7,5,0,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step398776 : Forces 13 101 14 [3,1,13,10,7,5,0,9,11,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step398777 : Forces 13 101 14 [3,1,0,10,7,5,13,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step430163 : Forces 13 101 15 [3,1,0,10,7,5,0,9,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step430164 : Forces 13 101 15 [3,1,14,10,7,5,0,9,11,13,6,2] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step430165 : Forces 13 101 15 [3,1,0,10,7,5,14,9,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step398778 : Forces 13 101 14 [3,1,0,10,7,5,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step430163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339589 : Forces 13 101 13 [3,1,0,10,7,5,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step398775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398777⟩, True.intro⟩, True.intro⟩, step398778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243709 : Forces 13 101 12 [3,1,0,10,7,5,0,9,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339589
  decide +kernel

theorem step243710 : Forces 13 101 12 [3,1,0,10,7,5,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step159621 : Forces 13 101 11 [3,1,0,10,7,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step243706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243708⟩, True.intro⟩, step243709⟩, step243710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243711 : Forces 13 101 12 [3,1,0,0,7,5,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step243712 : Forces 13 101 12 [3,1,11,0,7,5,10,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step398779 : Forces 13 101 14 [3,1,0,11,7,5,10,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step398780 : Forces 13 101 14 [3,1,13,11,7,5,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step398781 : Forces 13 101 14 [3,1,0,11,7,5,10,9,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step398782 : Forces 13 101 14 [3,1,0,11,7,5,10,9,0,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step339590 : Forces 13 101 13 [3,1,0,11,7,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step398779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398781⟩, step398782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243713 : Forces 13 101 12 [3,1,0,11,7,5,10,9,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339590
  decide +kernel

theorem step398783 : Forces 13 101 14 [3,1,0,0,7,5,10,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398784 : Forces 13 101 14 [3,1,13,0,7,5,10,9,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step398785 : Forces 13 101 14 [3,1,0,13,7,5,10,9,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step398786 : Forces 13 101 14 [3,1,0,0,7,5,10,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step339591 : Forces 13 101 13 [3,1,0,0,7,5,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step398783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398784⟩, step398785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243714 : Forces 13 101 12 [3,1,0,0,7,5,10,9,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339591
  decide +kernel

theorem step243715 : Forces 13 101 12 [3,1,0,0,7,5,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step159622 : Forces 13 101 11 [3,1,0,0,7,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step243711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243712⟩, step243713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243714⟩, step243715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243716 : Forces 13 101 12 [3,1,0,0,7,5,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243717 : Forces 13 101 12 [3,1,11,0,7,5,0,9,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398787 : Forces 13 101 14 [3,1,0,11,7,5,0,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step398788 : Forces 13 101 14 [3,1,13,11,7,5,0,9,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step398789 : Forces 13 101 14 [3,1,0,11,7,5,13,9,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step398790 : Forces 13 101 14 [3,1,0,11,7,5,0,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step339592 : Forces 13 101 13 [3,1,0,11,7,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step398787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398789⟩, True.intro⟩, True.intro⟩, step398790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243718 : Forces 13 101 12 [3,1,0,11,7,5,0,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339592
  decide +kernel

theorem step398791 : Forces 13 101 14 [3,1,0,0,7,5,11,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443598 : Forces 13 101 16 [3,1,13,0,7,5,11,9,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443599 : Forces 13 101 16 [3,1,13,15,7,5,11,9,10,0,6,2] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step443600 : Forces 13 101 16 [3,1,13,0,7,5,11,9,10,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step430166 : Forces 13 101 15 [3,1,13,0,7,5,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step443598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398792 : Forces 13 101 14 [3,1,13,0,7,5,11,9,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step430166
  decide +kernel

theorem step398793 : Forces 13 101 14 [3,1,0,13,7,5,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step398794 : Forces 13 101 14 [3,1,0,0,7,5,11,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step339593 : Forces 13 101 13 [3,1,0,0,7,5,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step398791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398792⟩, step398793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243719 : Forces 13 101 12 [3,1,0,0,7,5,11,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339593
  decide +kernel

theorem step243720 : Forces 13 101 12 [3,1,0,0,7,5,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159623 : Forces 13 101 11 [3,1,0,0,7,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step243716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243717⟩, step243718⟩, True.intro⟩, True.intro⟩, step243719⟩, True.intro⟩, True.intro⟩, step243720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243721 : Forces 13 101 12 [3,1,0,0,7,5,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step243722 : Forces 13 101 12 [3,1,11,0,7,5,0,9,0,10,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step243723 : Forces 13 101 12 [3,1,0,11,7,5,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step243724 : Forces 13 101 12 [3,1,0,0,7,5,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step398795 : Forces 13 101 14 [3,1,0,0,7,5,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398796 : Forces 13 101 14 [3,1,13,0,7,5,0,9,11,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x3c73982908)] ?_
  decide +kernel

theorem step398797 : Forces 13 101 14 [3,1,0,13,7,5,0,9,11,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step398798 : Forces 13 101 14 [3,1,0,0,7,5,13,9,11,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step339594 : Forces 13 101 13 [3,1,0,0,7,5,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step398795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398796⟩, step398797⟩, True.intro⟩, True.intro⟩, step398798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243725 : Forces 13 101 12 [3,1,0,0,7,5,0,9,11,10,6,2] [] Required := by
  refine advance 4 6 ?_ step339594
  decide +kernel

theorem step159624 : Forces 13 101 11 [3,1,0,0,7,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step243721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243722⟩, step243723⟩, True.intro⟩, True.intro⟩, step243724⟩, True.intro⟩, step243725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95219 : Forces 13 101 10 [3,1,0,0,7,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step159619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159620⟩, step159621⟩, True.intro⟩, True.intro⟩, step159622⟩, True.intro⟩, step159623⟩, step159624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159625 : Forces 13 101 11 [3,1,0,0,7,5,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step159626 : Forces 13 101 11 [3,1,10,0,7,5,0,0,9,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x19314932992730839478c41862083102),(715,p 0x529444739c2108),(2142,p 0x294a2239ce),(715,p 0xa52839ce)] ?_
  decide +kernel

theorem step243726 : Forces 13 101 12 [3,1,0,10,7,5,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243727 : Forces 13 101 12 [3,1,11,10,7,5,0,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398799 : Forces 13 101 14 [3,1,0,10,7,5,11,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398800 : Forces 13 101 14 [3,1,13,10,7,5,11,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step398801 : Forces 13 101 14 [3,1,0,10,7,5,11,13,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step398802 : Forces 13 101 14 [3,1,0,10,7,5,11,0,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step339595 : Forces 13 101 13 [3,1,0,10,7,5,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step398799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398801⟩, True.intro⟩, step398802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243728 : Forces 13 101 12 [3,1,0,10,7,5,11,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339595
  decide +kernel

theorem step398803 : Forces 13 101 14 [3,1,0,10,7,5,0,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step398804 : Forces 13 101 14 [3,1,13,10,7,5,0,11,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step430167 : Forces 13 101 15 [3,1,0,10,7,5,13,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430168 : Forces 13 101 15 [3,1,14,10,7,5,13,11,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step430169 : Forces 13 101 15 [3,1,0,10,7,5,13,11,9,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step398805 : Forces 13 101 14 [3,1,0,10,7,5,13,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step430167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398806 : Forces 13 101 14 [3,1,0,10,7,5,0,11,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step339596 : Forces 13 101 13 [3,1,0,10,7,5,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step398803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398805⟩, True.intro⟩, True.intro⟩, step398806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243729 : Forces 13 101 12 [3,1,0,10,7,5,0,11,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339596
  decide +kernel

theorem step243730 : Forces 13 101 12 [3,1,0,10,7,5,0,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step159627 : Forces 13 101 11 [3,1,0,10,7,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step243726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243728⟩, step243729⟩, True.intro⟩, step243730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243731 : Forces 13 101 12 [3,1,0,0,7,5,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step243732 : Forces 13 101 12 [3,1,11,0,7,5,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step398807 : Forces 13 101 14 [3,1,0,11,7,5,10,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398808 : Forces 13 101 14 [3,1,13,11,7,5,10,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step398809 : Forces 13 101 14 [3,1,0,11,7,5,10,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step398810 : Forces 13 101 14 [3,1,0,11,7,5,10,0,9,13,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step339597 : Forces 13 101 13 [3,1,0,11,7,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step398807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398809⟩, True.intro⟩, step398810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243733 : Forces 13 101 12 [3,1,0,11,7,5,10,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339597
  decide +kernel

theorem step398811 : Forces 13 101 14 [3,1,0,0,7,5,10,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398812 : Forces 13 101 14 [3,1,13,0,7,5,10,11,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step398813 : Forces 13 101 14 [3,1,0,13,7,5,10,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step398814 : Forces 13 101 14 [3,1,0,0,7,5,10,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step339598 : Forces 13 101 13 [3,1,0,0,7,5,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step398811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398812⟩, step398813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243734 : Forces 13 101 12 [3,1,0,0,7,5,10,11,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339598
  decide +kernel

theorem step398815 : Forces 13 101 14 [3,1,0,0,7,5,10,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step398816 : Forces 13 101 14 [3,1,13,0,7,5,10,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398817 : Forces 13 101 14 [3,1,0,13,7,5,10,0,9,11,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step398818 : Forces 13 101 14 [3,1,0,0,7,5,10,13,9,11,6,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step339599 : Forces 13 101 13 [3,1,0,0,7,5,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step398815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398816⟩, step398817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243735 : Forces 13 101 12 [3,1,0,0,7,5,10,0,9,11,6,2] [] Required := by
  refine advance 4 6 ?_ step339599
  decide +kernel

theorem step159628 : Forces 13 101 11 [3,1,0,0,7,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step243731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243732⟩, step243733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243734⟩, True.intro⟩, step243735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243736 : Forces 13 101 12 [3,1,0,0,7,5,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243737 : Forces 13 101 12 [3,1,11,0,7,5,0,10,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398819 : Forces 13 101 14 [3,1,0,11,7,5,0,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step398820 : Forces 13 101 14 [3,1,13,11,7,5,0,10,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step398821 : Forces 13 101 14 [3,1,0,11,7,5,13,10,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step398822 : Forces 13 101 14 [3,1,0,11,7,5,0,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step339600 : Forces 13 101 13 [3,1,0,11,7,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step398819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398821⟩, True.intro⟩, True.intro⟩, step398822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243738 : Forces 13 101 12 [3,1,0,11,7,5,0,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339600
  decide +kernel

theorem step398823 : Forces 13 101 14 [3,1,0,0,7,5,11,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443601 : Forces 13 101 16 [3,1,13,0,7,5,11,10,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443602 : Forces 13 101 16 [3,1,13,15,7,5,11,10,9,0,6,2] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step443603 : Forces 13 101 16 [3,1,13,0,7,5,11,10,9,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step430170 : Forces 13 101 15 [3,1,13,0,7,5,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step443601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398824 : Forces 13 101 14 [3,1,13,0,7,5,11,10,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step430170
  decide +kernel

theorem step430171 : Forces 13 101 15 [3,1,0,13,7,5,11,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430172 : Forces 13 101 15 [3,1,14,13,7,5,11,10,9,0,6,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step430173 : Forces 13 101 15 [3,1,0,13,7,5,11,10,9,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step398825 : Forces 13 101 14 [3,1,0,13,7,5,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step430171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398826 : Forces 13 101 14 [3,1,0,0,7,5,11,10,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step339601 : Forces 13 101 13 [3,1,0,0,7,5,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step398823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398824⟩, step398825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243739 : Forces 13 101 12 [3,1,0,0,7,5,11,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step339601
  decide +kernel

theorem step243740 : Forces 13 101 12 [3,1,0,0,7,5,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159629 : Forces 13 101 11 [3,1,0,0,7,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step243736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243737⟩, step243738⟩, True.intro⟩, True.intro⟩, step243739⟩, True.intro⟩, True.intro⟩, step243740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243741 : Forces 13 101 12 [3,1,0,0,7,5,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step243742 : Forces 13 101 12 [3,1,11,0,7,5,0,0,9,10,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step243743 : Forces 13 101 12 [3,1,0,11,7,5,0,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step243744 : Forces 13 101 12 [3,1,0,0,7,5,11,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step398827 : Forces 13 101 14 [3,1,0,0,7,5,0,11,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398828 : Forces 13 101 14 [3,1,13,0,7,5,0,11,9,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x3c73982908)] ?_
  decide +kernel

theorem step398829 : Forces 13 101 14 [3,1,0,13,7,5,0,11,9,10,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step398830 : Forces 13 101 14 [3,1,0,0,7,5,13,11,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step339602 : Forces 13 101 13 [3,1,0,0,7,5,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step398827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398828⟩, step398829⟩, True.intro⟩, True.intro⟩, step398830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243745 : Forces 13 101 12 [3,1,0,0,7,5,0,11,9,10,6,2] [] Required := by
  refine advance 4 6 ?_ step339602
  decide +kernel

theorem step159630 : Forces 13 101 11 [3,1,0,0,7,5,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step243741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243742⟩, step243743⟩, True.intro⟩, True.intro⟩, step243744⟩, step243745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95220 : Forces 13 101 10 [3,1,0,0,7,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step159625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159626⟩, step159627⟩, True.intro⟩, True.intro⟩, step159628⟩, step159629⟩, True.intro⟩, step159630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159631 : Forces 13 101 11 [3,1,0,0,7,5,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step159632 : Forces 13 101 11 [3,1,10,0,7,5,0,0,0,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x5534473982908),(1,p 0x1344739c2908)] ?_
  decide +kernel

theorem step159633 : Forces 13 101 11 [3,1,0,10,7,5,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step159634 : Forces 13 101 11 [3,1,0,0,7,5,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step243746 : Forces 13 101 12 [3,1,0,0,7,5,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step243747 : Forces 13 101 12 [3,1,11,0,7,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step398831 : Forces 13 101 14 [3,1,0,11,7,5,0,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step398832 : Forces 13 101 14 [3,1,13,11,7,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398833 : Forces 13 101 14 [3,1,0,11,7,5,13,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step398834 : Forces 13 101 14 [3,1,0,11,7,5,0,10,13,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step339603 : Forces 13 101 13 [3,1,0,11,7,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step398831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398833⟩, True.intro⟩, step398834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243748 : Forces 13 101 12 [3,1,0,11,7,5,0,10,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step339603
  decide +kernel

theorem step243749 : Forces 13 101 12 [3,1,0,0,7,5,11,10,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step398835 : Forces 13 101 14 [3,1,0,0,7,5,0,10,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398836 : Forces 13 101 14 [3,1,13,0,7,5,0,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398837 : Forces 13 101 14 [3,1,0,13,7,5,0,10,11,9,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step398838 : Forces 13 101 14 [3,1,0,0,7,5,13,10,11,9,6,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step339604 : Forces 13 101 13 [3,1,0,0,7,5,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step398835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398836⟩, step398837⟩, True.intro⟩, True.intro⟩, step398838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243750 : Forces 13 101 12 [3,1,0,0,7,5,0,10,11,9,6,2] [] Required := by
  refine advance 4 6 ?_ step339604
  decide +kernel

theorem step159635 : Forces 13 101 11 [3,1,0,0,7,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step243746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243747⟩, step243748⟩, True.intro⟩, True.intro⟩, step243749⟩, True.intro⟩, step243750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243751 : Forces 13 101 12 [3,1,0,0,7,5,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step243752 : Forces 13 101 12 [3,1,11,0,7,5,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step398839 : Forces 13 101 14 [3,1,0,11,7,5,0,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step398840 : Forces 13 101 14 [3,1,13,11,7,5,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398841 : Forces 13 101 14 [3,1,0,11,7,5,13,0,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step398842 : Forces 13 101 14 [3,1,0,11,7,5,0,13,10,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step339605 : Forces 13 101 13 [3,1,0,11,7,5,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step398839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398841⟩, step398842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243753 : Forces 13 101 12 [3,1,0,11,7,5,0,0,10,9,6,2] [] Required := by
  refine advance 4 6 ?_ step339605
  decide +kernel

theorem step243754 : Forces 13 101 12 [3,1,0,0,7,5,11,0,10,9,6,2] [] Required := by
  refine priced 9 [(2,p 0x13210710830d1c318818c2),(1,p 0x10840b1c318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step398843 : Forces 13 101 14 [3,1,0,0,7,5,0,11,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398844 : Forces 13 101 14 [3,1,13,0,7,5,0,11,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398845 : Forces 13 101 14 [3,1,0,13,7,5,0,11,10,9,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step398846 : Forces 13 101 14 [3,1,0,0,7,5,13,11,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step339606 : Forces 13 101 13 [3,1,0,0,7,5,0,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step398843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398844⟩, step398845⟩, True.intro⟩, True.intro⟩, step398846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243755 : Forces 13 101 12 [3,1,0,0,7,5,0,11,10,9,6,2] [] Required := by
  refine advance 4 6 ?_ step339606
  decide +kernel

theorem step159636 : Forces 13 101 11 [3,1,0,0,7,5,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step243751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243752⟩, step243753⟩, True.intro⟩, True.intro⟩, step243754⟩, step243755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95221 : Forces 13 101 10 [3,1,0,0,7,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step159631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159632⟩, step159633⟩, True.intro⟩, True.intro⟩, step159634⟩, step159635⟩, step159636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46418 : Forces 13 101 9 [3,1,0,0,7,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step95215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95216⟩, step95217⟩, True.intro⟩, True.intro⟩, step95218⟩, step95219⟩, step95220⟩, step95221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20342 : Forces 13 101 8 [3,1,0,0,7,5,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46418
  decide +kernel

end Pure13L101
