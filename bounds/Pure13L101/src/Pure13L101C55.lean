import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22788 : Forces 13 101 9 [1,2,0,6,0,0,0,7,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step22789 : Forces 13 101 9 [1,2,8,6,0,0,0,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step101468 : Forces 13 101 11 [1,2,0,6,8,0,0,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step101469 : Forces 13 101 11 [1,2,10,6,8,0,0,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step166678 : Forces 13 101 12 [1,2,0,6,8,10,0,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step166679 : Forces 13 101 12 [1,2,11,6,8,10,0,7,0,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step166680 : Forces 13 101 12 [1,2,0,6,8,10,11,7,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step166681 : Forces 13 101 12 [1,2,0,6,8,10,0,7,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step253783 : Forces 13 101 13 [1,2,0,6,8,10,0,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253784 : Forces 13 101 13 [1,2,12,6,8,10,0,7,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step349510 : Forces 13 101 14 [1,2,0,6,8,10,12,7,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349511 : Forces 13 101 14 [1,2,13,6,8,10,12,7,0,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349512 : Forces 13 101 14 [1,2,0,6,8,10,12,7,13,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step253785 : Forces 13 101 13 [1,2,0,6,8,10,12,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step349510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349513 : Forces 13 101 14 [1,2,0,6,8,10,0,7,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349514 : Forces 13 101 14 [1,2,13,6,8,10,0,7,12,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349515 : Forces 13 101 14 [1,2,0,6,8,10,13,7,12,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step253786 : Forces 13 101 13 [1,2,0,6,8,10,0,7,12,11,4,5] [] Required := by
  refine splitGap ?_ step349513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166682 : Forces 13 101 12 [1,2,0,6,8,10,0,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step253783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253785⟩, True.intro⟩, step253786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101470 : Forces 13 101 11 [1,2,0,6,8,10,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166680⟩, True.intro⟩, step166681⟩, step166682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166683 : Forces 13 101 12 [1,2,0,6,8,0,10,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166684 : Forces 13 101 12 [1,2,11,6,8,0,10,7,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step253787 : Forces 13 101 13 [1,2,0,6,8,11,10,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step253788 : Forces 13 101 13 [1,2,12,6,8,11,10,7,0,0,4,5] [] Required := by
  refine collision 1 5 5 8 28 ?_
  decide +kernel

theorem step253789 : Forces 13 101 13 [1,2,0,6,8,11,10,7,12,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step253790 : Forces 13 101 13 [1,2,0,6,8,11,10,7,0,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step166685 : Forces 13 101 12 [1,2,0,6,8,11,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step253787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253789⟩, step253790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166686 : Forces 13 101 12 [1,2,0,6,8,0,10,7,11,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step253791 : Forces 13 101 13 [1,2,0,6,8,0,10,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253792 : Forces 13 101 13 [1,2,12,6,8,0,10,7,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253793 : Forces 13 101 13 [1,2,0,6,8,12,10,7,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step253794 : Forces 13 101 13 [1,2,0,6,8,0,10,7,12,11,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step166687 : Forces 13 101 12 [1,2,0,6,8,0,10,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step253791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253792⟩, True.intro⟩, True.intro⟩, step253793⟩, True.intro⟩, True.intro⟩, step253794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101471 : Forces 13 101 11 [1,2,0,6,8,0,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166684⟩, True.intro⟩, True.intro⟩, step166685⟩, True.intro⟩, True.intro⟩, step166686⟩, step166687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101472 : Forces 13 101 11 [1,2,0,6,8,0,0,7,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step101473 : Forces 13 101 11 [1,2,0,6,8,0,0,7,0,10,4,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step51243 : Forces 13 101 10 [1,2,0,6,8,0,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101469⟩, True.intro⟩, True.intro⟩, step101470⟩, step101471⟩, True.intro⟩, step101472⟩, step101473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22790 : Forces 13 101 9 [1,2,0,6,8,0,0,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51243
  decide +kernel

theorem step101474 : Forces 13 101 11 [1,2,0,6,0,8,0,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101475 : Forces 13 101 11 [1,2,10,6,0,8,0,7,0,0,4,5] [] Required := by
  refine priced 10000 [(256,p 0x1964c4a0992730f1ca40c51862883142),(770,p 0x32c92941320e61e3148),(1025,p 0x3299294111ce61a2948),(770,p 0x4a52)] ?_
  decide +kernel

theorem step166688 : Forces 13 101 12 [1,2,0,6,10,8,0,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step166689 : Forces 13 101 12 [1,2,11,6,10,8,0,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step166690 : Forces 13 101 12 [1,2,0,6,10,8,11,7,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step166691 : Forces 13 101 12 [1,2,0,6,10,8,0,7,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step253795 : Forces 13 101 13 [1,2,0,6,10,8,0,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253796 : Forces 13 101 13 [1,2,12,6,10,8,0,7,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253797 : Forces 13 101 13 [1,2,0,6,10,8,12,7,0,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step349516 : Forces 13 101 14 [1,2,0,6,10,8,0,7,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349517 : Forces 13 101 14 [1,2,13,6,10,8,0,7,12,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349518 : Forces 13 101 14 [1,2,0,6,10,8,13,7,12,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step253798 : Forces 13 101 13 [1,2,0,6,10,8,0,7,12,11,4,5] [] Required := by
  refine splitGap ?_ step349516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166692 : Forces 13 101 12 [1,2,0,6,10,8,0,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step253795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253797⟩, True.intro⟩, step253798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101476 : Forces 13 101 11 [1,2,0,6,10,8,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166690⟩, True.intro⟩, step166691⟩, step166692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166693 : Forces 13 101 12 [1,2,0,6,0,8,10,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166694 : Forces 13 101 12 [1,2,11,6,0,8,10,7,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step166695 : Forces 13 101 12 [1,2,0,6,11,8,10,7,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step166696 : Forces 13 101 12 [1,2,0,6,0,8,10,7,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step253799 : Forces 13 101 13 [1,2,0,6,0,8,10,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253800 : Forces 13 101 13 [1,2,12,6,0,8,10,7,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253801 : Forces 13 101 13 [1,2,0,6,12,8,10,7,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step349519 : Forces 13 101 14 [1,2,0,6,0,8,10,7,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step349520 : Forces 13 101 14 [1,2,13,6,0,8,10,7,12,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349521 : Forces 13 101 14 [1,2,0,6,13,8,10,7,12,11,4,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step253802 : Forces 13 101 13 [1,2,0,6,0,8,10,7,12,11,4,5] [] Required := by
  refine splitGap ?_ step349519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349520⟩, True.intro⟩, step349521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166697 : Forces 13 101 12 [1,2,0,6,0,8,10,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step253799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253800⟩, True.intro⟩, step253801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101477 : Forces 13 101 11 [1,2,0,6,0,8,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166694⟩, True.intro⟩, step166695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166696⟩, step166697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166698 : Forces 13 101 12 [1,2,0,6,0,8,0,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166699 : Forces 13 101 12 [1,2,11,6,0,8,0,7,10,0,4,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step166700 : Forces 13 101 12 [1,2,0,6,11,8,0,7,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step253803 : Forces 13 101 13 [1,2,0,6,0,8,11,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253804 : Forces 13 101 13 [1,2,12,6,0,8,11,7,10,0,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step253805 : Forces 13 101 13 [1,2,0,6,12,8,11,7,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step253806 : Forces 13 101 13 [1,2,0,6,0,8,11,7,10,12,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step166701 : Forces 13 101 12 [1,2,0,6,0,8,11,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step253803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253804⟩, True.intro⟩, step253805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166702 : Forces 13 101 12 [1,2,0,6,0,8,0,7,10,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101478 : Forces 13 101 11 [1,2,0,6,0,8,0,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step166698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166699⟩, True.intro⟩, step166700⟩, True.intro⟩, step166701⟩, True.intro⟩, True.intro⟩, step166702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166703 : Forces 13 101 12 [1,2,0,6,0,8,0,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166704 : Forces 13 101 12 [1,2,11,6,0,8,0,7,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step166705 : Forces 13 101 12 [1,2,0,6,11,8,0,7,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step166706 : Forces 13 101 12 [1,2,0,6,0,8,11,7,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step166707 : Forces 13 101 12 [1,2,0,6,0,8,0,7,11,10,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101479 : Forces 13 101 11 [1,2,0,6,0,8,0,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step166703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166704⟩, True.intro⟩, step166705⟩, True.intro⟩, step166706⟩, True.intro⟩, step166707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51244 : Forces 13 101 10 [1,2,0,6,0,8,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101475⟩, True.intro⟩, step101476⟩, True.intro⟩, step101477⟩, True.intro⟩, step101478⟩, step101479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22791 : Forces 13 101 9 [1,2,0,6,0,8,0,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51244
  decide +kernel

theorem step101480 : Forces 13 101 11 [1,2,0,6,0,0,8,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step101481 : Forces 13 101 11 [1,2,10,6,0,0,8,7,0,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step166708 : Forces 13 101 12 [1,2,0,6,10,0,8,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166709 : Forces 13 101 12 [1,2,11,6,10,0,8,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step253807 : Forces 13 101 13 [1,2,0,6,10,11,8,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step253808 : Forces 13 101 13 [1,2,12,6,10,11,8,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step253809 : Forces 13 101 13 [1,2,0,6,10,11,8,7,12,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step253810 : Forces 13 101 13 [1,2,0,6,10,11,8,7,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step166710 : Forces 13 101 12 [1,2,0,6,10,11,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step253807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253809⟩, step253810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253811 : Forces 13 101 13 [1,2,0,6,10,0,8,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step253812 : Forces 13 101 13 [1,2,12,6,10,0,8,7,11,0,4,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step253813 : Forces 13 101 13 [1,2,0,6,10,12,8,7,11,0,4,5] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e2c518828c2),(555,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step253814 : Forces 13 101 13 [1,2,0,6,10,0,8,7,11,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166711 : Forces 13 101 12 [1,2,0,6,10,0,8,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step253811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253812⟩, True.intro⟩, True.intro⟩, step253813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166712 : Forces 13 101 12 [1,2,0,6,10,0,8,7,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101482 : Forces 13 101 11 [1,2,0,6,10,0,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166709⟩, True.intro⟩, True.intro⟩, step166710⟩, True.intro⟩, True.intro⟩, step166711⟩, step166712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166713 : Forces 13 101 12 [1,2,0,6,0,10,8,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166714 : Forces 13 101 12 [1,2,11,6,0,10,8,7,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(1667,p 0x94a4314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step253815 : Forces 13 101 13 [1,2,0,6,11,10,8,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step253816 : Forces 13 101 13 [1,2,12,6,11,10,8,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step253817 : Forces 13 101 13 [1,2,0,6,11,10,8,7,12,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step253818 : Forces 13 101 13 [1,2,0,6,11,10,8,7,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step166715 : Forces 13 101 12 [1,2,0,6,11,10,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step253815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253817⟩, step253818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166716 : Forces 13 101 12 [1,2,0,6,0,10,8,7,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step166717 : Forces 13 101 12 [1,2,0,6,0,10,8,7,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101483 : Forces 13 101 11 [1,2,0,6,0,10,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166714⟩, True.intro⟩, step166715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166716⟩, step166717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166718 : Forces 13 101 12 [1,2,0,6,0,0,8,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step166719 : Forces 13 101 12 [1,2,11,6,0,0,8,7,10,0,4,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step166720 : Forces 13 101 12 [1,2,0,6,11,0,8,7,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step253819 : Forces 13 101 13 [1,2,0,6,0,11,8,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253820 : Forces 13 101 13 [1,2,12,6,0,11,8,7,10,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step349522 : Forces 13 101 14 [1,2,0,6,12,11,8,7,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349523 : Forces 13 101 14 [1,2,13,6,12,11,8,7,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step349524 : Forces 13 101 14 [1,2,0,6,12,11,8,7,10,13,4,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step253821 : Forces 13 101 13 [1,2,0,6,12,11,8,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step349522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253822 : Forces 13 101 13 [1,2,0,6,0,11,8,7,10,12,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step166721 : Forces 13 101 12 [1,2,0,6,0,11,8,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step253819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253820⟩, True.intro⟩, step253821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166722 : Forces 13 101 12 [1,2,0,6,0,0,8,7,10,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101484 : Forces 13 101 11 [1,2,0,6,0,0,8,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step166718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166719⟩, True.intro⟩, step166720⟩, step166721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166723 : Forces 13 101 12 [1,2,0,6,0,0,8,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step166724 : Forces 13 101 12 [1,2,11,6,0,0,8,7,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step253823 : Forces 13 101 13 [1,2,0,6,11,0,8,7,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253824 : Forces 13 101 13 [1,2,12,6,11,0,8,7,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step349525 : Forces 13 101 14 [1,2,0,6,11,12,8,7,0,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349526 : Forces 13 101 14 [1,2,13,6,11,12,8,7,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step349527 : Forces 13 101 14 [1,2,0,6,11,12,8,7,13,10,4,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step253825 : Forces 13 101 13 [1,2,0,6,11,12,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step349525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253826 : Forces 13 101 13 [1,2,0,6,11,0,8,7,12,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step166725 : Forces 13 101 12 [1,2,0,6,11,0,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step253823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253824⟩, True.intro⟩, True.intro⟩, step253825⟩, True.intro⟩, True.intro⟩, step253826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166726 : Forces 13 101 12 [1,2,0,6,0,11,8,7,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step166727 : Forces 13 101 12 [1,2,0,6,0,0,8,7,11,10,4,5] [] Required := by
  refine priced 49 [(3,p 0x9a2414834518828c2),(1,p 0x89a31482c418820c2),(2,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step101485 : Forces 13 101 11 [1,2,0,6,0,0,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step166723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166724⟩, True.intro⟩, step166725⟩, step166726⟩, True.intro⟩, True.intro⟩, step166727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51245 : Forces 13 101 10 [1,2,0,6,0,0,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101481⟩, True.intro⟩, step101482⟩, step101483⟩, True.intro⟩, True.intro⟩, step101484⟩, step101485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22792 : Forces 13 101 9 [1,2,0,6,0,0,8,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51245
  decide +kernel

theorem step101486 : Forces 13 101 11 [1,2,0,6,0,0,0,7,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step101487 : Forces 13 101 11 [1,2,10,6,0,0,0,7,8,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step101488 : Forces 13 101 11 [1,2,0,6,10,0,0,7,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step166728 : Forces 13 101 12 [1,2,0,6,0,10,0,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166729 : Forces 13 101 12 [1,2,11,6,0,10,0,7,8,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step166730 : Forces 13 101 12 [1,2,0,6,11,10,0,7,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step253827 : Forces 13 101 13 [1,2,0,6,0,10,11,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253828 : Forces 13 101 13 [1,2,12,6,0,10,11,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step253829 : Forces 13 101 13 [1,2,0,6,12,10,11,7,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step253830 : Forces 13 101 13 [1,2,0,6,0,10,11,7,8,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step166731 : Forces 13 101 12 [1,2,0,6,0,10,11,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step253827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253828⟩, True.intro⟩, step253829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166732 : Forces 13 101 12 [1,2,0,6,0,10,0,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101489 : Forces 13 101 11 [1,2,0,6,0,10,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step166728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166729⟩, True.intro⟩, step166730⟩, True.intro⟩, step166731⟩, True.intro⟩, True.intro⟩, step166732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166733 : Forces 13 101 12 [1,2,0,6,0,0,10,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step166734 : Forces 13 101 12 [1,2,11,6,0,0,10,7,8,0,4,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step166735 : Forces 13 101 12 [1,2,0,6,11,0,10,7,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step253831 : Forces 13 101 13 [1,2,0,6,0,11,10,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253832 : Forces 13 101 13 [1,2,12,6,0,11,10,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step349528 : Forces 13 101 14 [1,2,0,6,12,11,10,7,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349529 : Forces 13 101 14 [1,2,13,6,12,11,10,7,8,0,4,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step349530 : Forces 13 101 14 [1,2,0,6,12,11,10,7,8,13,4,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step253833 : Forces 13 101 13 [1,2,0,6,12,11,10,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step349528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253834 : Forces 13 101 13 [1,2,0,6,0,11,10,7,8,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step166736 : Forces 13 101 12 [1,2,0,6,0,11,10,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step253831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253832⟩, True.intro⟩, step253833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166737 : Forces 13 101 12 [1,2,0,6,0,0,10,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101490 : Forces 13 101 11 [1,2,0,6,0,0,10,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step166733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166734⟩, True.intro⟩, step166735⟩, step166736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101491 : Forces 13 101 11 [1,2,0,6,0,0,0,7,8,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step51246 : Forces 13 101 10 [1,2,0,6,0,0,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step101486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101487⟩, True.intro⟩, step101488⟩, step101489⟩, step101490⟩, True.intro⟩, True.intro⟩, step101491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22793 : Forces 13 101 9 [1,2,0,6,0,0,0,7,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51246
  decide +kernel

theorem step101492 : Forces 13 101 11 [1,2,0,6,0,0,0,7,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step101493 : Forces 13 101 11 [1,2,10,6,0,0,0,7,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step166738 : Forces 13 101 12 [1,2,0,6,10,0,0,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step166739 : Forces 13 101 12 [1,2,11,6,10,0,0,7,0,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step349531 : Forces 13 101 14 [1,2,0,6,10,11,0,7,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349532 : Forces 13 101 14 [1,2,13,6,10,11,0,7,0,8,4,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step404162 : Forces 13 101 15 [1,2,0,6,10,11,13,7,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404163 : Forces 13 101 15 [1,2,14,6,10,11,13,7,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404164 : Forces 13 101 15 [1,2,0,6,10,11,13,7,14,8,4,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step349533 : Forces 13 101 14 [1,2,0,6,10,11,13,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step404162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349534 : Forces 13 101 14 [1,2,0,6,10,11,0,7,13,8,4,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step253835 : Forces 13 101 13 [1,2,0,6,10,11,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step349531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349533⟩, True.intro⟩, step349534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166740 : Forces 13 101 12 [1,2,0,6,10,11,0,7,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step253835
  decide +kernel

theorem step349535 : Forces 13 101 14 [1,2,0,6,10,0,11,7,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349536 : Forces 13 101 14 [1,2,13,6,10,0,11,7,0,8,4,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step404165 : Forces 13 101 15 [1,2,0,6,10,13,11,7,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404166 : Forces 13 101 15 [1,2,14,6,10,13,11,7,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404167 : Forces 13 101 15 [1,2,0,6,10,13,11,7,14,8,4,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step349537 : Forces 13 101 14 [1,2,0,6,10,13,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step404165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349538 : Forces 13 101 14 [1,2,0,6,10,0,11,7,13,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step253836 : Forces 13 101 13 [1,2,0,6,10,0,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step349535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349536⟩, True.intro⟩, True.intro⟩, step349537⟩, True.intro⟩, True.intro⟩, step349538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166741 : Forces 13 101 12 [1,2,0,6,10,0,11,7,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step253836
  decide +kernel

theorem step166742 : Forces 13 101 12 [1,2,0,6,10,0,0,7,11,8,4,5] [] Required := by
  refine priced 10003 [(526,p 0x15447314398834518828c2),(527,p 0x1344731439882c518828c2),(2105,p 0x1e318c)] ?_
  decide +kernel

theorem step101494 : Forces 13 101 11 [1,2,0,6,10,0,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step166738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166739⟩, True.intro⟩, True.intro⟩, step166740⟩, step166741⟩, True.intro⟩, step166742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166743 : Forces 13 101 12 [1,2,0,6,0,10,0,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166744 : Forces 13 101 12 [1,2,11,6,0,10,0,7,0,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step166745 : Forces 13 101 12 [1,2,0,6,11,10,0,7,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step349539 : Forces 13 101 14 [1,2,0,6,0,10,11,7,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349540 : Forces 13 101 14 [1,2,13,6,0,10,11,7,0,8,4,5] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step404168 : Forces 13 101 15 [1,2,0,6,13,10,11,7,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404169 : Forces 13 101 15 [1,2,14,6,13,10,11,7,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404170 : Forces 13 101 15 [1,2,0,6,13,10,11,7,14,8,4,5] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step349541 : Forces 13 101 14 [1,2,0,6,13,10,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step404168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349542 : Forces 13 101 14 [1,2,0,6,0,10,11,7,13,8,4,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step253837 : Forces 13 101 13 [1,2,0,6,0,10,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step349539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349540⟩, True.intro⟩, step349541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166746 : Forces 13 101 12 [1,2,0,6,0,10,11,7,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step253837
  decide +kernel

theorem step166747 : Forces 13 101 12 [1,2,0,6,0,10,0,7,11,8,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101495 : Forces 13 101 11 [1,2,0,6,0,10,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step166743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166744⟩, True.intro⟩, step166745⟩, True.intro⟩, step166746⟩, True.intro⟩, step166747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101496 : Forces 13 101 11 [1,2,0,6,0,0,10,7,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step101497 : Forces 13 101 11 [1,2,0,6,0,0,0,7,10,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step51247 : Forces 13 101 10 [1,2,0,6,0,0,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step101492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101493⟩, True.intro⟩, step101494⟩, step101495⟩, step101496⟩, True.intro⟩, step101497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22794 : Forces 13 101 9 [1,2,0,6,0,0,0,7,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51247
  decide +kernel

theorem step10626 : Forces 13 101 8 [1,2,0,6,0,0,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step22788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22789⟩, True.intro⟩, step22790⟩, step22791⟩, step22792⟩, True.intro⟩, step22793⟩, step22794⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
