import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step69401 : Forces 13 101 10 [1,3,0,0,0,5,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69402 : Forces 13 101 10 [1,3,9,0,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step126464 : Forces 13 101 11 [1,3,0,9,0,5,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126465 : Forces 13 101 11 [1,3,10,9,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step126466 : Forces 13 101 11 [1,3,0,9,10,5,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step126467 : Forces 13 101 11 [1,3,0,9,0,5,10,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step200690 : Forces 13 101 12 [1,3,0,9,0,5,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200691 : Forces 13 101 12 [1,3,11,9,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step290850 : Forces 13 101 13 [1,3,0,9,11,5,0,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290851 : Forces 13 101 13 [1,3,12,9,11,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414573 : Forces 13 101 15 [1,3,0,9,11,5,12,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414574 : Forces 13 101 15 [1,3,14,9,11,5,12,10,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step414575 : Forces 13 101 15 [1,3,0,9,11,5,12,10,14,7,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step370019 : Forces 13 101 14 [1,3,0,9,11,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step414573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290852 : Forces 13 101 13 [1,3,0,9,11,5,12,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step370019
  decide +kernel

theorem step290853 : Forces 13 101 13 [1,3,0,9,11,5,0,10,12,7,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step200692 : Forces 13 101 12 [1,3,0,9,11,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step290850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290852⟩, True.intro⟩, step290853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290854 : Forces 13 101 13 [1,3,0,9,0,5,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290855 : Forces 13 101 13 [1,3,12,9,0,5,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290856 : Forces 13 101 13 [1,3,0,9,12,5,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step414576 : Forces 13 101 15 [1,3,0,9,0,5,11,10,12,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414577 : Forces 13 101 15 [1,3,14,9,0,5,11,10,12,7,6,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step414578 : Forces 13 101 15 [1,3,0,9,14,5,11,10,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step370020 : Forces 13 101 14 [1,3,0,9,0,5,11,10,12,7,6,2] [] Required := by
  refine splitGap ?_ step414576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414577⟩, True.intro⟩, step414578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290857 : Forces 13 101 13 [1,3,0,9,0,5,11,10,12,7,6,2] [] Required := by
  refine advance 9 11 ?_ step370020
  decide +kernel

theorem step200693 : Forces 13 101 12 [1,3,0,9,0,5,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step290854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290855⟩, True.intro⟩, step290856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290858 : Forces 13 101 13 [1,3,0,9,0,5,0,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290859 : Forces 13 101 13 [1,3,12,9,0,5,0,10,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290860 : Forces 13 101 13 [1,3,0,9,12,5,0,10,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step414579 : Forces 13 101 15 [1,3,0,9,0,5,12,10,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414580 : Forces 13 101 15 [1,3,14,9,0,5,12,10,11,7,6,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step414581 : Forces 13 101 15 [1,3,0,9,14,5,12,10,11,7,6,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step370021 : Forces 13 101 14 [1,3,0,9,0,5,12,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step414579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414580⟩, True.intro⟩, step414581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290861 : Forces 13 101 13 [1,3,0,9,0,5,12,10,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step370021
  decide +kernel

theorem step200694 : Forces 13 101 12 [1,3,0,9,0,5,0,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step290858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290859⟩, True.intro⟩, step290860⟩, True.intro⟩, step290861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126468 : Forces 13 101 11 [1,3,0,9,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step200690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200691⟩, True.intro⟩, step200692⟩, True.intro⟩, step200693⟩, True.intro⟩, step200694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200695 : Forces 13 101 12 [1,3,0,9,0,5,0,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200696 : Forces 13 101 12 [1,3,11,9,0,5,0,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step200697 : Forces 13 101 12 [1,3,0,9,11,5,0,0,10,7,6,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step290862 : Forces 13 101 13 [1,3,0,9,0,5,11,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290863 : Forces 13 101 13 [1,3,12,9,0,5,11,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290864 : Forces 13 101 13 [1,3,0,9,12,5,11,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step290865 : Forces 13 101 13 [1,3,0,9,0,5,11,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step200698 : Forces 13 101 12 [1,3,0,9,0,5,11,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step290862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290863⟩, True.intro⟩, step290864⟩, True.intro⟩, True.intro⟩, step290865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290866 : Forces 13 101 13 [1,3,0,9,0,5,0,11,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290867 : Forces 13 101 13 [1,3,12,9,0,5,0,11,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290868 : Forces 13 101 13 [1,3,0,9,12,5,0,11,10,7,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step290869 : Forces 13 101 13 [1,3,0,9,0,5,12,11,10,7,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step200699 : Forces 13 101 12 [1,3,0,9,0,5,0,11,10,7,6,2] [] Required := by
  refine splitGap ?_ step290866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290867⟩, True.intro⟩, step290868⟩, True.intro⟩, step290869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126469 : Forces 13 101 11 [1,3,0,9,0,5,0,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step200695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200696⟩, True.intro⟩, step200697⟩, True.intro⟩, step200698⟩, step200699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69403 : Forces 13 101 10 [1,3,0,9,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step126464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126465⟩, True.intro⟩, step126466⟩, True.intro⟩, step126467⟩, step126468⟩, step126469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126470 : Forces 13 101 11 [1,3,0,0,9,5,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step126471 : Forces 13 101 11 [1,3,10,0,9,5,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step200700 : Forces 13 101 12 [1,3,0,10,9,5,0,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step200701 : Forces 13 101 12 [1,3,11,10,9,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step200702 : Forces 13 101 12 [1,3,0,10,9,5,11,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2642101c318818c2),(6667,p 0x264210)] ?_
  decide +kernel

theorem step290870 : Forces 13 101 13 [1,3,0,10,9,5,0,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290871 : Forces 13 101 13 [1,3,12,10,9,5,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445977 : Forces 13 101 17 [1,3,0,10,9,5,12,11,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445978 : Forces 13 101 17 [1,3,16,10,9,5,12,11,0,7,6,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step445979 : Forces 13 101 17 [1,3,0,10,9,5,12,11,16,7,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step436570 : Forces 13 101 16 [1,3,0,10,9,5,12,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step445977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414582 : Forces 13 101 15 [1,3,0,10,9,5,12,11,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436570
  decide +kernel

theorem step370022 : Forces 13 101 14 [1,3,0,10,9,5,12,11,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step414582
  decide +kernel

theorem step290872 : Forces 13 101 13 [1,3,0,10,9,5,12,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step370022
  decide +kernel

theorem step290873 : Forces 13 101 13 [1,3,0,10,9,5,0,11,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step200703 : Forces 13 101 12 [1,3,0,10,9,5,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step290870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290872⟩, True.intro⟩, step290873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200704 : Forces 13 101 12 [1,3,0,10,9,5,0,0,11,7,6,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step126472 : Forces 13 101 11 [1,3,0,10,9,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step200700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200702⟩, step200703⟩, step200704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126473 : Forces 13 101 11 [1,3,0,0,9,5,10,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step200705 : Forces 13 101 12 [1,3,0,0,9,5,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step200706 : Forces 13 101 12 [1,3,11,0,9,5,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step290874 : Forces 13 101 13 [1,3,0,11,9,5,0,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290875 : Forces 13 101 13 [1,3,12,11,9,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445980 : Forces 13 101 17 [1,3,0,11,9,5,12,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445981 : Forces 13 101 17 [1,3,16,11,9,5,12,10,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step445982 : Forces 13 101 17 [1,3,0,11,9,5,12,10,16,7,6,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step436571 : Forces 13 101 16 [1,3,0,11,9,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step445980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414583 : Forces 13 101 15 [1,3,0,11,9,5,12,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436571
  decide +kernel

theorem step370023 : Forces 13 101 14 [1,3,0,11,9,5,12,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step414583
  decide +kernel

theorem step290876 : Forces 13 101 13 [1,3,0,11,9,5,12,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step370023
  decide +kernel

theorem step290877 : Forces 13 101 13 [1,3,0,11,9,5,0,10,12,7,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step200707 : Forces 13 101 12 [1,3,0,11,9,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step290874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290876⟩, True.intro⟩, step290877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200708 : Forces 13 101 12 [1,3,0,0,9,5,11,10,0,7,6,2] [] Required := by
  refine priced 2 [(2,p 0x25291218c6)] ?_
  decide +kernel

theorem step290878 : Forces 13 101 13 [1,3,0,0,9,5,0,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step290879 : Forces 13 101 13 [1,3,12,0,9,5,0,10,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290880 : Forces 13 101 13 [1,3,0,12,9,5,0,10,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step290881 : Forces 13 101 13 [1,3,0,0,9,5,12,10,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step200709 : Forces 13 101 12 [1,3,0,0,9,5,0,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step290878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290879⟩, step290880⟩, True.intro⟩, True.intro⟩, step290881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126474 : Forces 13 101 11 [1,3,0,0,9,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step200705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200706⟩, step200707⟩, True.intro⟩, True.intro⟩, step200708⟩, True.intro⟩, step200709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200710 : Forces 13 101 12 [1,3,0,0,9,5,0,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step200711 : Forces 13 101 12 [1,3,11,0,9,5,0,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step200712 : Forces 13 101 12 [1,3,0,11,9,5,0,0,10,7,6,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step200713 : Forces 13 101 12 [1,3,0,0,9,5,11,0,10,7,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step290882 : Forces 13 101 13 [1,3,0,0,9,5,0,11,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step290883 : Forces 13 101 13 [1,3,12,0,9,5,0,11,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290884 : Forces 13 101 13 [1,3,0,12,9,5,0,11,10,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step290885 : Forces 13 101 13 [1,3,0,0,9,5,12,11,10,7,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step200714 : Forces 13 101 12 [1,3,0,0,9,5,0,11,10,7,6,2] [] Required := by
  refine splitGap ?_ step290882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290883⟩, step290884⟩, True.intro⟩, True.intro⟩, step290885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126475 : Forces 13 101 11 [1,3,0,0,9,5,0,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step200710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200711⟩, step200712⟩, True.intro⟩, True.intro⟩, step200713⟩, step200714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69404 : Forces 13 101 10 [1,3,0,0,9,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step126470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126471⟩, step126472⟩, True.intro⟩, True.intro⟩, step126473⟩, step126474⟩, step126475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126476 : Forces 13 101 11 [1,3,0,0,0,5,9,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step126477 : Forces 13 101 11 [1,3,10,0,0,5,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step200715 : Forces 13 101 12 [1,3,0,10,0,5,9,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step200716 : Forces 13 101 12 [1,3,11,10,0,5,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step200717 : Forces 13 101 12 [1,3,0,10,11,5,9,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step290886 : Forces 13 101 13 [1,3,0,10,0,5,9,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290887 : Forces 13 101 13 [1,3,12,10,0,5,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445983 : Forces 13 101 17 [1,3,0,10,12,5,9,11,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445984 : Forces 13 101 17 [1,3,16,10,12,5,9,11,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step445985 : Forces 13 101 17 [1,3,0,10,12,5,9,11,16,7,6,2] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step436572 : Forces 13 101 16 [1,3,0,10,12,5,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step445983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414584 : Forces 13 101 15 [1,3,0,10,12,5,9,11,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436572
  decide +kernel

theorem step370024 : Forces 13 101 14 [1,3,0,10,12,5,9,11,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step414584
  decide +kernel

theorem step290888 : Forces 13 101 13 [1,3,0,10,12,5,9,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step370024
  decide +kernel

theorem step290889 : Forces 13 101 13 [1,3,0,10,0,5,9,11,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step200718 : Forces 13 101 12 [1,3,0,10,0,5,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step290886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290887⟩, True.intro⟩, step290888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290890 : Forces 13 101 13 [1,3,0,10,0,5,9,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290891 : Forces 13 101 13 [1,3,12,10,0,5,9,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290892 : Forces 13 101 13 [1,3,0,10,12,5,9,0,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step290893 : Forces 13 101 13 [1,3,0,10,0,5,9,12,11,7,6,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step200719 : Forces 13 101 12 [1,3,0,10,0,5,9,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step290890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290891⟩, True.intro⟩, step290892⟩, True.intro⟩, True.intro⟩, step290893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126478 : Forces 13 101 11 [1,3,0,10,0,5,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step200715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200716⟩, True.intro⟩, step200717⟩, True.intro⟩, True.intro⟩, step200718⟩, step200719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126479 : Forces 13 101 11 [1,3,0,0,10,5,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step200720 : Forces 13 101 12 [1,3,0,0,0,5,9,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step200721 : Forces 13 101 12 [1,3,11,0,0,5,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step290894 : Forces 13 101 13 [1,3,0,11,0,5,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290895 : Forces 13 101 13 [1,3,12,11,0,5,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445986 : Forces 13 101 17 [1,3,0,11,12,5,9,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445987 : Forces 13 101 17 [1,3,16,11,12,5,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step445988 : Forces 13 101 17 [1,3,0,11,12,5,9,10,16,7,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step436573 : Forces 13 101 16 [1,3,0,11,12,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step445986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414585 : Forces 13 101 15 [1,3,0,11,12,5,9,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436573
  decide +kernel

theorem step370025 : Forces 13 101 14 [1,3,0,11,12,5,9,10,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step414585
  decide +kernel

theorem step290896 : Forces 13 101 13 [1,3,0,11,12,5,9,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step370025
  decide +kernel

theorem step290897 : Forces 13 101 13 [1,3,0,11,0,5,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step200722 : Forces 13 101 12 [1,3,0,11,0,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step290894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290895⟩, True.intro⟩, step290896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200723 : Forces 13 101 12 [1,3,0,0,11,5,9,10,0,7,6,2] [] Required := by
  refine priced 2 [(2,p 0x25291218c6)] ?_
  decide +kernel

theorem step200724 : Forces 13 101 12 [1,3,0,0,0,5,9,10,11,7,6,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step126480 : Forces 13 101 11 [1,3,0,0,0,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step200720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200721⟩, step200722⟩, step200723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200725 : Forces 13 101 12 [1,3,0,0,0,5,9,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step200726 : Forces 13 101 12 [1,3,11,0,0,5,9,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step290898 : Forces 13 101 13 [1,3,0,11,0,5,9,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290899 : Forces 13 101 13 [1,3,12,11,0,5,9,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290900 : Forces 13 101 13 [1,3,0,11,12,5,9,0,10,7,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step445989 : Forces 13 101 17 [1,3,0,11,0,5,9,12,10,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step445990 : Forces 13 101 17 [1,3,16,11,0,5,9,12,10,7,6,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step445991 : Forces 13 101 17 [1,3,0,11,16,5,9,12,10,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step436574 : Forces 13 101 16 [1,3,0,11,0,5,9,12,10,7,6,2] [] Required := by
  refine splitGap ?_ step445989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445990⟩, True.intro⟩, step445991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414586 : Forces 13 101 15 [1,3,0,11,0,5,9,12,10,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436574
  decide +kernel

theorem step370026 : Forces 13 101 14 [1,3,0,11,0,5,9,12,10,7,6,2] [] Required := by
  refine advance 5 7 ?_ step414586
  decide +kernel

theorem step290901 : Forces 13 101 13 [1,3,0,11,0,5,9,12,10,7,6,2] [] Required := by
  refine advance 9 11 ?_ step370026
  decide +kernel

theorem step200727 : Forces 13 101 12 [1,3,0,11,0,5,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step290898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290899⟩, True.intro⟩, step290900⟩, True.intro⟩, True.intro⟩, step290901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200728 : Forces 13 101 12 [1,3,0,0,11,5,9,0,10,7,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step200729 : Forces 13 101 12 [1,3,0,0,0,5,9,11,10,7,6,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step126481 : Forces 13 101 11 [1,3,0,0,0,5,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step200725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200726⟩, step200727⟩, step200728⟩, True.intro⟩, True.intro⟩, step200729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69405 : Forces 13 101 10 [1,3,0,0,0,5,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step126476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126477⟩, step126478⟩, step126479⟩, True.intro⟩, True.intro⟩, step126480⟩, step126481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126482 : Forces 13 101 11 [1,3,0,0,0,5,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step126483 : Forces 13 101 11 [1,3,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step200730 : Forces 13 101 12 [1,3,0,10,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200731 : Forces 13 101 12 [1,3,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step290902 : Forces 13 101 13 [1,3,0,10,11,5,0,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290903 : Forces 13 101 13 [1,3,12,10,11,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290904 : Forces 13 101 13 [1,3,0,10,11,5,12,9,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step290905 : Forces 13 101 13 [1,3,0,10,11,5,0,9,12,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step200732 : Forces 13 101 12 [1,3,0,10,11,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step290902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290904⟩, True.intro⟩, step290905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290906 : Forces 13 101 13 [1,3,0,10,0,5,11,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290907 : Forces 13 101 13 [1,3,12,10,0,5,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414587 : Forces 13 101 15 [1,3,0,10,12,5,11,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414588 : Forces 13 101 15 [1,3,14,10,12,5,11,9,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step414589 : Forces 13 101 15 [1,3,0,10,12,5,11,9,14,7,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step370027 : Forces 13 101 14 [1,3,0,10,12,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step414587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290908 : Forces 13 101 13 [1,3,0,10,12,5,11,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step370027
  decide +kernel

theorem step290909 : Forces 13 101 13 [1,3,0,10,0,5,11,9,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step200733 : Forces 13 101 12 [1,3,0,10,0,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step290906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290907⟩, True.intro⟩, step290908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290910 : Forces 13 101 13 [1,3,0,10,0,5,0,9,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290911 : Forces 13 101 13 [1,3,12,10,0,5,0,9,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290912 : Forces 13 101 13 [1,3,0,10,12,5,0,9,11,7,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step290913 : Forces 13 101 13 [1,3,0,10,0,5,12,9,11,7,6,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step200734 : Forces 13 101 12 [1,3,0,10,0,5,0,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step290910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290911⟩, True.intro⟩, step290912⟩, True.intro⟩, step290913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126484 : Forces 13 101 11 [1,3,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step200730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200731⟩, True.intro⟩, step200732⟩, True.intro⟩, step200733⟩, True.intro⟩, step200734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126485 : Forces 13 101 11 [1,3,0,0,10,5,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step126486 : Forces 13 101 11 [1,3,0,0,0,5,10,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step200735 : Forces 13 101 12 [1,3,0,0,0,5,0,9,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step200736 : Forces 13 101 12 [1,3,11,0,0,5,0,9,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step200737 : Forces 13 101 12 [1,3,0,11,0,5,0,9,10,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step290914 : Forces 13 101 13 [1,3,0,0,11,5,0,9,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step290915 : Forces 13 101 13 [1,3,12,0,11,5,0,9,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290916 : Forces 13 101 13 [1,3,0,12,11,5,0,9,10,7,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step290917 : Forces 13 101 13 [1,3,0,0,11,5,12,9,10,7,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step200738 : Forces 13 101 12 [1,3,0,0,11,5,0,9,10,7,6,2] [] Required := by
  refine splitGap ?_ step290914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290915⟩, step290916⟩, True.intro⟩, True.intro⟩, step290917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200739 : Forces 13 101 12 [1,3,0,0,0,5,11,9,10,7,6,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step126487 : Forces 13 101 11 [1,3,0,0,0,5,0,9,10,7,6,2] [] Required := by
  refine splitGap ?_ step200735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200736⟩, step200737⟩, step200738⟩, True.intro⟩, step200739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69406 : Forces 13 101 10 [1,3,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step126482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126483⟩, step126484⟩, step126485⟩, True.intro⟩, step126486⟩, True.intro⟩, step126487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126488 : Forces 13 101 11 [1,3,0,0,0,5,0,0,9,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step126489 : Forces 13 101 11 [1,3,10,0,0,5,0,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step200740 : Forces 13 101 12 [1,3,0,10,0,5,0,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200741 : Forces 13 101 12 [1,3,11,10,0,5,0,0,9,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step200742 : Forces 13 101 12 [1,3,0,10,11,5,0,0,9,7,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step200743 : Forces 13 101 12 [1,3,0,10,0,5,11,0,9,7,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step290918 : Forces 13 101 13 [1,3,0,10,0,5,0,11,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290919 : Forces 13 101 13 [1,3,12,10,0,5,0,11,9,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step290920 : Forces 13 101 13 [1,3,0,10,12,5,0,11,9,7,6,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step290921 : Forces 13 101 13 [1,3,0,10,0,5,12,11,9,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step200744 : Forces 13 101 12 [1,3,0,10,0,5,0,11,9,7,6,2] [] Required := by
  refine splitGap ?_ step290918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290919⟩, True.intro⟩, step290920⟩, True.intro⟩, step290921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126490 : Forces 13 101 11 [1,3,0,10,0,5,0,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step200740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200741⟩, True.intro⟩, step200742⟩, True.intro⟩, step200743⟩, step200744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126491 : Forces 13 101 11 [1,3,0,0,10,5,0,0,9,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step126492 : Forces 13 101 11 [1,3,0,0,0,5,10,0,9,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step126493 : Forces 13 101 11 [1,3,0,0,0,5,0,10,9,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69407 : Forces 13 101 10 [1,3,0,0,0,5,0,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step126488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126489⟩, step126490⟩, step126491⟩, True.intro⟩, step126492⟩, step126493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32475 : Forces 13 101 9 [1,3,0,0,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step69401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69402⟩, step69403⟩, step69404⟩, True.intro⟩, step69405⟩, step69406⟩, step69407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14506 : Forces 13 101 8 [1,3,0,0,0,5,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step32475
  decide +kernel

theorem step6804 : Forces 13 101 7 [1,3,0,0,0,0,5,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f2c518828c2),(1,p 0x32cb299283913cd24418820c2),(1,p 0x32ca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step14507 : Forces 13 101 8 [1,3,6,0,0,0,5,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a278a41852082902),(1,p 0x196594c941c89e68841842082102),(1,p 0x196534c841c79a2908)] ?_
  decide +kernel

theorem step14508 : Forces 13 101 8 [1,3,6,7,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

end Pure13L101
