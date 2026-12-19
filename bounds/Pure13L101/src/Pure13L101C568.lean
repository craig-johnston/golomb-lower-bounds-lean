import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62929 : Forces 13 101 10 [1,3,0,0,0,0,0,6,0,8,2,5] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step62930 : Forces 13 101 10 [1,3,9,0,0,0,0,6,0,8,2,5] [] Required := by
  refine priced 10000 [(10000,p 0x94a46962108)] ?_
  decide +kernel

theorem step186016 : Forces 13 101 12 [1,3,0,9,0,0,0,6,0,8,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step186017 : Forces 13 101 12 [1,3,11,9,0,0,0,6,0,8,2,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step186018 : Forces 13 101 12 [1,3,0,9,11,0,0,6,0,8,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step274438 : Forces 13 101 13 [1,3,0,9,0,11,0,6,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step274439 : Forces 13 101 13 [1,3,12,9,0,11,0,6,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360759 : Forces 13 101 14 [1,3,0,9,12,11,0,6,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360760 : Forces 13 101 14 [1,3,13,9,12,11,0,6,0,8,2,5] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step409750 : Forces 13 101 15 [1,3,0,9,12,11,13,6,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409751 : Forces 13 101 15 [1,3,14,9,12,11,13,6,0,8,2,5] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step409752 : Forces 13 101 15 [1,3,0,9,12,11,13,6,14,8,2,5] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step360761 : Forces 13 101 14 [1,3,0,9,12,11,13,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step409750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360762 : Forces 13 101 14 [1,3,0,9,12,11,0,6,13,8,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step274440 : Forces 13 101 13 [1,3,0,9,12,11,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step360759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360761⟩, True.intro⟩, step360762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274441 : Forces 13 101 13 [1,3,0,9,0,11,12,6,0,8,2,5] [] Required := by
  refine priced 9 [(1,p 0x325a5025271a314824418820c2),(1,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step274442 : Forces 13 101 13 [1,3,0,9,0,11,0,6,12,8,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186019 : Forces 13 101 12 [1,3,0,9,0,11,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step274438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274439⟩, True.intro⟩, step274440⟩, True.intro⟩, step274441⟩, True.intro⟩, step274442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186020 : Forces 13 101 12 [1,3,0,9,0,0,11,6,0,8,2,5] [] Required := by
  refine priced 10000 [(1111,p 0xc96940949c89a314824418820c2),(1111,p 0x25291a294a1c318818c2),(3334,p 0x1a294a)] ?_
  decide +kernel

theorem step186021 : Forces 13 101 12 [1,3,0,9,0,0,0,6,11,8,2,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step116583 : Forces 13 101 11 [1,3,0,9,0,0,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step186016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186017⟩, True.intro⟩, step186018⟩, step186019⟩, step186020⟩, True.intro⟩, step186021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62931 : Forces 13 101 10 [1,3,0,9,0,0,0,6,0,8,2,5] [] Required := by
  refine advance 9 11 ?_ step116583
  decide +kernel

theorem step186022 : Forces 13 101 12 [1,3,0,0,9,0,0,6,0,8,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step186023 : Forces 13 101 12 [1,3,11,0,9,0,0,6,0,8,2,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step274443 : Forces 13 101 13 [1,3,0,11,9,0,0,6,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step274444 : Forces 13 101 13 [1,3,12,11,9,0,0,6,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360763 : Forces 13 101 14 [1,3,0,11,9,12,0,6,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360764 : Forces 13 101 14 [1,3,13,11,9,12,0,6,0,8,2,5] [] Required := by
  refine priced 9 [(1,p 0x3262504c839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step409753 : Forces 13 101 15 [1,3,0,11,9,12,13,6,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409754 : Forces 13 101 15 [1,3,14,11,9,12,13,6,0,8,2,5] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step409755 : Forces 13 101 15 [1,3,0,11,9,12,13,6,14,8,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step360765 : Forces 13 101 14 [1,3,0,11,9,12,13,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step409753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360766 : Forces 13 101 14 [1,3,0,11,9,12,0,6,13,8,2,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step274445 : Forces 13 101 13 [1,3,0,11,9,12,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step360763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360765⟩, True.intro⟩, step360766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360767 : Forces 13 101 14 [1,3,0,11,9,0,12,6,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360768 : Forces 13 101 14 [1,3,13,11,9,0,12,6,0,8,2,5] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step409756 : Forces 13 101 15 [1,3,0,11,9,13,12,6,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409757 : Forces 13 101 15 [1,3,14,11,9,13,12,6,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409758 : Forces 13 101 15 [1,3,0,11,9,13,12,6,14,8,2,5] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step360769 : Forces 13 101 14 [1,3,0,11,9,13,12,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step409756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360770 : Forces 13 101 14 [1,3,0,11,9,0,12,6,13,8,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step274446 : Forces 13 101 13 [1,3,0,11,9,0,12,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step360767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360768⟩, True.intro⟩, True.intro⟩, step360769⟩, True.intro⟩, True.intro⟩, step360770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274447 : Forces 13 101 13 [1,3,0,11,9,0,0,6,12,8,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step186024 : Forces 13 101 12 [1,3,0,11,9,0,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step274443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274444⟩, True.intro⟩, True.intro⟩, step274445⟩, step274446⟩, True.intro⟩, step274447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274448 : Forces 13 101 13 [1,3,0,0,9,11,0,6,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step274449 : Forces 13 101 13 [1,3,12,0,9,11,0,6,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360771 : Forces 13 101 14 [1,3,0,12,9,11,0,6,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360772 : Forces 13 101 14 [1,3,13,12,9,11,0,6,0,8,2,5] [] Required := by
  refine priced 2 [(1,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step409759 : Forces 13 101 15 [1,3,0,12,9,11,13,6,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409760 : Forces 13 101 15 [1,3,14,12,9,11,13,6,0,8,2,5] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step409761 : Forces 13 101 15 [1,3,0,12,9,11,13,6,14,8,2,5] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step360773 : Forces 13 101 14 [1,3,0,12,9,11,13,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step409759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360774 : Forces 13 101 14 [1,3,0,12,9,11,0,6,13,8,2,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step274450 : Forces 13 101 13 [1,3,0,12,9,11,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step360771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360773⟩, True.intro⟩, step360774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360775 : Forces 13 101 14 [1,3,0,0,9,11,12,6,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step360776 : Forces 13 101 14 [1,3,13,0,9,11,12,6,0,8,2,5] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step409762 : Forces 13 101 15 [1,3,0,13,9,11,12,6,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409763 : Forces 13 101 15 [1,3,14,13,9,11,12,6,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409764 : Forces 13 101 15 [1,3,0,13,9,11,12,6,14,8,2,5] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step360777 : Forces 13 101 14 [1,3,0,13,9,11,12,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step409762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360778 : Forces 13 101 14 [1,3,0,0,9,11,12,6,13,8,2,5] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step274451 : Forces 13 101 13 [1,3,0,0,9,11,12,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step360775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360776⟩, step360777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274452 : Forces 13 101 13 [1,3,0,0,9,11,0,6,12,8,2,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step186025 : Forces 13 101 12 [1,3,0,0,9,11,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step274448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274449⟩, step274450⟩, True.intro⟩, True.intro⟩, step274451⟩, True.intro⟩, step274452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274453 : Forces 13 101 13 [1,3,0,0,9,0,11,6,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step274454 : Forces 13 101 13 [1,3,12,0,9,0,11,6,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360779 : Forces 13 101 14 [1,3,0,12,9,0,11,6,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360780 : Forces 13 101 14 [1,3,13,12,9,0,11,6,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step409765 : Forces 13 101 15 [1,3,0,12,9,13,11,6,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409766 : Forces 13 101 15 [1,3,14,12,9,13,11,6,0,8,2,5] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step409767 : Forces 13 101 15 [1,3,0,12,9,13,11,6,14,8,2,5] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step360781 : Forces 13 101 14 [1,3,0,12,9,13,11,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step409765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360782 : Forces 13 101 14 [1,3,0,12,9,0,11,6,13,8,2,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step274455 : Forces 13 101 13 [1,3,0,12,9,0,11,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step360779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360780⟩, True.intro⟩, True.intro⟩, step360781⟩, True.intro⟩, True.intro⟩, step360782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360783 : Forces 13 101 14 [1,3,0,0,9,12,11,6,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step360784 : Forces 13 101 14 [1,3,13,0,9,12,11,6,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step409768 : Forces 13 101 15 [1,3,0,13,9,12,11,6,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409769 : Forces 13 101 15 [1,3,14,13,9,12,11,6,0,8,2,5] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step409770 : Forces 13 101 15 [1,3,0,13,9,12,11,6,14,8,2,5] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step360785 : Forces 13 101 14 [1,3,0,13,9,12,11,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step409768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360786 : Forces 13 101 14 [1,3,0,0,9,12,11,6,13,8,2,5] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step274456 : Forces 13 101 13 [1,3,0,0,9,12,11,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step360783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360784⟩, step360785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274457 : Forces 13 101 13 [1,3,0,0,9,0,11,6,12,8,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step186026 : Forces 13 101 12 [1,3,0,0,9,0,11,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step274453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274454⟩, step274455⟩, True.intro⟩, step274456⟩, True.intro⟩, True.intro⟩, step274457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186027 : Forces 13 101 12 [1,3,0,0,9,0,0,6,11,8,2,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step116584 : Forces 13 101 11 [1,3,0,0,9,0,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step186022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186023⟩, step186024⟩, True.intro⟩, step186025⟩, step186026⟩, True.intro⟩, step186027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62932 : Forces 13 101 10 [1,3,0,0,9,0,0,6,0,8,2,5] [] Required := by
  refine advance 9 11 ?_ step116584
  decide +kernel

theorem step186028 : Forces 13 101 12 [1,3,0,0,0,9,0,6,0,8,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step186029 : Forces 13 101 12 [1,3,11,0,0,9,0,6,0,8,2,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step274458 : Forces 13 101 13 [1,3,0,11,0,9,0,6,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step274459 : Forces 13 101 13 [1,3,12,11,0,9,0,6,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360787 : Forces 13 101 14 [1,3,0,11,12,9,0,6,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360788 : Forces 13 101 14 [1,3,13,11,12,9,0,6,0,8,2,5] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step409771 : Forces 13 101 15 [1,3,0,11,12,9,13,6,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409772 : Forces 13 101 15 [1,3,14,11,12,9,13,6,0,8,2,5] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step409773 : Forces 13 101 15 [1,3,0,11,12,9,13,6,14,8,2,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step360789 : Forces 13 101 14 [1,3,0,11,12,9,13,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step409771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360790 : Forces 13 101 14 [1,3,0,11,12,9,0,6,13,8,2,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step274460 : Forces 13 101 13 [1,3,0,11,12,9,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step360787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360789⟩, True.intro⟩, step360790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360791 : Forces 13 101 14 [1,3,0,11,0,9,12,6,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360792 : Forces 13 101 14 [1,3,13,11,0,9,12,6,0,8,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step409774 : Forces 13 101 15 [1,3,0,11,13,9,12,6,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409775 : Forces 13 101 15 [1,3,14,11,13,9,12,6,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409776 : Forces 13 101 15 [1,3,0,11,13,9,12,6,14,8,2,5] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step360793 : Forces 13 101 14 [1,3,0,11,13,9,12,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step409774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360794 : Forces 13 101 14 [1,3,0,11,0,9,12,6,13,8,2,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step274461 : Forces 13 101 13 [1,3,0,11,0,9,12,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step360791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360792⟩, True.intro⟩, step360793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274462 : Forces 13 101 13 [1,3,0,11,0,9,0,6,12,8,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186030 : Forces 13 101 12 [1,3,0,11,0,9,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step274458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274459⟩, True.intro⟩, step274460⟩, True.intro⟩, step274461⟩, True.intro⟩, step274462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274463 : Forces 13 101 13 [1,3,0,0,11,9,0,6,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step274464 : Forces 13 101 13 [1,3,12,0,11,9,0,6,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360795 : Forces 13 101 14 [1,3,0,12,11,9,0,6,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360796 : Forces 13 101 14 [1,3,13,12,11,9,0,6,0,8,2,5] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step409777 : Forces 13 101 15 [1,3,0,12,11,9,13,6,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445360 : Forces 13 101 17 [1,3,14,12,11,9,13,6,0,8,2,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step445361 : Forces 13 101 17 [1,3,14,12,11,9,13,6,16,8,2,5] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step434686 : Forces 13 101 16 [1,3,14,12,11,9,13,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step445360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409778 : Forces 13 101 15 [1,3,14,12,11,9,13,6,0,8,2,5] [] Required := by
  refine advance 9 12 ?_ step434686
  decide +kernel

theorem step409779 : Forces 13 101 15 [1,3,0,12,11,9,13,6,14,8,2,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step360797 : Forces 13 101 14 [1,3,0,12,11,9,13,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step409777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360798 : Forces 13 101 14 [1,3,0,12,11,9,0,6,13,8,2,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step274465 : Forces 13 101 13 [1,3,0,12,11,9,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step360795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360797⟩, True.intro⟩, step360798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360799 : Forces 13 101 14 [1,3,0,0,11,9,12,6,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step360800 : Forces 13 101 14 [1,3,13,0,11,9,12,6,0,8,2,5] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step409780 : Forces 13 101 15 [1,3,0,13,11,9,12,6,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409781 : Forces 13 101 15 [1,3,14,13,11,9,12,6,0,8,2,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409782 : Forces 13 101 15 [1,3,0,13,11,9,12,6,14,8,2,5] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step360801 : Forces 13 101 14 [1,3,0,13,11,9,12,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step409780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360802 : Forces 13 101 14 [1,3,0,0,11,9,12,6,13,8,2,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step274466 : Forces 13 101 13 [1,3,0,0,11,9,12,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step360799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360800⟩, step360801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274467 : Forces 13 101 13 [1,3,0,0,11,9,0,6,12,8,2,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step186031 : Forces 13 101 12 [1,3,0,0,11,9,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step274463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274464⟩, step274465⟩, True.intro⟩, True.intro⟩, step274466⟩, True.intro⟩, step274467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186032 : Forces 13 101 12 [1,3,0,0,0,9,11,6,0,8,2,5] [] Required := by
  refine priced 10003 [(667,p 0x64c4a04a4e3cd24418820c2),(2000,p 0x264a503491c318818c2),(2666,p 0x162108)] ?_
  decide +kernel

theorem step186033 : Forces 13 101 12 [1,3,0,0,0,9,0,6,11,8,2,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step116585 : Forces 13 101 11 [1,3,0,0,0,9,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step186028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186029⟩, step186030⟩, step186031⟩, True.intro⟩, step186032⟩, True.intro⟩, step186033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62933 : Forces 13 101 10 [1,3,0,0,0,9,0,6,0,8,2,5] [] Required := by
  refine advance 9 11 ?_ step116585
  decide +kernel

theorem step62934 : Forces 13 101 10 [1,3,0,0,0,0,9,6,0,8,2,5] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step62935 : Forces 13 101 10 [1,3,0,0,0,0,0,6,9,8,2,5] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step29531 : Forces 13 101 9 [1,3,0,0,0,0,0,6,0,8,2,5] [] Required := by
  refine splitGap ?_ step62929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62930⟩, step62931⟩, step62932⟩, step62933⟩, step62934⟩, True.intro⟩, step62935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29532 : Forces 13 101 9 [1,3,0,0,0,0,0,0,6,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step29533 : Forces 13 101 9 [1,3,8,0,0,0,0,0,6,0,2,5] [] Required := by
  refine priced 20 [(1,p 0x64c524ba689e68a41852082902),(2,p 0x64c5249a279a58841842082102),(1,p 0x89e6962108),(5,p 0x2279a294a),(1,p 0x89e318c)] ?_
  decide +kernel

end Pure13L101
