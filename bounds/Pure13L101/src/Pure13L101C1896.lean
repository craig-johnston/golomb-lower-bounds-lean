import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step94378 : Forces 13 101 10 [3,1,0,5,0,0,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step94379 : Forces 13 101 10 [3,1,9,5,0,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step158654 : Forces 13 101 11 [3,1,0,5,9,0,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step158655 : Forces 13 101 11 [3,1,10,5,9,0,0,0,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step158656 : Forces 13 101 11 [3,1,0,5,9,10,0,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0xcaa890730739439c82c518828c2),(3,p 0x9a239ce)] ?_
  decide +kernel

theorem step242359 : Forces 13 101 12 [3,1,0,5,9,0,10,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242360 : Forces 13 101 12 [3,1,11,5,9,0,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step242361 : Forces 13 101 12 [3,1,0,5,9,11,10,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1954941c420c2c518828c2),(2,p 0x264210)] ?_
  decide +kernel

theorem step338028 : Forces 13 101 13 [3,1,0,5,9,0,10,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338029 : Forces 13 101 13 [3,1,12,5,9,0,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step338030 : Forces 13 101 13 [3,1,0,5,9,12,10,11,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step338031 : Forces 13 101 13 [3,1,0,5,9,0,10,11,12,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step242362 : Forces 13 101 12 [3,1,0,5,9,0,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step338028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338029⟩, True.intro⟩, True.intro⟩, step338030⟩, True.intro⟩, True.intro⟩, step338031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242363 : Forces 13 101 12 [3,1,0,5,9,0,10,0,11,7,6,2] [] Required := by
  refine priced 10001 [(667,p 0x324a0e44731439882c518828c2),(666,p 0x26420e3c6314318824418820c2),(2667,p 0x8420318c)] ?_
  decide +kernel

theorem step158657 : Forces 13 101 11 [3,1,0,5,9,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step242359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242360⟩, True.intro⟩, True.intro⟩, step242361⟩, True.intro⟩, step242362⟩, step242363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242364 : Forces 13 101 12 [3,1,0,5,9,0,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step242365 : Forces 13 101 12 [3,1,11,5,9,0,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338032 : Forces 13 101 13 [3,1,0,5,9,11,0,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step338033 : Forces 13 101 13 [3,1,12,5,9,11,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step448949 : Forces 13 101 17 [3,1,0,5,9,11,12,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448950 : Forces 13 101 17 [3,1,16,5,9,11,12,10,0,7,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step448951 : Forces 13 101 17 [3,1,0,5,9,11,12,10,16,7,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step443459 : Forces 13 101 16 [3,1,0,5,9,11,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step448949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429760 : Forces 13 101 15 [3,1,0,5,9,11,12,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443459
  decide +kernel

theorem step397855 : Forces 13 101 14 [3,1,0,5,9,11,12,10,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step429760
  decide +kernel

theorem step338034 : Forces 13 101 13 [3,1,0,5,9,11,12,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step397855
  decide +kernel

theorem step338035 : Forces 13 101 13 [3,1,0,5,9,11,0,10,12,7,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step242366 : Forces 13 101 12 [3,1,0,5,9,11,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step338032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338034⟩, True.intro⟩, step338035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338036 : Forces 13 101 13 [3,1,0,5,9,0,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338037 : Forces 13 101 13 [3,1,12,5,9,0,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step338038 : Forces 13 101 13 [3,1,0,5,9,12,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step338039 : Forces 13 101 13 [3,1,0,5,9,0,11,10,12,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step242367 : Forces 13 101 12 [3,1,0,5,9,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step338036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338037⟩, True.intro⟩, True.intro⟩, step338038⟩, True.intro⟩, True.intro⟩, step338039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242368 : Forces 13 101 12 [3,1,0,5,9,0,0,10,11,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step158658 : Forces 13 101 11 [3,1,0,5,9,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step242364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242365⟩, True.intro⟩, True.intro⟩, step242366⟩, step242367⟩, True.intro⟩, step242368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158659 : Forces 13 101 11 [3,1,0,5,9,0,0,0,10,7,6,2] [] Required := by
  refine priced 10001 [(667,p 0x65344731439882c518828c2),(666,p 0x4d13c6314318824418820c2),(2667,p 0x89e318c)] ?_
  decide +kernel

theorem step94380 : Forces 13 101 10 [3,1,0,5,9,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step158654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158655⟩, True.intro⟩, True.intro⟩, step158656⟩, step158657⟩, step158658⟩, step158659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158660 : Forces 13 101 11 [3,1,0,5,0,9,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158661 : Forces 13 101 11 [3,1,10,5,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step158662 : Forces 13 101 11 [3,1,0,5,10,9,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step242369 : Forces 13 101 12 [3,1,0,5,0,9,10,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step242370 : Forces 13 101 12 [3,1,11,5,0,9,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338040 : Forces 13 101 13 [3,1,0,5,11,9,10,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step338041 : Forces 13 101 13 [3,1,12,5,11,9,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429761 : Forces 13 101 15 [3,1,0,5,11,9,10,12,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429762 : Forces 13 101 15 [3,1,14,5,11,9,10,12,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450450 : Forces 13 101 18 [3,1,0,5,11,9,10,12,14,7,6,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450451 : Forces 13 101 18 [3,1,17,5,11,9,10,12,14,7,6,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step448952 : Forces 13 101 17 [3,1,0,5,11,9,10,12,14,7,6,2] [] Required := by
  refine splitGap ?_ step450450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443460 : Forces 13 101 16 [3,1,0,5,11,9,10,12,14,7,6,2] [] Required := by
  refine advance 3 5 ?_ step448952
  decide +kernel

theorem step429763 : Forces 13 101 15 [3,1,0,5,11,9,10,12,14,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443460
  decide +kernel

theorem step397856 : Forces 13 101 14 [3,1,0,5,11,9,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step429761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338042 : Forces 13 101 13 [3,1,0,5,11,9,10,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step397856
  decide +kernel

theorem step338043 : Forces 13 101 13 [3,1,0,5,11,9,10,0,12,7,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step242371 : Forces 13 101 12 [3,1,0,5,11,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step338040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338042⟩, step338043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338044 : Forces 13 101 13 [3,1,0,5,0,9,10,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step338045 : Forces 13 101 13 [3,1,12,5,0,9,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step338046 : Forces 13 101 13 [3,1,0,5,12,9,10,11,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step338047 : Forces 13 101 13 [3,1,0,5,0,9,10,11,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step242372 : Forces 13 101 12 [3,1,0,5,0,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step338044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338045⟩, True.intro⟩, step338046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338048 : Forces 13 101 13 [3,1,0,5,0,9,10,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step338049 : Forces 13 101 13 [3,1,12,5,0,9,10,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step338050 : Forces 13 101 13 [3,1,0,5,12,9,10,0,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step338051 : Forces 13 101 13 [3,1,0,5,0,9,10,12,11,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step242373 : Forces 13 101 12 [3,1,0,5,0,9,10,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step338048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338049⟩, True.intro⟩, step338050⟩, True.intro⟩, True.intro⟩, step338051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158663 : Forces 13 101 11 [3,1,0,5,0,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step242369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242370⟩, True.intro⟩, step242371⟩, True.intro⟩, True.intro⟩, step242372⟩, step242373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242374 : Forces 13 101 12 [3,1,0,5,0,9,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242375 : Forces 13 101 12 [3,1,11,5,0,9,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338052 : Forces 13 101 13 [3,1,0,5,11,9,0,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step338053 : Forces 13 101 13 [3,1,12,5,11,9,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429764 : Forces 13 101 15 [3,1,0,5,11,9,12,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429765 : Forces 13 101 15 [3,1,14,5,11,9,12,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429766 : Forces 13 101 15 [3,1,0,5,11,9,12,10,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step397857 : Forces 13 101 14 [3,1,0,5,11,9,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step429764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338054 : Forces 13 101 13 [3,1,0,5,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step397857
  decide +kernel

theorem step338055 : Forces 13 101 13 [3,1,0,5,11,9,0,10,12,7,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step242376 : Forces 13 101 12 [3,1,0,5,11,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step338052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338054⟩, True.intro⟩, step338055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338056 : Forces 13 101 13 [3,1,0,5,0,9,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step338057 : Forces 13 101 13 [3,1,12,5,0,9,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step338058 : Forces 13 101 13 [3,1,0,5,12,9,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step429767 : Forces 13 101 15 [3,1,0,5,0,9,11,10,12,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step429768 : Forces 13 101 15 [3,1,14,5,0,9,11,10,12,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429769 : Forces 13 101 15 [3,1,0,5,14,9,11,10,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step397858 : Forces 13 101 14 [3,1,0,5,0,9,11,10,12,7,6,2] [] Required := by
  refine splitGap ?_ step429767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429768⟩, True.intro⟩, step429769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338059 : Forces 13 101 13 [3,1,0,5,0,9,11,10,12,7,6,2] [] Required := by
  refine advance 9 11 ?_ step397858
  decide +kernel

theorem step242377 : Forces 13 101 12 [3,1,0,5,0,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step338056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338057⟩, True.intro⟩, step338058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242378 : Forces 13 101 12 [3,1,0,5,0,9,0,10,11,7,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step158664 : Forces 13 101 11 [3,1,0,5,0,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step242374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242375⟩, True.intro⟩, step242376⟩, True.intro⟩, step242377⟩, True.intro⟩, step242378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158665 : Forces 13 101 11 [3,1,0,5,0,9,0,0,10,7,6,2] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step94381 : Forces 13 101 10 [3,1,0,5,0,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step158660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158661⟩, True.intro⟩, step158662⟩, True.intro⟩, step158663⟩, step158664⟩, step158665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158666 : Forces 13 101 11 [3,1,0,5,0,0,9,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step158667 : Forces 13 101 11 [3,1,10,5,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step158668 : Forces 13 101 11 [3,1,0,5,10,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step242379 : Forces 13 101 12 [3,1,0,5,0,10,9,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step242380 : Forces 13 101 12 [3,1,11,5,0,10,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338060 : Forces 13 101 13 [3,1,0,5,11,10,9,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step338061 : Forces 13 101 13 [3,1,12,5,11,10,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step338062 : Forces 13 101 13 [3,1,0,5,11,10,9,12,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step338063 : Forces 13 101 13 [3,1,0,5,11,10,9,0,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step242381 : Forces 13 101 12 [3,1,0,5,11,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step338060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338062⟩, step338063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338064 : Forces 13 101 13 [3,1,0,5,0,10,9,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step338065 : Forces 13 101 13 [3,1,12,5,0,10,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429770 : Forces 13 101 15 [3,1,0,5,12,10,9,11,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429771 : Forces 13 101 15 [3,1,14,5,12,10,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429772 : Forces 13 101 15 [3,1,0,5,12,10,9,11,14,7,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step397859 : Forces 13 101 14 [3,1,0,5,12,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step429770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338066 : Forces 13 101 13 [3,1,0,5,12,10,9,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step397859
  decide +kernel

theorem step338067 : Forces 13 101 13 [3,1,0,5,0,10,9,11,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step242382 : Forces 13 101 12 [3,1,0,5,0,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step338064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338065⟩, True.intro⟩, step338066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338068 : Forces 13 101 13 [3,1,0,5,0,10,9,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step338069 : Forces 13 101 13 [3,1,12,5,0,10,9,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429773 : Forces 13 101 15 [3,1,0,5,12,10,9,0,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429774 : Forces 13 101 15 [3,1,14,5,12,10,9,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step448953 : Forces 13 101 17 [3,1,0,5,12,10,9,14,11,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step448954 : Forces 13 101 17 [3,1,16,5,12,10,9,14,11,7,6,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step443461 : Forces 13 101 16 [3,1,0,5,12,10,9,14,11,7,6,2] [] Required := by
  refine splitGap ?_ step448953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429775 : Forces 13 101 15 [3,1,0,5,12,10,9,14,11,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443461
  decide +kernel

theorem step397860 : Forces 13 101 14 [3,1,0,5,12,10,9,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step429773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338070 : Forces 13 101 13 [3,1,0,5,12,10,9,0,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step397860
  decide +kernel

theorem step338071 : Forces 13 101 13 [3,1,0,5,0,10,9,12,11,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step242383 : Forces 13 101 12 [3,1,0,5,0,10,9,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step338068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338069⟩, True.intro⟩, step338070⟩, True.intro⟩, True.intro⟩, step338071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158669 : Forces 13 101 11 [3,1,0,5,0,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step242379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242380⟩, True.intro⟩, step242381⟩, True.intro⟩, True.intro⟩, step242382⟩, step242383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242384 : Forces 13 101 12 [3,1,0,5,0,0,9,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step242385 : Forces 13 101 12 [3,1,11,5,0,0,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338072 : Forces 13 101 13 [3,1,0,5,11,0,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338073 : Forces 13 101 13 [3,1,12,5,11,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429776 : Forces 13 101 15 [3,1,0,5,11,12,9,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429777 : Forces 13 101 15 [3,1,14,5,11,12,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429778 : Forces 13 101 15 [3,1,0,5,11,12,9,10,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step397861 : Forces 13 101 14 [3,1,0,5,11,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step429776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338074 : Forces 13 101 13 [3,1,0,5,11,12,9,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step397861
  decide +kernel

theorem step338075 : Forces 13 101 13 [3,1,0,5,11,0,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step242386 : Forces 13 101 12 [3,1,0,5,11,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step338072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338073⟩, True.intro⟩, True.intro⟩, step338074⟩, True.intro⟩, True.intro⟩, step338075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338076 : Forces 13 101 13 [3,1,0,5,0,11,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step338077 : Forces 13 101 13 [3,1,12,5,0,11,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429779 : Forces 13 101 15 [3,1,0,5,12,11,9,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429780 : Forces 13 101 15 [3,1,14,5,12,11,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429781 : Forces 13 101 15 [3,1,0,5,12,11,9,10,14,7,6,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step397862 : Forces 13 101 14 [3,1,0,5,12,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step429779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338078 : Forces 13 101 13 [3,1,0,5,12,11,9,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step397862
  decide +kernel

theorem step338079 : Forces 13 101 13 [3,1,0,5,0,11,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step242387 : Forces 13 101 12 [3,1,0,5,0,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step338076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338077⟩, True.intro⟩, step338078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242388 : Forces 13 101 12 [3,1,0,5,0,0,9,10,11,7,6,2] [] Required := by
  refine priced 10002 [(714,p 0x89e39482c518820c2),(715,p 0x89e314824418820c2),(714,p 0x1a294a)] ?_
  decide +kernel

theorem step158670 : Forces 13 101 11 [3,1,0,5,0,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step242384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242385⟩, True.intro⟩, step242386⟩, step242387⟩, True.intro⟩, True.intro⟩, step242388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242389 : Forces 13 101 12 [3,1,0,5,0,0,9,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step242390 : Forces 13 101 12 [3,1,11,5,0,0,9,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338080 : Forces 13 101 13 [3,1,0,5,11,0,9,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338081 : Forces 13 101 13 [3,1,12,5,11,0,9,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step338082 : Forces 13 101 13 [3,1,0,5,11,12,9,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step338083 : Forces 13 101 13 [3,1,0,5,11,0,9,12,10,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step242391 : Forces 13 101 12 [3,1,0,5,11,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step338080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338081⟩, True.intro⟩, True.intro⟩, step338082⟩, True.intro⟩, step338083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338084 : Forces 13 101 13 [3,1,0,5,0,11,9,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step338085 : Forces 13 101 13 [3,1,12,5,0,11,9,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step338086 : Forces 13 101 13 [3,1,0,5,12,11,9,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step338087 : Forces 13 101 13 [3,1,0,5,0,11,9,12,10,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step242392 : Forces 13 101 12 [3,1,0,5,0,11,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step338084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338085⟩, True.intro⟩, step338086⟩, True.intro⟩, True.intro⟩, step338087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242393 : Forces 13 101 12 [3,1,0,5,0,0,9,11,10,7,6,2] [] Required := by
  refine priced 10002 [(714,p 0x89e39482c518820c2),(715,p 0x89e314824418820c2),(714,p 0x1a294a)] ?_
  decide +kernel

theorem step158671 : Forces 13 101 11 [3,1,0,5,0,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step242389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242390⟩, True.intro⟩, step242391⟩, step242392⟩, True.intro⟩, step242393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94382 : Forces 13 101 10 [3,1,0,5,0,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step158666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158667⟩, True.intro⟩, step158668⟩, step158669⟩, True.intro⟩, step158670⟩, step158671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158672 : Forces 13 101 11 [3,1,0,5,0,0,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step158673 : Forces 13 101 11 [3,1,10,5,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step158674 : Forces 13 101 11 [3,1,0,5,10,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step242394 : Forces 13 101 12 [3,1,0,5,0,10,0,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242395 : Forces 13 101 12 [3,1,11,5,0,10,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338088 : Forces 13 101 13 [3,1,0,5,11,10,0,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step338089 : Forces 13 101 13 [3,1,12,5,11,10,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step338090 : Forces 13 101 13 [3,1,0,5,11,10,12,9,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step338091 : Forces 13 101 13 [3,1,0,5,11,10,0,9,12,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step242396 : Forces 13 101 12 [3,1,0,5,11,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step338088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338090⟩, True.intro⟩, step338091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338092 : Forces 13 101 13 [3,1,0,5,0,10,11,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step338093 : Forces 13 101 13 [3,1,12,5,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429782 : Forces 13 101 15 [3,1,0,5,12,10,11,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429783 : Forces 13 101 15 [3,1,14,5,12,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429784 : Forces 13 101 15 [3,1,0,5,12,10,11,9,14,7,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step397863 : Forces 13 101 14 [3,1,0,5,12,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step429782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338094 : Forces 13 101 13 [3,1,0,5,12,10,11,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step397863
  decide +kernel

theorem step338095 : Forces 13 101 13 [3,1,0,5,0,10,11,9,12,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step242397 : Forces 13 101 12 [3,1,0,5,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step338092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338093⟩, True.intro⟩, step338094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242398 : Forces 13 101 12 [3,1,0,5,0,10,0,9,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158675 : Forces 13 101 11 [3,1,0,5,0,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step242394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242395⟩, True.intro⟩, step242396⟩, True.intro⟩, step242397⟩, True.intro⟩, step242398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242399 : Forces 13 101 12 [3,1,0,5,0,0,10,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step242400 : Forces 13 101 12 [3,1,11,5,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338096 : Forces 13 101 13 [3,1,0,5,11,0,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338097 : Forces 13 101 13 [3,1,12,5,11,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429785 : Forces 13 101 15 [3,1,0,5,11,12,10,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429786 : Forces 13 101 15 [3,1,14,5,11,12,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429787 : Forces 13 101 15 [3,1,0,5,11,12,10,9,14,7,6,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step397864 : Forces 13 101 14 [3,1,0,5,11,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step429785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338098 : Forces 13 101 13 [3,1,0,5,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step397864
  decide +kernel

theorem step338099 : Forces 13 101 13 [3,1,0,5,11,0,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step242401 : Forces 13 101 12 [3,1,0,5,11,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step338096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338097⟩, True.intro⟩, True.intro⟩, step338098⟩, True.intro⟩, True.intro⟩, step338099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338100 : Forces 13 101 13 [3,1,0,5,0,11,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step338101 : Forces 13 101 13 [3,1,12,5,0,11,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429788 : Forces 13 101 15 [3,1,0,5,12,11,10,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429789 : Forces 13 101 15 [3,1,14,5,12,11,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429790 : Forces 13 101 15 [3,1,0,5,12,11,10,9,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step397865 : Forces 13 101 14 [3,1,0,5,12,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step429788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338102 : Forces 13 101 13 [3,1,0,5,12,11,10,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step397865
  decide +kernel

theorem step338103 : Forces 13 101 13 [3,1,0,5,0,11,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step242402 : Forces 13 101 12 [3,1,0,5,0,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step338100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338101⟩, True.intro⟩, step338102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242403 : Forces 13 101 12 [3,1,0,5,0,0,10,9,11,7,6,2] [] Required := by
  refine priced 10002 [(714,p 0x89e39482c518820c2),(715,p 0x89e314824418820c2),(714,p 0x1a294a)] ?_
  decide +kernel

theorem step158676 : Forces 13 101 11 [3,1,0,5,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step242399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242400⟩, True.intro⟩, step242401⟩, step242402⟩, True.intro⟩, True.intro⟩, step242403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158677 : Forces 13 101 11 [3,1,0,5,0,0,0,9,10,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step94383 : Forces 13 101 10 [3,1,0,5,0,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step158672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158673⟩, True.intro⟩, step158674⟩, step158675⟩, step158676⟩, True.intro⟩, step158677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94384 : Forces 13 101 10 [3,1,0,5,0,0,0,0,9,7,6,2] [] Required := by
  refine priced 10001 [(179,p 0xcaa89e39482c518820c2),(1071,p 0xaa689e314824418820c2),(357,p 0x9a279a314824418820c2),(893,p 0x89e6962948)] ?_
  decide +kernel

theorem step46010 : Forces 13 101 9 [3,1,0,5,0,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94379⟩, True.intro⟩, step94380⟩, step94381⟩, step94382⟩, step94383⟩, step94384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20242 : Forces 13 101 8 [3,1,0,5,0,0,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step46010
  decide +kernel

theorem step9157 : Forces 13 101 7 [3,1,0,0,5,0,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f2c518828c2),(1,p 0x32cb29a688e628d24418820c2),(1,p 0x32ca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step9158 : Forces 13 101 7 [3,1,6,0,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x1965955344831458a41852082902),(1,p 0x32aa689e318c)] ?_
  decide +kernel

theorem step9159 : Forces 13 101 7 [3,1,0,6,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(179,p 0x196596554c8314418834618828c2),(357,p 0x1965965344831439882c518828c2),(178,p 0x1965955344831439882c518828c2),(357,p 0x1965955344731439882c518828c2),(1072,p 0x32aa689e318c),(178,p 0x19294a2239ce)] ?_
  decide +kernel

theorem step20243 : Forces 13 101 8 [3,1,0,0,5,6,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step20244 : Forces 13 101 8 [3,1,7,0,5,6,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step20245 : Forces 13 101 8 [3,1,0,7,5,6,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(41,p 0xcb2cb2a94730939441c834618830c2),(203,p 0xcb2cb2a92730839441c834618830c2),(203,p 0xcb2cb2a92730839439c834618830c2),(203,p 0xcb2caa990730839439c834618830c2),(244,p 0xcb2caa990730739439c82c518828c2),(1870,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step46011 : Forces 13 101 9 [3,1,0,0,5,6,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step46012 : Forces 13 101 9 [3,1,8,0,5,6,7,0,0,0,0,2] [] Required := by
  refine priced 10003 [(435,p 0x659659290714830941478e41872083902),(869,p 0x196554c841c2908),(435,p 0x6555484202108),(870,p 0x6554c84202108)] ?_
  decide +kernel

theorem step46013 : Forces 13 101 9 [3,1,0,8,5,6,7,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step46014 : Forces 13 101 9 [3,1,0,0,5,6,7,8,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step94385 : Forces 13 101 10 [3,1,0,0,5,6,7,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step94386 : Forces 13 101 10 [3,1,9,0,5,6,7,0,8,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step94387 : Forces 13 101 10 [3,1,0,9,5,6,7,0,8,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x1964c524a928389418420a2c518820c2),(715,p 0xcb262924c941c420c24418820c2),(714,p 0x64a5284210)] ?_
  decide +kernel

theorem step94388 : Forces 13 101 10 [3,1,0,0,5,6,7,9,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step94389 : Forces 13 101 10 [3,1,0,0,5,6,7,0,8,9,0,2] [] Required := by
  refine priced 10002 [(342,p 0x3262d4316932620e29061482933c718838c2),(85,p 0xc98b50b5a4990838d1c318818c2),(513,p 0x64c5a8990838d1c318818c2),(513,p 0x64c5a8990838b1c318818c2),(513,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step94390 : Forces 13 101 10 [3,1,0,0,5,6,7,0,8,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46015 : Forces 13 101 9 [3,1,0,0,5,6,7,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step94385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94386⟩, step94387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94388⟩, True.intro⟩, step94389⟩, step94390⟩, True.intro⟩
  decide +kernel

theorem step46016 : Forces 13 101 9 [3,1,0,0,5,6,7,0,0,8,0,2] [] Required := by
  refine priced 10000 [(154,p 0x64c5a8cb2620e2d061482913c718838c2),(102,p 0x64c5a8cb2620e29061482913c718838c2),(154,p 0x64c5a8cb2620e29061482913c718830c2),(205,p 0x19316a32990838d1c318818c2),(308,p 0x19316a2a890838d1c318818c2),(821,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step94391 : Forces 13 101 10 [3,1,0,0,5,6,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step94392 : Forces 13 101 10 [3,1,9,0,5,6,7,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94393 : Forces 13 101 10 [3,1,0,9,5,6,7,0,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x65954941c420c2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step94394 : Forces 13 101 10 [3,1,0,0,5,6,7,9,0,0,8,2] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e292612929134618830c2),(186,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step338104 : Forces 13 101 13 [3,1,0,0,5,6,7,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step338105 : Forces 13 101 13 [3,1,12,0,5,6,7,0,9,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step338106 : Forces 13 101 13 [3,1,0,12,5,6,7,0,9,0,8,2] [] Required := by
  refine priced 42 [(1,p 0xc98a499310714830a4144a083c718838c2),(3,p 0x64c524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step338107 : Forces 13 101 13 [3,1,0,0,5,6,7,12,9,0,8,2] [] Required := by
  refine priced 10002 [(96,p 0xc98a48c520628e314614a2933c718838c2),(385,p 0x64c5246290294714a3113c718830c2),(1057,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step338108 : Forces 13 101 13 [3,1,0,0,5,6,7,0,9,12,8,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step242404 : Forces 13 101 12 [3,1,0,0,5,6,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step338104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338105⟩, step338106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338107⟩, True.intro⟩, step338108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158678 : Forces 13 101 11 [3,1,0,0,5,6,7,0,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step242404
  decide +kernel

theorem step94395 : Forces 13 101 10 [3,1,0,0,5,6,7,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158678
  decide +kernel

theorem step94396 : Forces 13 101 10 [3,1,0,0,5,6,7,0,0,9,8,2] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step46017 : Forces 13 101 9 [3,1,0,0,5,6,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step94391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94392⟩, step94393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94394⟩, step94395⟩, step94396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20246 : Forces 13 101 8 [3,1,0,0,5,6,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46012⟩, step46013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46014⟩, step46015⟩, step46016⟩, step46017⟩, True.intro⟩
  decide +kernel

end Pure13L101
