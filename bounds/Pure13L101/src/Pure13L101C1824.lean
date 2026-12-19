import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45382 : Forces 13 101 9 [2,1,0,6,0,0,0,7,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step45383 : Forces 13 101 9 [2,1,8,6,0,0,0,7,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156631 : Forces 13 101 11 [2,1,0,6,8,0,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step156632 : Forces 13 101 11 [2,1,10,6,8,0,0,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step238327 : Forces 13 101 12 [2,1,0,6,8,10,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238328 : Forces 13 101 12 [2,1,11,6,8,10,0,7,0,0,5,4] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step238329 : Forces 13 101 12 [2,1,0,6,8,10,11,7,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step238330 : Forces 13 101 12 [2,1,0,6,8,10,0,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step333711 : Forces 13 101 13 [2,1,0,6,8,10,0,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step333712 : Forces 13 101 13 [2,1,12,6,8,10,0,7,0,11,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step396344 : Forces 13 101 14 [2,1,0,6,8,10,12,7,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396345 : Forces 13 101 14 [2,1,13,6,8,10,12,7,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396346 : Forces 13 101 14 [2,1,0,6,8,10,12,7,13,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step333713 : Forces 13 101 13 [2,1,0,6,8,10,12,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step396344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396347 : Forces 13 101 14 [2,1,0,6,8,10,0,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step396348 : Forces 13 101 14 [2,1,13,6,8,10,0,7,12,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396349 : Forces 13 101 14 [2,1,0,6,8,10,13,7,12,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step333714 : Forces 13 101 13 [2,1,0,6,8,10,0,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step396347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238331 : Forces 13 101 12 [2,1,0,6,8,10,0,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step333711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333713⟩, True.intro⟩, step333714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156633 : Forces 13 101 11 [2,1,0,6,8,10,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238329⟩, True.intro⟩, step238330⟩, step238331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238332 : Forces 13 101 12 [2,1,0,6,8,0,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step238333 : Forces 13 101 12 [2,1,11,6,8,0,10,7,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step333715 : Forces 13 101 13 [2,1,0,6,8,11,10,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333716 : Forces 13 101 13 [2,1,12,6,8,11,10,7,0,0,5,4] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step333717 : Forces 13 101 13 [2,1,0,6,8,11,10,7,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step333718 : Forces 13 101 13 [2,1,0,6,8,11,10,7,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238334 : Forces 13 101 12 [2,1,0,6,8,11,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step333715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333717⟩, step333718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238335 : Forces 13 101 12 [2,1,0,6,8,0,10,7,11,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step333719 : Forces 13 101 13 [2,1,0,6,8,0,10,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333720 : Forces 13 101 13 [2,1,12,6,8,0,10,7,0,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step333721 : Forces 13 101 13 [2,1,0,6,8,12,10,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step333722 : Forces 13 101 13 [2,1,0,6,8,0,10,7,12,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step238336 : Forces 13 101 12 [2,1,0,6,8,0,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step333719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333720⟩, True.intro⟩, True.intro⟩, step333721⟩, True.intro⟩, True.intro⟩, step333722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156634 : Forces 13 101 11 [2,1,0,6,8,0,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238333⟩, True.intro⟩, True.intro⟩, step238334⟩, True.intro⟩, True.intro⟩, step238335⟩, step238336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156635 : Forces 13 101 11 [2,1,0,6,8,0,0,7,10,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step238337 : Forces 13 101 12 [2,1,0,6,8,0,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step238338 : Forces 13 101 12 [2,1,11,6,8,0,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step238339 : Forces 13 101 12 [2,1,0,6,8,11,0,7,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step333723 : Forces 13 101 13 [2,1,0,6,8,0,11,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333724 : Forces 13 101 13 [2,1,12,6,8,0,11,7,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step396350 : Forces 13 101 14 [2,1,0,6,8,12,11,7,0,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396351 : Forces 13 101 14 [2,1,13,6,8,12,11,7,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step396352 : Forces 13 101 14 [2,1,0,6,8,12,11,7,13,10,5,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step333725 : Forces 13 101 13 [2,1,0,6,8,12,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step396350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333726 : Forces 13 101 13 [2,1,0,6,8,0,11,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step238340 : Forces 13 101 12 [2,1,0,6,8,0,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step333723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333724⟩, True.intro⟩, True.intro⟩, step333725⟩, True.intro⟩, True.intro⟩, step333726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238341 : Forces 13 101 12 [2,1,0,6,8,0,0,7,11,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x134c831439882c518828c2)] ?_
  decide +kernel

theorem step156636 : Forces 13 101 11 [2,1,0,6,8,0,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step238337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238338⟩, True.intro⟩, True.intro⟩, step238339⟩, step238340⟩, True.intro⟩, step238341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93621 : Forces 13 101 10 [2,1,0,6,8,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step156631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156632⟩, True.intro⟩, True.intro⟩, step156633⟩, step156634⟩, True.intro⟩, step156635⟩, step156636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45384 : Forces 13 101 9 [2,1,0,6,8,0,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93621
  decide +kernel

theorem step156637 : Forces 13 101 11 [2,1,0,6,0,8,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156638 : Forces 13 101 11 [2,1,10,6,0,8,0,7,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step238342 : Forces 13 101 12 [2,1,0,6,10,8,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238343 : Forces 13 101 12 [2,1,11,6,10,8,0,7,0,0,5,4] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step238344 : Forces 13 101 12 [2,1,0,6,10,8,11,7,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step238345 : Forces 13 101 12 [2,1,0,6,10,8,0,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step238346 : Forces 13 101 12 [2,1,0,6,10,8,0,7,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156639 : Forces 13 101 11 [2,1,0,6,10,8,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238344⟩, True.intro⟩, step238345⟩, step238346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238347 : Forces 13 101 12 [2,1,0,6,0,8,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step238348 : Forces 13 101 12 [2,1,11,6,0,8,10,7,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step238349 : Forces 13 101 12 [2,1,0,6,11,8,10,7,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step238350 : Forces 13 101 12 [2,1,0,6,0,8,10,7,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step333727 : Forces 13 101 13 [2,1,0,6,0,8,10,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333728 : Forces 13 101 13 [2,1,12,6,0,8,10,7,0,11,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step333729 : Forces 13 101 13 [2,1,0,6,12,8,10,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step396353 : Forces 13 101 14 [2,1,0,6,0,8,10,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step396354 : Forces 13 101 14 [2,1,13,6,0,8,10,7,12,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396355 : Forces 13 101 14 [2,1,0,6,13,8,10,7,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step333730 : Forces 13 101 13 [2,1,0,6,0,8,10,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step396353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396354⟩, True.intro⟩, step396355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238351 : Forces 13 101 12 [2,1,0,6,0,8,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step333727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333728⟩, True.intro⟩, step333729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156640 : Forces 13 101 11 [2,1,0,6,0,8,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238348⟩, True.intro⟩, step238349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238350⟩, step238351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238352 : Forces 13 101 12 [2,1,0,6,0,8,0,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238353 : Forces 13 101 12 [2,1,11,6,0,8,0,7,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step238354 : Forces 13 101 12 [2,1,0,6,11,8,0,7,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step333731 : Forces 13 101 13 [2,1,0,6,0,8,11,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333732 : Forces 13 101 13 [2,1,12,6,0,8,11,7,10,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step333733 : Forces 13 101 13 [2,1,0,6,12,8,11,7,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333734 : Forces 13 101 13 [2,1,0,6,0,8,11,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step238355 : Forces 13 101 12 [2,1,0,6,0,8,11,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step333731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333732⟩, True.intro⟩, step333733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333735 : Forces 13 101 13 [2,1,0,6,0,8,0,7,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step333736 : Forces 13 101 13 [2,1,12,6,0,8,0,7,10,11,5,4] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step333737 : Forces 13 101 13 [2,1,0,6,12,8,0,7,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step333738 : Forces 13 101 13 [2,1,0,6,0,8,12,7,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step238356 : Forces 13 101 12 [2,1,0,6,0,8,0,7,10,11,5,4] [] Required := by
  refine splitGap ?_ step333735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333736⟩, True.intro⟩, step333737⟩, True.intro⟩, step333738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156641 : Forces 13 101 11 [2,1,0,6,0,8,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step238352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238353⟩, True.intro⟩, step238354⟩, True.intro⟩, step238355⟩, True.intro⟩, True.intro⟩, step238356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238357 : Forces 13 101 12 [2,1,0,6,0,8,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238358 : Forces 13 101 12 [2,1,11,6,0,8,0,7,0,10,5,4] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61a3148),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step238359 : Forces 13 101 12 [2,1,0,6,11,8,0,7,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step238360 : Forces 13 101 12 [2,1,0,6,0,8,11,7,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step333739 : Forces 13 101 13 [2,1,0,6,0,8,0,7,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step333740 : Forces 13 101 13 [2,1,12,6,0,8,0,7,11,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step333741 : Forces 13 101 13 [2,1,0,6,12,8,0,7,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step333742 : Forces 13 101 13 [2,1,0,6,0,8,12,7,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238361 : Forces 13 101 12 [2,1,0,6,0,8,0,7,11,10,5,4] [] Required := by
  refine splitGap ?_ step333739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333740⟩, True.intro⟩, step333741⟩, True.intro⟩, step333742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156642 : Forces 13 101 11 [2,1,0,6,0,8,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step238357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238358⟩, True.intro⟩, step238359⟩, True.intro⟩, step238360⟩, True.intro⟩, step238361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93622 : Forces 13 101 10 [2,1,0,6,0,8,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step156637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156638⟩, True.intro⟩, step156639⟩, True.intro⟩, step156640⟩, True.intro⟩, step156641⟩, step156642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45385 : Forces 13 101 9 [2,1,0,6,0,8,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93622
  decide +kernel

theorem step156643 : Forces 13 101 11 [2,1,0,6,0,0,8,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156644 : Forces 13 101 11 [2,1,10,6,0,0,8,7,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step238362 : Forces 13 101 12 [2,1,0,6,10,0,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step238363 : Forces 13 101 12 [2,1,11,6,10,0,8,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step333743 : Forces 13 101 13 [2,1,0,6,10,11,8,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333744 : Forces 13 101 13 [2,1,12,6,10,11,8,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step333745 : Forces 13 101 13 [2,1,0,6,10,11,8,7,12,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step333746 : Forces 13 101 13 [2,1,0,6,10,11,8,7,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step238364 : Forces 13 101 12 [2,1,0,6,10,11,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step333743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333745⟩, step333746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333747 : Forces 13 101 13 [2,1,0,6,10,0,8,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333748 : Forces 13 101 13 [2,1,12,6,10,0,8,7,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step333749 : Forces 13 101 13 [2,1,0,6,10,12,8,7,11,0,5,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e2c518828c2),(555,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step333750 : Forces 13 101 13 [2,1,0,6,10,0,8,7,11,12,5,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step238365 : Forces 13 101 12 [2,1,0,6,10,0,8,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step333747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333748⟩, True.intro⟩, True.intro⟩, step333749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238366 : Forces 13 101 12 [2,1,0,6,10,0,8,7,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156645 : Forces 13 101 11 [2,1,0,6,10,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238363⟩, True.intro⟩, True.intro⟩, step238364⟩, True.intro⟩, True.intro⟩, step238365⟩, step238366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238367 : Forces 13 101 12 [2,1,0,6,0,10,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step238368 : Forces 13 101 12 [2,1,11,6,0,10,8,7,0,0,5,4] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step333751 : Forces 13 101 13 [2,1,0,6,11,10,8,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333752 : Forces 13 101 13 [2,1,12,6,11,10,8,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step333753 : Forces 13 101 13 [2,1,0,6,11,10,8,7,12,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step333754 : Forces 13 101 13 [2,1,0,6,11,10,8,7,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step238369 : Forces 13 101 12 [2,1,0,6,11,10,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step333751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333753⟩, step333754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238370 : Forces 13 101 12 [2,1,0,6,0,10,8,7,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step333755 : Forces 13 101 13 [2,1,0,6,0,10,8,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333756 : Forces 13 101 13 [2,1,12,6,0,10,8,7,0,11,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step333757 : Forces 13 101 13 [2,1,0,6,12,10,8,7,0,11,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step396356 : Forces 13 101 14 [2,1,0,6,0,10,8,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step396357 : Forces 13 101 14 [2,1,13,6,0,10,8,7,12,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396358 : Forces 13 101 14 [2,1,0,6,13,10,8,7,12,11,5,4] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step333758 : Forces 13 101 13 [2,1,0,6,0,10,8,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step396356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396357⟩, True.intro⟩, step396358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238371 : Forces 13 101 12 [2,1,0,6,0,10,8,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step333755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333756⟩, True.intro⟩, step333757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156646 : Forces 13 101 11 [2,1,0,6,0,10,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238368⟩, True.intro⟩, step238369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238370⟩, step238371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238372 : Forces 13 101 12 [2,1,0,6,0,0,8,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step238373 : Forces 13 101 12 [2,1,11,6,0,0,8,7,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step238374 : Forces 13 101 12 [2,1,0,6,11,0,8,7,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step333759 : Forces 13 101 13 [2,1,0,6,0,11,8,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333760 : Forces 13 101 13 [2,1,12,6,0,11,8,7,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step396359 : Forces 13 101 14 [2,1,0,6,12,11,8,7,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396360 : Forces 13 101 14 [2,1,13,6,12,11,8,7,10,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step396361 : Forces 13 101 14 [2,1,0,6,12,11,8,7,10,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step333761 : Forces 13 101 13 [2,1,0,6,12,11,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step396359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333762 : Forces 13 101 13 [2,1,0,6,0,11,8,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step238375 : Forces 13 101 12 [2,1,0,6,0,11,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step333759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333760⟩, True.intro⟩, step333761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238376 : Forces 13 101 12 [2,1,0,6,0,0,8,7,10,11,5,4] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step156647 : Forces 13 101 11 [2,1,0,6,0,0,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step238372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238373⟩, True.intro⟩, step238374⟩, step238375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156648 : Forces 13 101 11 [2,1,0,6,0,0,8,7,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step93623 : Forces 13 101 10 [2,1,0,6,0,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step156643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156644⟩, True.intro⟩, step156645⟩, step156646⟩, True.intro⟩, True.intro⟩, step156647⟩, step156648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45386 : Forces 13 101 9 [2,1,0,6,0,0,8,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93623
  decide +kernel

theorem step156649 : Forces 13 101 11 [2,1,0,6,0,0,0,7,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step156650 : Forces 13 101 11 [2,1,10,6,0,0,0,7,8,0,5,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904d13462902946),(4445,p 0x79a294a)] ?_
  decide +kernel

theorem step156651 : Forces 13 101 11 [2,1,0,6,10,0,0,7,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step238377 : Forces 13 101 12 [2,1,0,6,0,10,0,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238378 : Forces 13 101 12 [2,1,11,6,0,10,0,7,8,0,5,4] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step238379 : Forces 13 101 12 [2,1,0,6,11,10,0,7,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step333763 : Forces 13 101 13 [2,1,0,6,0,10,11,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333764 : Forces 13 101 13 [2,1,12,6,0,10,11,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step333765 : Forces 13 101 13 [2,1,0,6,12,10,11,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333766 : Forces 13 101 13 [2,1,0,6,0,10,11,7,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238380 : Forces 13 101 12 [2,1,0,6,0,10,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step333763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333764⟩, True.intro⟩, step333765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238381 : Forces 13 101 12 [2,1,0,6,0,10,0,7,8,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156652 : Forces 13 101 11 [2,1,0,6,0,10,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step238377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238378⟩, True.intro⟩, step238379⟩, True.intro⟩, step238380⟩, True.intro⟩, True.intro⟩, step238381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238382 : Forces 13 101 12 [2,1,0,6,0,0,10,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step238383 : Forces 13 101 12 [2,1,11,6,0,0,10,7,8,0,5,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step238384 : Forces 13 101 12 [2,1,0,6,11,0,10,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step333767 : Forces 13 101 13 [2,1,0,6,0,11,10,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333768 : Forces 13 101 13 [2,1,12,6,0,11,10,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step396362 : Forces 13 101 14 [2,1,0,6,12,11,10,7,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396363 : Forces 13 101 14 [2,1,13,6,12,11,10,7,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step396364 : Forces 13 101 14 [2,1,0,6,12,11,10,7,8,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step333769 : Forces 13 101 13 [2,1,0,6,12,11,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step396362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333770 : Forces 13 101 13 [2,1,0,6,0,11,10,7,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238385 : Forces 13 101 12 [2,1,0,6,0,11,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step333767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333768⟩, True.intro⟩, step333769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238386 : Forces 13 101 12 [2,1,0,6,0,0,10,7,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step156653 : Forces 13 101 11 [2,1,0,6,0,0,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step238382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238383⟩, True.intro⟩, step238384⟩, step238385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156654 : Forces 13 101 11 [2,1,0,6,0,0,0,7,8,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step93624 : Forces 13 101 10 [2,1,0,6,0,0,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step156649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156650⟩, True.intro⟩, step156651⟩, step156652⟩, step156653⟩, True.intro⟩, True.intro⟩, step156654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45387 : Forces 13 101 9 [2,1,0,6,0,0,0,7,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93624
  decide +kernel

theorem step156655 : Forces 13 101 11 [2,1,0,6,0,0,0,7,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step156656 : Forces 13 101 11 [2,1,10,6,0,0,0,7,0,8,5,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step238387 : Forces 13 101 12 [2,1,0,6,10,0,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step238388 : Forces 13 101 12 [2,1,11,6,10,0,0,7,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step333771 : Forces 13 101 13 [2,1,0,6,10,11,0,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step333772 : Forces 13 101 13 [2,1,12,6,10,11,0,7,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429209 : Forces 13 101 15 [2,1,0,6,10,11,12,7,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429210 : Forces 13 101 15 [2,1,14,6,10,11,12,7,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429211 : Forces 13 101 15 [2,1,0,6,10,11,12,7,14,8,5,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step396365 : Forces 13 101 14 [2,1,0,6,10,11,12,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step429209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333773 : Forces 13 101 13 [2,1,0,6,10,11,12,7,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396365
  decide +kernel

theorem step333774 : Forces 13 101 13 [2,1,0,6,10,11,0,7,12,8,5,4] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step238389 : Forces 13 101 12 [2,1,0,6,10,11,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step333771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333773⟩, True.intro⟩, step333774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333775 : Forces 13 101 13 [2,1,0,6,10,0,11,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333776 : Forces 13 101 13 [2,1,12,6,10,0,11,7,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429212 : Forces 13 101 15 [2,1,0,6,10,12,11,7,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429213 : Forces 13 101 15 [2,1,14,6,10,12,11,7,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429214 : Forces 13 101 15 [2,1,0,6,10,12,11,7,14,8,5,4] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step396366 : Forces 13 101 14 [2,1,0,6,10,12,11,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step429212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333777 : Forces 13 101 13 [2,1,0,6,10,12,11,7,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396366
  decide +kernel

theorem step333778 : Forces 13 101 13 [2,1,0,6,10,0,11,7,12,8,5,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step238390 : Forces 13 101 12 [2,1,0,6,10,0,11,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step333775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333776⟩, True.intro⟩, True.intro⟩, step333777⟩, True.intro⟩, True.intro⟩, step333778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238391 : Forces 13 101 12 [2,1,0,6,10,0,0,7,11,8,5,4] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step156657 : Forces 13 101 11 [2,1,0,6,10,0,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step238387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238388⟩, True.intro⟩, True.intro⟩, step238389⟩, step238390⟩, True.intro⟩, step238391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238392 : Forces 13 101 12 [2,1,0,6,0,10,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238393 : Forces 13 101 12 [2,1,11,6,0,10,0,7,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step238394 : Forces 13 101 12 [2,1,0,6,11,10,0,7,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step333779 : Forces 13 101 13 [2,1,0,6,0,10,11,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333780 : Forces 13 101 13 [2,1,12,6,0,10,11,7,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333781 : Forces 13 101 13 [2,1,0,6,12,10,11,7,0,8,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333782 : Forces 13 101 13 [2,1,0,6,0,10,11,7,12,8,5,4] [] Required := by
  refine priced 10002 [(1111,p 0x1e314824418820c2),(556,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step238395 : Forces 13 101 12 [2,1,0,6,0,10,11,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step333779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333780⟩, True.intro⟩, step333781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238396 : Forces 13 101 12 [2,1,0,6,0,10,0,7,11,8,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156658 : Forces 13 101 11 [2,1,0,6,0,10,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step238392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238393⟩, True.intro⟩, step238394⟩, True.intro⟩, step238395⟩, True.intro⟩, step238396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156659 : Forces 13 101 11 [2,1,0,6,0,0,10,7,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step156660 : Forces 13 101 11 [2,1,0,6,0,0,0,7,10,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93625 : Forces 13 101 10 [2,1,0,6,0,0,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step156655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156656⟩, True.intro⟩, step156657⟩, step156658⟩, step156659⟩, True.intro⟩, step156660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45388 : Forces 13 101 9 [2,1,0,6,0,0,0,7,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93625
  decide +kernel

theorem step20037 : Forces 13 101 8 [2,1,0,6,0,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step45382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45383⟩, True.intro⟩, step45384⟩, step45385⟩, step45386⟩, True.intro⟩, step45387⟩, step45388⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
