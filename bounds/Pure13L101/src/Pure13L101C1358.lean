import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step142313 : Forces 13 101 11 [1,4,0,7,0,0,0,3,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step142314 : Forces 13 101 11 [1,4,10,7,0,0,0,3,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step142315 : Forces 13 101 11 [1,4,0,7,10,0,0,3,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step220304 : Forces 13 101 12 [1,4,0,7,0,10,0,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220305 : Forces 13 101 12 [1,4,11,7,0,10,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step313510 : Forces 13 101 13 [1,4,0,7,11,10,0,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step313511 : Forces 13 101 13 [1,4,12,7,11,10,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step313512 : Forces 13 101 13 [1,4,0,7,11,10,12,3,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step313513 : Forces 13 101 13 [1,4,0,7,11,10,0,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220306 : Forces 13 101 12 [1,4,0,7,11,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step313510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313512⟩, True.intro⟩, step313513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313514 : Forces 13 101 13 [1,4,0,7,0,10,11,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313515 : Forces 13 101 13 [1,4,12,7,0,10,11,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step384141 : Forces 13 101 14 [1,4,0,7,12,10,11,3,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step384142 : Forces 13 101 14 [1,4,13,7,12,10,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step384143 : Forces 13 101 14 [1,4,0,7,12,10,11,3,13,9,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step313516 : Forces 13 101 13 [1,4,0,7,12,10,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step384141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313517 : Forces 13 101 13 [1,4,0,7,0,10,11,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220307 : Forces 13 101 12 [1,4,0,7,0,10,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step313514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313515⟩, True.intro⟩, step313516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220308 : Forces 13 101 12 [1,4,0,7,0,10,0,3,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142316 : Forces 13 101 11 [1,4,0,7,0,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step220304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220305⟩, True.intro⟩, step220306⟩, True.intro⟩, step220307⟩, True.intro⟩, step220308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220309 : Forces 13 101 12 [1,4,0,7,0,0,10,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step220310 : Forces 13 101 12 [1,4,11,7,0,0,10,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step313518 : Forces 13 101 13 [1,4,0,7,11,0,10,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313519 : Forces 13 101 13 [1,4,12,7,11,0,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step422060 : Forces 13 101 15 [1,4,0,7,11,12,10,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422061 : Forces 13 101 15 [1,4,14,7,11,12,10,3,0,9,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step422062 : Forces 13 101 15 [1,4,0,7,11,12,10,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384144 : Forces 13 101 14 [1,4,0,7,11,12,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step422060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313520 : Forces 13 101 13 [1,4,0,7,11,12,10,3,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step384144
  decide +kernel

theorem step313521 : Forces 13 101 13 [1,4,0,7,11,0,10,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220311 : Forces 13 101 12 [1,4,0,7,11,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step313518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313519⟩, True.intro⟩, True.intro⟩, step313520⟩, True.intro⟩, True.intro⟩, step313521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313522 : Forces 13 101 13 [1,4,0,7,0,11,10,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313523 : Forces 13 101 13 [1,4,12,7,0,11,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step422063 : Forces 13 101 15 [1,4,0,7,12,11,10,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422064 : Forces 13 101 15 [1,4,14,7,12,11,10,3,0,9,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step422065 : Forces 13 101 15 [1,4,0,7,12,11,10,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384145 : Forces 13 101 14 [1,4,0,7,12,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step422063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313524 : Forces 13 101 13 [1,4,0,7,12,11,10,3,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step384145
  decide +kernel

theorem step313525 : Forces 13 101 13 [1,4,0,7,0,11,10,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220312 : Forces 13 101 12 [1,4,0,7,0,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step313522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313523⟩, True.intro⟩, step313524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220313 : Forces 13 101 12 [1,4,0,7,0,0,10,3,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step142317 : Forces 13 101 11 [1,4,0,7,0,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step220309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220310⟩, True.intro⟩, step220311⟩, step220312⟩, True.intro⟩, True.intro⟩, step220313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142318 : Forces 13 101 11 [1,4,0,7,0,0,0,3,10,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step81568 : Forces 13 101 10 [1,4,0,7,0,0,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step142313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142314⟩, True.intro⟩, step142315⟩, step142316⟩, step142317⟩, True.intro⟩, step142318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81569 : Forces 13 101 10 [1,4,0,0,7,0,0,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step142319 : Forces 13 101 11 [1,4,9,0,7,0,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step142320 : Forces 13 101 11 [1,4,9,10,7,0,0,3,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a089a318a),(1,p 0x154c94a089a318a)] ?_
  decide +kernel

theorem step220314 : Forces 13 101 12 [1,4,9,0,7,10,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step313526 : Forces 13 101 13 [1,4,9,11,7,10,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step313527 : Forces 13 101 13 [1,4,9,11,7,10,12,3,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step313528 : Forces 13 101 13 [1,4,9,11,7,10,0,3,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step313529 : Forces 13 101 13 [1,4,9,11,7,10,0,3,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step220315 : Forces 13 101 12 [1,4,9,11,7,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313527⟩, True.intro⟩, step313528⟩, step313529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220316 : Forces 13 101 12 [1,4,9,0,7,10,11,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step220317 : Forces 13 101 12 [1,4,9,0,7,10,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step220318 : Forces 13 101 12 [1,4,9,0,7,10,0,3,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step142321 : Forces 13 101 11 [1,4,9,0,7,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220315⟩, True.intro⟩, True.intro⟩, step220316⟩, True.intro⟩, step220317⟩, step220318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142322 : Forces 13 101 11 [1,4,9,0,7,0,10,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step142323 : Forces 13 101 11 [1,4,9,0,7,0,0,3,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step142324 : Forces 13 101 11 [1,4,9,0,7,0,0,3,0,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step81570 : Forces 13 101 10 [1,4,9,0,7,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142320⟩, True.intro⟩, step142321⟩, step142322⟩, True.intro⟩, step142323⟩, step142324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142325 : Forces 13 101 11 [1,4,0,9,7,0,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step220319 : Forces 13 101 12 [1,4,10,9,7,0,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step220320 : Forces 13 101 12 [1,4,10,9,7,11,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(909,p 0x1964c4a0992730839439c8),(455,p 0x65325282241cc)] ?_
  decide +kernel

theorem step220321 : Forces 13 101 12 [1,4,10,9,7,0,11,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step220322 : Forces 13 101 12 [1,4,10,9,7,0,0,3,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step220323 : Forces 13 101 12 [1,4,10,9,7,0,0,3,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step142326 : Forces 13 101 11 [1,4,10,9,7,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220320⟩, step220321⟩, True.intro⟩, step220322⟩, step220323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220324 : Forces 13 101 12 [1,4,0,9,7,10,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step220325 : Forces 13 101 12 [1,4,11,9,7,10,0,3,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step313530 : Forces 13 101 13 [1,4,0,9,7,10,11,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313531 : Forces 13 101 13 [1,4,12,9,7,10,11,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step313532 : Forces 13 101 13 [1,4,0,9,7,10,11,3,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step384146 : Forces 13 101 14 [1,4,0,9,7,10,11,3,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step384147 : Forces 13 101 14 [1,4,13,9,7,10,11,3,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step384148 : Forces 13 101 14 [1,4,0,9,7,10,11,3,13,12,6,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step313533 : Forces 13 101 13 [1,4,0,9,7,10,11,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step384146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220326 : Forces 13 101 12 [1,4,0,9,7,10,11,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313532⟩, step313533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313534 : Forces 13 101 13 [1,4,0,9,7,10,0,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313535 : Forces 13 101 13 [1,4,12,9,7,10,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step313536 : Forces 13 101 13 [1,4,0,9,7,10,12,3,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step313537 : Forces 13 101 13 [1,4,0,9,7,10,0,3,11,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step220327 : Forces 13 101 12 [1,4,0,9,7,10,0,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313536⟩, True.intro⟩, True.intro⟩, step313537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220328 : Forces 13 101 12 [1,4,0,9,7,10,0,3,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step142327 : Forces 13 101 11 [1,4,0,9,7,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220326⟩, True.intro⟩, step220327⟩, step220328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220329 : Forces 13 101 12 [1,4,0,9,7,0,10,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step220330 : Forces 13 101 12 [1,4,11,9,7,0,10,3,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step313538 : Forces 13 101 13 [1,4,0,9,7,11,10,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313539 : Forces 13 101 13 [1,4,12,9,7,11,10,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step313540 : Forces 13 101 13 [1,4,0,9,7,11,10,3,12,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step313541 : Forces 13 101 13 [1,4,0,9,7,11,10,3,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step220331 : Forces 13 101 12 [1,4,0,9,7,11,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313540⟩, step313541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313542 : Forces 13 101 13 [1,4,0,9,7,0,10,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step313543 : Forces 13 101 13 [1,4,12,9,7,0,10,3,11,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step313544 : Forces 13 101 13 [1,4,0,9,7,12,10,3,11,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step313545 : Forces 13 101 13 [1,4,0,9,7,0,10,3,11,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step220332 : Forces 13 101 12 [1,4,0,9,7,0,10,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313543⟩, True.intro⟩, True.intro⟩, step313544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313546 : Forces 13 101 13 [1,4,0,9,7,0,10,3,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313547 : Forces 13 101 13 [1,4,12,9,7,0,10,3,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step313548 : Forces 13 101 13 [1,4,0,9,7,12,10,3,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step313549 : Forces 13 101 13 [1,4,0,9,7,0,10,3,12,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step220333 : Forces 13 101 12 [1,4,0,9,7,0,10,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step313546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313547⟩, True.intro⟩, True.intro⟩, step313548⟩, True.intro⟩, True.intro⟩, step313549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142328 : Forces 13 101 11 [1,4,0,9,7,0,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220330⟩, True.intro⟩, True.intro⟩, step220331⟩, True.intro⟩, True.intro⟩, step220332⟩, step220333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220334 : Forces 13 101 12 [1,4,0,9,7,0,0,3,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step220335 : Forces 13 101 12 [1,4,11,9,7,0,0,3,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step313550 : Forces 13 101 13 [1,4,0,9,7,11,0,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313551 : Forces 13 101 13 [1,4,12,9,7,11,0,3,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step313552 : Forces 13 101 13 [1,4,0,9,7,11,12,3,10,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step313553 : Forces 13 101 13 [1,4,0,9,7,11,0,3,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step220336 : Forces 13 101 12 [1,4,0,9,7,11,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313552⟩, True.intro⟩, True.intro⟩, step313553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313554 : Forces 13 101 13 [1,4,0,9,7,0,11,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step313555 : Forces 13 101 13 [1,4,12,9,7,0,11,3,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step313556 : Forces 13 101 13 [1,4,0,9,7,12,11,3,10,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step313557 : Forces 13 101 13 [1,4,0,9,7,0,11,3,10,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831431882c518828c2)] ?_
  decide +kernel

theorem step220337 : Forces 13 101 12 [1,4,0,9,7,0,11,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313555⟩, True.intro⟩, True.intro⟩, step313556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313558 : Forces 13 101 13 [1,4,0,9,7,0,0,3,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step313559 : Forces 13 101 13 [1,4,12,9,7,0,0,3,10,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step313560 : Forces 13 101 13 [1,4,0,9,7,12,0,3,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step313561 : Forces 13 101 13 [1,4,0,9,7,0,12,3,10,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831431882c518828c2)] ?_
  decide +kernel

theorem step220338 : Forces 13 101 12 [1,4,0,9,7,0,0,3,10,11,6,2] [] Required := by
  refine splitGap ?_ step313558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313559⟩, True.intro⟩, True.intro⟩, step313560⟩, step313561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142329 : Forces 13 101 11 [1,4,0,9,7,0,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step220334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220335⟩, True.intro⟩, True.intro⟩, step220336⟩, step220337⟩, True.intro⟩, True.intro⟩, step220338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142330 : Forces 13 101 11 [1,4,0,9,7,0,0,3,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step81571 : Forces 13 101 10 [1,4,0,9,7,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142326⟩, True.intro⟩, True.intro⟩, step142327⟩, step142328⟩, True.intro⟩, step142329⟩, step142330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142331 : Forces 13 101 11 [1,4,0,0,7,9,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220339 : Forces 13 101 12 [1,4,10,0,7,9,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step313562 : Forces 13 101 13 [1,4,10,11,7,9,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step313563 : Forces 13 101 13 [1,4,10,11,7,9,12,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step313564 : Forces 13 101 13 [1,4,10,11,7,9,0,3,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step313565 : Forces 13 101 13 [1,4,10,11,7,9,0,3,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step220340 : Forces 13 101 12 [1,4,10,11,7,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313563⟩, True.intro⟩, step313564⟩, step313565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220341 : Forces 13 101 12 [1,4,10,0,7,9,11,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step220342 : Forces 13 101 12 [1,4,10,0,7,9,0,3,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step313566 : Forces 13 101 13 [1,4,10,0,7,9,0,3,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step313567 : Forces 13 101 13 [1,4,10,12,7,9,0,3,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step313568 : Forces 13 101 13 [1,4,10,0,7,9,12,3,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step313569 : Forces 13 101 13 [1,4,10,0,7,9,0,3,12,11,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step220343 : Forces 13 101 12 [1,4,10,0,7,9,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step313566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313567⟩, True.intro⟩, True.intro⟩, step313568⟩, True.intro⟩, step313569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142332 : Forces 13 101 11 [1,4,10,0,7,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220340⟩, True.intro⟩, True.intro⟩, step220341⟩, True.intro⟩, step220342⟩, step220343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220344 : Forces 13 101 12 [1,4,0,10,7,9,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step220345 : Forces 13 101 12 [1,4,11,10,7,9,0,3,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step313570 : Forces 13 101 13 [1,4,0,10,7,9,11,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313571 : Forces 13 101 13 [1,4,12,10,7,9,11,3,0,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step313572 : Forces 13 101 13 [1,4,0,10,7,9,11,3,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step313573 : Forces 13 101 13 [1,4,0,10,7,9,11,3,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step220346 : Forces 13 101 12 [1,4,0,10,7,9,11,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313572⟩, step313573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313574 : Forces 13 101 13 [1,4,0,10,7,9,0,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313575 : Forces 13 101 13 [1,4,12,10,7,9,0,3,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step313576 : Forces 13 101 13 [1,4,0,10,7,9,12,3,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step313577 : Forces 13 101 13 [1,4,0,10,7,9,0,3,11,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step220347 : Forces 13 101 12 [1,4,0,10,7,9,0,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313576⟩, True.intro⟩, True.intro⟩, step313577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220348 : Forces 13 101 12 [1,4,0,10,7,9,0,3,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step142333 : Forces 13 101 11 [1,4,0,10,7,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220346⟩, True.intro⟩, step220347⟩, step220348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220349 : Forces 13 101 12 [1,4,0,0,7,9,10,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step220350 : Forces 13 101 12 [1,4,11,0,7,9,10,3,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step313578 : Forces 13 101 13 [1,4,0,11,7,9,10,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313579 : Forces 13 101 13 [1,4,12,11,7,9,10,3,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step313580 : Forces 13 101 13 [1,4,0,11,7,9,10,3,12,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step313581 : Forces 13 101 13 [1,4,0,11,7,9,10,3,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step220351 : Forces 13 101 12 [1,4,0,11,7,9,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313580⟩, step313581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313582 : Forces 13 101 13 [1,4,0,0,7,9,10,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step313583 : Forces 13 101 13 [1,4,12,0,7,9,10,3,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step313584 : Forces 13 101 13 [1,4,0,12,7,9,10,3,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step313585 : Forces 13 101 13 [1,4,0,0,7,9,10,3,11,12,6,2] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step220352 : Forces 13 101 12 [1,4,0,0,7,9,10,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313583⟩, step313584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220353 : Forces 13 101 12 [1,4,0,0,7,9,10,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step142334 : Forces 13 101 11 [1,4,0,0,7,9,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220350⟩, step220351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220352⟩, step220353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220354 : Forces 13 101 12 [1,4,0,0,7,9,0,3,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step220355 : Forces 13 101 12 [1,4,11,0,7,9,0,3,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step313586 : Forces 13 101 13 [1,4,0,11,7,9,0,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313587 : Forces 13 101 13 [1,4,12,11,7,9,0,3,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step313588 : Forces 13 101 13 [1,4,0,11,7,9,12,3,10,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step313589 : Forces 13 101 13 [1,4,0,11,7,9,0,3,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step220356 : Forces 13 101 12 [1,4,0,11,7,9,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313588⟩, True.intro⟩, True.intro⟩, step313589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313590 : Forces 13 101 13 [1,4,0,0,7,9,11,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step313591 : Forces 13 101 13 [1,4,12,0,7,9,11,3,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step313592 : Forces 13 101 13 [1,4,0,12,7,9,11,3,10,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step313593 : Forces 13 101 13 [1,4,0,0,7,9,11,3,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step220357 : Forces 13 101 12 [1,4,0,0,7,9,11,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313591⟩, step313592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313594 : Forces 13 101 13 [1,4,0,0,7,9,0,3,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step313595 : Forces 13 101 13 [1,4,12,0,7,9,0,3,10,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step313596 : Forces 13 101 13 [1,4,0,12,7,9,0,3,10,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step313597 : Forces 13 101 13 [1,4,0,0,7,9,12,3,10,11,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step220358 : Forces 13 101 12 [1,4,0,0,7,9,0,3,10,11,6,2] [] Required := by
  refine splitGap ?_ step313594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313595⟩, step313596⟩, True.intro⟩, True.intro⟩, step313597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142335 : Forces 13 101 11 [1,4,0,0,7,9,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step220354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220355⟩, step220356⟩, True.intro⟩, True.intro⟩, step220357⟩, True.intro⟩, True.intro⟩, step220358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142336 : Forces 13 101 11 [1,4,0,0,7,9,0,3,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step81572 : Forces 13 101 10 [1,4,0,0,7,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142332⟩, step142333⟩, True.intro⟩, True.intro⟩, step142334⟩, True.intro⟩, step142335⟩, step142336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142337 : Forces 13 101 11 [1,4,0,0,7,0,9,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220359 : Forces 13 101 12 [1,4,10,0,7,0,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step384149 : Forces 13 101 14 [1,4,10,11,7,0,9,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384150 : Forces 13 101 14 [1,4,10,11,7,13,9,3,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step384151 : Forces 13 101 14 [1,4,10,11,7,0,9,3,13,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step384152 : Forces 13 101 14 [1,4,10,11,7,0,9,3,0,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step313598 : Forces 13 101 13 [1,4,10,11,7,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384150⟩, True.intro⟩, True.intro⟩, step384151⟩, step384152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220360 : Forces 13 101 12 [1,4,10,11,7,0,9,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313598
  decide +kernel

theorem step384153 : Forces 13 101 14 [1,4,10,0,7,11,9,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step384154 : Forces 13 101 14 [1,4,10,13,7,11,9,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step384155 : Forces 13 101 14 [1,4,10,0,7,11,9,3,13,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step384156 : Forces 13 101 14 [1,4,10,0,7,11,9,3,0,13,6,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step313599 : Forces 13 101 13 [1,4,10,0,7,11,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384155⟩, step384156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220361 : Forces 13 101 12 [1,4,10,0,7,11,9,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313599
  decide +kernel

theorem step220362 : Forces 13 101 12 [1,4,10,0,7,0,9,3,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step384157 : Forces 13 101 14 [1,4,10,0,7,0,9,3,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step447612 : Forces 13 101 17 [1,4,10,13,7,0,9,3,0,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447613 : Forces 13 101 17 [1,4,10,13,7,16,9,3,0,11,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step447614 : Forces 13 101 17 [1,4,10,13,7,0,9,3,16,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step440170 : Forces 13 101 16 [1,4,10,13,7,0,9,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step447612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447613⟩, True.intro⟩, True.intro⟩, step447614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422066 : Forces 13 101 15 [1,4,10,13,7,0,9,3,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step440170
  decide +kernel

theorem step384158 : Forces 13 101 14 [1,4,10,13,7,0,9,3,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step422066
  decide +kernel

theorem step447615 : Forces 13 101 17 [1,4,10,0,7,13,9,3,0,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step450733 : Forces 13 101 19 [1,4,10,16,7,13,9,3,0,11,6,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450734 : Forces 13 101 19 [1,4,10,16,7,13,9,3,18,11,6,2] [] Required := by
  refine collision 1 5 8 12 37 ?_
  decide +kernel

theorem step450073 : Forces 13 101 18 [1,4,10,16,7,13,9,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step450733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447616 : Forces 13 101 17 [1,4,10,16,7,13,9,3,0,11,6,2] [] Required := by
  refine advance 9 11 ?_ step450073
  decide +kernel

theorem step447617 : Forces 13 101 17 [1,4,10,0,7,13,9,3,16,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step440171 : Forces 13 101 16 [1,4,10,0,7,13,9,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step447615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422067 : Forces 13 101 15 [1,4,10,0,7,13,9,3,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step440171
  decide +kernel

theorem step384159 : Forces 13 101 14 [1,4,10,0,7,13,9,3,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step422067
  decide +kernel

theorem step384160 : Forces 13 101 14 [1,4,10,0,7,0,9,3,13,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step313600 : Forces 13 101 13 [1,4,10,0,7,0,9,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step384157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384158⟩, True.intro⟩, step384159⟩, True.intro⟩, True.intro⟩, step384160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220363 : Forces 13 101 12 [1,4,10,0,7,0,9,3,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step313600
  decide +kernel

theorem step142338 : Forces 13 101 11 [1,4,10,0,7,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220360⟩, True.intro⟩, step220361⟩, True.intro⟩, True.intro⟩, step220362⟩, step220363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220364 : Forces 13 101 12 [1,4,0,10,7,0,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384161 : Forces 13 101 14 [1,4,11,10,7,0,9,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384162 : Forces 13 101 14 [1,4,11,10,7,13,9,3,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step384163 : Forces 13 101 14 [1,4,11,10,7,0,9,3,13,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step384164 : Forces 13 101 14 [1,4,11,10,7,0,9,3,0,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step313601 : Forces 13 101 13 [1,4,11,10,7,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384162⟩, True.intro⟩, True.intro⟩, step384163⟩, step384164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220365 : Forces 13 101 12 [1,4,11,10,7,0,9,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313601
  decide +kernel

theorem step384165 : Forces 13 101 14 [1,4,0,10,7,11,9,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384166 : Forces 13 101 14 [1,4,13,10,7,11,9,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step422068 : Forces 13 101 15 [1,4,0,10,7,11,9,3,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422069 : Forces 13 101 15 [1,4,14,10,7,11,9,3,13,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step422070 : Forces 13 101 15 [1,4,0,10,7,11,9,3,13,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step384167 : Forces 13 101 14 [1,4,0,10,7,11,9,3,13,0,6,2] [] Required := by
  refine splitGap ?_ step422068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422071 : Forces 13 101 15 [1,4,0,10,7,11,9,3,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422072 : Forces 13 101 15 [1,4,14,10,7,11,9,3,0,13,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step422073 : Forces 13 101 15 [1,4,0,10,7,11,9,3,14,13,6,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step384168 : Forces 13 101 14 [1,4,0,10,7,11,9,3,0,13,6,2] [] Required := by
  refine splitGap ?_ step422071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313602 : Forces 13 101 13 [1,4,0,10,7,11,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384167⟩, step384168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220366 : Forces 13 101 12 [1,4,0,10,7,11,9,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313602
  decide +kernel

theorem step384169 : Forces 13 101 14 [1,4,0,10,7,0,9,3,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step384170 : Forces 13 101 14 [1,4,13,10,7,0,9,3,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step440172 : Forces 13 101 16 [1,4,0,10,7,13,9,3,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440173 : Forces 13 101 16 [1,4,15,10,7,13,9,3,11,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step440174 : Forces 13 101 16 [1,4,0,10,7,13,9,3,11,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step422074 : Forces 13 101 15 [1,4,0,10,7,13,9,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step440172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384171 : Forces 13 101 14 [1,4,0,10,7,13,9,3,11,0,6,2] [] Required := by
  refine advance 7 9 ?_ step422074
  decide +kernel

theorem step384172 : Forces 13 101 14 [1,4,0,10,7,0,9,3,11,13,6,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step313603 : Forces 13 101 13 [1,4,0,10,7,0,9,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step384169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384170⟩, True.intro⟩, True.intro⟩, step384171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220367 : Forces 13 101 12 [1,4,0,10,7,0,9,3,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313603
  decide +kernel

theorem step220368 : Forces 13 101 12 [1,4,0,10,7,0,9,3,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step142339 : Forces 13 101 11 [1,4,0,10,7,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220365⟩, True.intro⟩, True.intro⟩, step220366⟩, True.intro⟩, True.intro⟩, step220367⟩, step220368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220369 : Forces 13 101 12 [1,4,0,0,7,10,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step384173 : Forces 13 101 14 [1,4,11,0,7,10,9,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step384174 : Forces 13 101 14 [1,4,11,13,7,10,9,3,0,0,6,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step384175 : Forces 13 101 14 [1,4,11,0,7,10,9,3,13,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step384176 : Forces 13 101 14 [1,4,11,0,7,10,9,3,0,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step313604 : Forces 13 101 13 [1,4,11,0,7,10,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384175⟩, step384176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220370 : Forces 13 101 12 [1,4,11,0,7,10,9,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313604
  decide +kernel

theorem step384177 : Forces 13 101 14 [1,4,0,11,7,10,9,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384178 : Forces 13 101 14 [1,4,13,11,7,10,9,3,0,0,6,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step422075 : Forces 13 101 15 [1,4,0,11,7,10,9,3,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422076 : Forces 13 101 15 [1,4,14,11,7,10,9,3,13,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step422077 : Forces 13 101 15 [1,4,0,11,7,10,9,3,13,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step384179 : Forces 13 101 14 [1,4,0,11,7,10,9,3,13,0,6,2] [] Required := by
  refine splitGap ?_ step422075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384180 : Forces 13 101 14 [1,4,0,11,7,10,9,3,0,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step313605 : Forces 13 101 13 [1,4,0,11,7,10,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384179⟩, step384180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220371 : Forces 13 101 12 [1,4,0,11,7,10,9,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313605
  decide +kernel

theorem step384181 : Forces 13 101 14 [1,4,0,0,7,10,9,3,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step384182 : Forces 13 101 14 [1,4,13,0,7,10,9,3,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step440175 : Forces 13 101 16 [1,4,0,13,7,10,9,3,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440176 : Forces 13 101 16 [1,4,15,13,7,10,9,3,11,0,6,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step440177 : Forces 13 101 16 [1,4,0,13,7,10,9,3,11,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step422078 : Forces 13 101 15 [1,4,0,13,7,10,9,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step440175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384183 : Forces 13 101 14 [1,4,0,13,7,10,9,3,11,0,6,2] [] Required := by
  refine advance 7 9 ?_ step422078
  decide +kernel

theorem step384184 : Forces 13 101 14 [1,4,0,0,7,10,9,3,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step313606 : Forces 13 101 13 [1,4,0,0,7,10,9,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step384181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384182⟩, step384183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220372 : Forces 13 101 12 [1,4,0,0,7,10,9,3,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313606
  decide +kernel

theorem step220373 : Forces 13 101 12 [1,4,0,0,7,10,9,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step142340 : Forces 13 101 11 [1,4,0,0,7,10,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220370⟩, step220371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220372⟩, step220373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220374 : Forces 13 101 12 [1,4,0,0,7,0,9,3,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step220375 : Forces 13 101 12 [1,4,11,0,7,0,9,3,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step422079 : Forces 13 101 15 [1,4,0,11,7,0,9,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step422080 : Forces 13 101 15 [1,4,14,11,7,0,9,3,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440178 : Forces 13 101 16 [1,4,0,11,7,14,9,3,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440179 : Forces 13 101 16 [1,4,15,11,7,14,9,3,10,0,6,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step440180 : Forces 13 101 16 [1,4,0,11,7,14,9,3,10,15,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step422081 : Forces 13 101 15 [1,4,0,11,7,14,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step440178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422082 : Forces 13 101 15 [1,4,0,11,7,0,9,3,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384185 : Forces 13 101 14 [1,4,0,11,7,0,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422080⟩, True.intro⟩, True.intro⟩, step422081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313607 : Forces 13 101 13 [1,4,0,11,7,0,9,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384185
  decide +kernel

theorem step220376 : Forces 13 101 12 [1,4,0,11,7,0,9,3,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313607
  decide +kernel

theorem step422083 : Forces 13 101 15 [1,4,0,0,7,11,9,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step422084 : Forces 13 101 15 [1,4,14,0,7,11,9,3,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step440181 : Forces 13 101 16 [1,4,0,14,7,11,9,3,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440182 : Forces 13 101 16 [1,4,15,14,7,11,9,3,10,0,6,2] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step440183 : Forces 13 101 16 [1,4,0,14,7,11,9,3,10,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step422085 : Forces 13 101 15 [1,4,0,14,7,11,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step440181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422086 : Forces 13 101 15 [1,4,0,0,7,11,9,3,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384186 : Forces 13 101 14 [1,4,0,0,7,11,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422084⟩, step422085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313608 : Forces 13 101 13 [1,4,0,0,7,11,9,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384186
  decide +kernel

theorem step220377 : Forces 13 101 12 [1,4,0,0,7,11,9,3,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313608
  decide +kernel

theorem step220378 : Forces 13 101 12 [1,4,0,0,7,0,9,3,10,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step142341 : Forces 13 101 11 [1,4,0,0,7,0,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step220374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220375⟩, step220376⟩, True.intro⟩, step220377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220379 : Forces 13 101 12 [1,4,0,0,7,0,9,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220380 : Forces 13 101 12 [1,4,11,0,7,0,9,3,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step220381 : Forces 13 101 12 [1,4,0,11,7,0,9,3,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step220382 : Forces 13 101 12 [1,4,0,0,7,11,9,3,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step220383 : Forces 13 101 12 [1,4,0,0,7,0,9,3,11,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step142342 : Forces 13 101 11 [1,4,0,0,7,0,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step220379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220380⟩, step220381⟩, True.intro⟩, step220382⟩, True.intro⟩, True.intro⟩, step220383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81573 : Forces 13 101 10 [1,4,0,0,7,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142338⟩, step142339⟩, True.intro⟩, step142340⟩, True.intro⟩, True.intro⟩, step142341⟩, step142342⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
