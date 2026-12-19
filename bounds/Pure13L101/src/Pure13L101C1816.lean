import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45256 : Forces 13 101 9 [2,1,0,0,0,6,0,0,0,5,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45257 : Forces 13 101 9 [2,1,8,0,0,6,0,0,0,5,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step93341 : Forces 13 101 10 [2,1,0,8,0,6,0,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93342 : Forces 13 101 10 [2,1,9,8,0,6,0,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156273 : Forces 13 101 11 [2,1,0,8,9,6,0,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step156274 : Forces 13 101 11 [2,1,10,8,9,6,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156275 : Forces 13 101 11 [2,1,0,8,9,6,10,0,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step396020 : Forces 13 101 14 [2,1,0,8,9,6,0,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396021 : Forces 13 101 14 [2,1,13,8,9,6,0,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396022 : Forces 13 101 14 [2,1,0,8,9,6,13,10,0,5,7,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step396023 : Forces 13 101 14 [2,1,0,8,9,6,0,10,13,5,7,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step333385 : Forces 13 101 13 [2,1,0,8,9,6,0,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step396020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396022⟩, True.intro⟩, step396023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238092 : Forces 13 101 12 [2,1,0,8,9,6,0,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333385
  decide +kernel

theorem step156276 : Forces 13 101 11 [2,1,0,8,9,6,0,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238092
  decide +kernel

theorem step156277 : Forces 13 101 11 [2,1,0,8,9,6,0,0,10,5,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step93343 : Forces 13 101 10 [2,1,0,8,9,6,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156275⟩, step156276⟩, step156277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156278 : Forces 13 101 11 [2,1,0,8,0,6,9,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156279 : Forces 13 101 11 [2,1,10,8,0,6,9,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156280 : Forces 13 101 11 [2,1,0,8,10,6,9,0,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step396024 : Forces 13 101 14 [2,1,0,8,0,6,9,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396025 : Forces 13 101 14 [2,1,13,8,0,6,9,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396026 : Forces 13 101 14 [2,1,0,8,13,6,9,10,0,5,7,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step396027 : Forces 13 101 14 [2,1,0,8,0,6,9,10,13,5,7,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step333386 : Forces 13 101 13 [2,1,0,8,0,6,9,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step396024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396025⟩, True.intro⟩, step396026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238093 : Forces 13 101 12 [2,1,0,8,0,6,9,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333386
  decide +kernel

theorem step156281 : Forces 13 101 11 [2,1,0,8,0,6,9,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238093
  decide +kernel

theorem step156282 : Forces 13 101 11 [2,1,0,8,0,6,9,0,10,5,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step93344 : Forces 13 101 10 [2,1,0,8,0,6,9,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156279⟩, True.intro⟩, step156280⟩, True.intro⟩, True.intro⟩, step156281⟩, step156282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156283 : Forces 13 101 11 [2,1,0,8,0,6,0,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156284 : Forces 13 101 11 [2,1,10,8,0,6,0,9,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156285 : Forces 13 101 11 [2,1,0,8,10,6,0,9,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step156286 : Forces 13 101 11 [2,1,0,8,0,6,10,9,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step156287 : Forces 13 101 11 [2,1,0,8,0,6,0,9,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93345 : Forces 13 101 10 [2,1,0,8,0,6,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step156283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156284⟩, True.intro⟩, step156285⟩, True.intro⟩, step156286⟩, True.intro⟩, step156287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93346 : Forces 13 101 10 [2,1,0,8,0,6,0,0,9,5,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step45258 : Forces 13 101 9 [2,1,0,8,0,6,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step93341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93342⟩, True.intro⟩, step93343⟩, True.intro⟩, step93344⟩, step93345⟩, step93346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93347 : Forces 13 101 10 [2,1,0,0,8,6,0,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step93348 : Forces 13 101 10 [2,1,9,0,8,6,0,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156288 : Forces 13 101 11 [2,1,0,9,8,6,0,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step156289 : Forces 13 101 11 [2,1,10,9,8,6,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156290 : Forces 13 101 11 [2,1,0,9,8,6,10,0,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step396028 : Forces 13 101 14 [2,1,0,9,8,6,0,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396029 : Forces 13 101 14 [2,1,13,9,8,6,0,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396030 : Forces 13 101 14 [2,1,0,9,8,6,13,10,0,5,7,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step396031 : Forces 13 101 14 [2,1,0,9,8,6,0,10,13,5,7,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step333387 : Forces 13 101 13 [2,1,0,9,8,6,0,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step396028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396030⟩, True.intro⟩, step396031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238094 : Forces 13 101 12 [2,1,0,9,8,6,0,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333387
  decide +kernel

theorem step156291 : Forces 13 101 11 [2,1,0,9,8,6,0,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238094
  decide +kernel

theorem step156292 : Forces 13 101 11 [2,1,0,9,8,6,0,0,10,5,7,4] [] Required := by
  refine priced 3 [(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step93349 : Forces 13 101 10 [2,1,0,9,8,6,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156290⟩, step156291⟩, step156292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93350 : Forces 13 101 10 [2,1,0,0,8,6,9,0,0,5,7,4] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step156293 : Forces 13 101 11 [2,1,0,0,8,6,0,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156294 : Forces 13 101 11 [2,1,10,0,8,6,0,9,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396032 : Forces 13 101 14 [2,1,0,10,8,6,0,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396033 : Forces 13 101 14 [2,1,13,10,8,6,0,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443282 : Forces 13 101 16 [2,1,0,10,8,6,13,9,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443283 : Forces 13 101 16 [2,1,15,10,8,6,13,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443284 : Forces 13 101 16 [2,1,0,10,8,6,13,9,15,5,7,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step429099 : Forces 13 101 15 [2,1,0,10,8,6,13,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step443282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396034 : Forces 13 101 14 [2,1,0,10,8,6,13,9,0,5,7,4] [] Required := by
  refine advance 4 6 ?_ step429099
  decide +kernel

theorem step396035 : Forces 13 101 14 [2,1,0,10,8,6,0,9,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step333388 : Forces 13 101 13 [2,1,0,10,8,6,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step396032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396034⟩, True.intro⟩, step396035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238095 : Forces 13 101 12 [2,1,0,10,8,6,0,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333388
  decide +kernel

theorem step156295 : Forces 13 101 11 [2,1,0,10,8,6,0,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238095
  decide +kernel

theorem step156296 : Forces 13 101 11 [2,1,0,0,8,6,10,9,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step156297 : Forces 13 101 11 [2,1,0,0,8,6,0,9,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step93351 : Forces 13 101 10 [2,1,0,0,8,6,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step156293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156294⟩, step156295⟩, True.intro⟩, True.intro⟩, step156296⟩, True.intro⟩, step156297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93352 : Forces 13 101 10 [2,1,0,0,8,6,0,0,9,5,7,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step45259 : Forces 13 101 9 [2,1,0,0,8,6,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step93347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93348⟩, step93349⟩, True.intro⟩, True.intro⟩, step93350⟩, step93351⟩, step93352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93353 : Forces 13 101 10 [2,1,0,0,0,6,8,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step93354 : Forces 13 101 10 [2,1,9,0,0,6,8,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156298 : Forces 13 101 11 [2,1,0,9,0,6,8,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156299 : Forces 13 101 11 [2,1,10,9,0,6,8,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156300 : Forces 13 101 11 [2,1,0,9,10,6,8,0,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step396036 : Forces 13 101 14 [2,1,0,9,0,6,8,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396037 : Forces 13 101 14 [2,1,13,9,0,6,8,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443285 : Forces 13 101 16 [2,1,0,9,13,6,8,10,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443286 : Forces 13 101 16 [2,1,15,9,13,6,8,10,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443287 : Forces 13 101 16 [2,1,0,9,13,6,8,10,15,5,7,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step429100 : Forces 13 101 15 [2,1,0,9,13,6,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step443285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396038 : Forces 13 101 14 [2,1,0,9,13,6,8,10,0,5,7,4] [] Required := by
  refine advance 5 7 ?_ step429100
  decide +kernel

theorem step396039 : Forces 13 101 14 [2,1,0,9,0,6,8,10,13,5,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step333389 : Forces 13 101 13 [2,1,0,9,0,6,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step396036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396037⟩, True.intro⟩, step396038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238096 : Forces 13 101 12 [2,1,0,9,0,6,8,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333389
  decide +kernel

theorem step156301 : Forces 13 101 11 [2,1,0,9,0,6,8,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238096
  decide +kernel

theorem step156302 : Forces 13 101 11 [2,1,0,9,0,6,8,0,10,5,7,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step93355 : Forces 13 101 10 [2,1,0,9,0,6,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156299⟩, True.intro⟩, step156300⟩, True.intro⟩, True.intro⟩, step156301⟩, step156302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93356 : Forces 13 101 10 [2,1,0,0,9,6,8,0,0,5,7,4] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step156303 : Forces 13 101 11 [2,1,0,0,0,6,8,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step156304 : Forces 13 101 11 [2,1,10,0,0,6,8,9,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396040 : Forces 13 101 14 [2,1,0,10,0,6,8,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396041 : Forces 13 101 14 [2,1,13,10,0,6,8,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396042 : Forces 13 101 14 [2,1,0,10,13,6,8,9,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step396043 : Forces 13 101 14 [2,1,0,10,0,6,8,9,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step333390 : Forces 13 101 13 [2,1,0,10,0,6,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step396040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396041⟩, True.intro⟩, step396042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238097 : Forces 13 101 12 [2,1,0,10,0,6,8,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333390
  decide +kernel

theorem step156305 : Forces 13 101 11 [2,1,0,10,0,6,8,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238097
  decide +kernel

theorem step156306 : Forces 13 101 11 [2,1,0,0,10,6,8,9,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step156307 : Forces 13 101 11 [2,1,0,0,0,6,8,9,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step93357 : Forces 13 101 10 [2,1,0,0,0,6,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step156303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156304⟩, step156305⟩, step156306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93358 : Forces 13 101 10 [2,1,0,0,0,6,8,0,9,5,7,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step45260 : Forces 13 101 9 [2,1,0,0,0,6,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step93353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93354⟩, step93355⟩, step93356⟩, True.intro⟩, True.intro⟩, step93357⟩, step93358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93359 : Forces 13 101 10 [2,1,0,0,0,6,0,8,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93360 : Forces 13 101 10 [2,1,9,0,0,6,0,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156308 : Forces 13 101 11 [2,1,0,9,0,6,0,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156309 : Forces 13 101 11 [2,1,10,9,0,6,0,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156310 : Forces 13 101 11 [2,1,0,9,10,6,0,8,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step156311 : Forces 13 101 11 [2,1,0,9,0,6,10,8,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step156312 : Forces 13 101 11 [2,1,0,9,0,6,0,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93361 : Forces 13 101 10 [2,1,0,9,0,6,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step156308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156309⟩, True.intro⟩, step156310⟩, True.intro⟩, step156311⟩, True.intro⟩, step156312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156313 : Forces 13 101 11 [2,1,0,0,9,6,0,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156314 : Forces 13 101 11 [2,1,10,0,9,6,0,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396044 : Forces 13 101 14 [2,1,0,10,9,6,0,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396045 : Forces 13 101 14 [2,1,13,10,9,6,0,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396046 : Forces 13 101 14 [2,1,0,10,9,6,13,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396047 : Forces 13 101 14 [2,1,0,10,9,6,0,8,13,5,7,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step333391 : Forces 13 101 13 [2,1,0,10,9,6,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step396044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396046⟩, True.intro⟩, step396047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238098 : Forces 13 101 12 [2,1,0,10,9,6,0,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333391
  decide +kernel

theorem step156315 : Forces 13 101 11 [2,1,0,10,9,6,0,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238098
  decide +kernel

theorem step156316 : Forces 13 101 11 [2,1,0,0,9,6,10,8,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step156317 : Forces 13 101 11 [2,1,0,0,9,6,0,8,10,5,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step93362 : Forces 13 101 10 [2,1,0,0,9,6,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step156313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156314⟩, step156315⟩, True.intro⟩, True.intro⟩, step156316⟩, True.intro⟩, step156317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156318 : Forces 13 101 11 [2,1,0,0,0,6,9,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step156319 : Forces 13 101 11 [2,1,10,0,0,6,9,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396048 : Forces 13 101 14 [2,1,0,10,0,6,9,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396049 : Forces 13 101 14 [2,1,13,10,0,6,9,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396050 : Forces 13 101 14 [2,1,0,10,13,6,9,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step396051 : Forces 13 101 14 [2,1,0,10,0,6,9,8,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step333392 : Forces 13 101 13 [2,1,0,10,0,6,9,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step396048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396049⟩, True.intro⟩, step396050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238099 : Forces 13 101 12 [2,1,0,10,0,6,9,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333392
  decide +kernel

theorem step156320 : Forces 13 101 11 [2,1,0,10,0,6,9,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238099
  decide +kernel

theorem step156321 : Forces 13 101 11 [2,1,0,0,10,6,9,8,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step156322 : Forces 13 101 11 [2,1,0,0,0,6,9,8,10,5,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step93363 : Forces 13 101 10 [2,1,0,0,0,6,9,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step156318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156319⟩, step156320⟩, step156321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93364 : Forces 13 101 10 [2,1,0,0,0,6,0,8,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45261 : Forces 13 101 9 [2,1,0,0,0,6,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step93359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93360⟩, step93361⟩, step93362⟩, True.intro⟩, step93363⟩, True.intro⟩, step93364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45262 : Forces 13 101 9 [2,1,0,0,0,6,0,0,8,5,7,4] [] Required := by
  refine priced 10001 [(484,p 0xba641cc3cf24418820c2),(161,p 0xba241cc3cd24418820c2),(161,p 0xaa241cc3cd24418820c2),(323,p 0xaa241cc3cd24418818c2),(323,p 0xaa239cc3cd24418818c2),(161,p 0x9a239cc3cd1c318818c2),(484,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20007 : Forces 13 101 8 [2,1,0,0,0,6,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step45256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45257⟩, step45258⟩, step45259⟩, True.intro⟩, step45260⟩, step45261⟩, step45262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20008 : Forces 13 101 8 [2,1,0,0,0,0,6,0,0,5,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20009 : Forces 13 101 8 [2,1,7,0,0,0,6,0,0,5,0,4] [] Required := by
  refine priced 10000 [(769,p 0xc98b51954a41c89e58a41852082102),(769,p 0xc98b5154c841c89e58841842082102),(770,p 0xc96b51544841c79a2108)] ?_
  decide +kernel

theorem step45263 : Forces 13 101 9 [2,1,0,7,0,0,6,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step45264 : Forces 13 101 9 [2,1,8,7,0,0,6,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step45265 : Forces 13 101 9 [2,1,0,7,8,0,6,0,0,5,0,4] [] Required := by
  refine priced 51 [(3,p 0x64c5a8cae520e4c831441882c518828c2),(2,p 0x64c5a8caa4a0e44731439882c518828c2),(1,p 0x64c5a8caa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step93365 : Forces 13 101 10 [2,1,0,7,0,8,6,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step93366 : Forces 13 101 10 [2,1,9,7,0,8,6,0,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step93367 : Forces 13 101 10 [2,1,0,7,9,8,6,0,0,5,0,4] [] Required := by
  refine priced 84 [(1,p 0x3262d4659310716830a4144a083c718838c2),(3,p 0x3262d46592d0714830941442083c718838c2),(4,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step156323 : Forces 13 101 11 [2,1,0,7,0,8,6,9,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step156324 : Forces 13 101 11 [2,1,10,7,0,8,6,9,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x19316a3262502d2714931320a41051862883142),(104,p 0x19316a3262502d271493131ca40e51862883142),(48,p 0x19316a3262502d271493111ca40e51862883142),(19,p 0xc98b51931281693911ca40e51852882942),(200,p 0xc98b519312816939118a40c51852882942),(200,p 0xc98b519312814939118a40c51852882942),(19,p 0xc98b5192d2814939118a40c51852882942),(19,p 0x64c5a8c96940f18a40a51852882942),(57,p 0x19316a325a503c52902946),(38,p 0x19316a3252503c52902946),(19,p 0x19316a2a52503452902946),(915,p 0xc98b50a4a4314a)] ?_
  decide +kernel

theorem step156325 : Forces 13 101 11 [2,1,0,7,10,8,6,9,0,5,0,4] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step156326 : Forces 13 101 11 [2,1,0,7,0,8,6,9,10,5,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step156327 : Forces 13 101 11 [2,1,0,7,0,8,6,9,0,5,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step93368 : Forces 13 101 10 [2,1,0,7,0,8,6,9,0,5,0,4] [] Required := by
  refine splitGap ?_ step156323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156324⟩, True.intro⟩, step156325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156326⟩, True.intro⟩, step156327⟩, True.intro⟩
  decide +kernel

theorem step93369 : Forces 13 101 10 [2,1,0,7,0,8,6,0,9,5,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step93370 : Forces 13 101 10 [2,1,0,7,0,8,6,0,0,5,9,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step45266 : Forces 13 101 9 [2,1,0,7,0,8,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step93365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93366⟩, True.intro⟩, step93367⟩, True.intro⟩, True.intro⟩, step93368⟩, step93369⟩, True.intro⟩, step93370⟩, True.intro⟩
  decide +kernel

theorem step93371 : Forces 13 101 10 [2,1,0,7,0,0,6,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step93372 : Forces 13 101 10 [2,1,9,7,0,0,6,8,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step93373 : Forces 13 101 10 [2,1,0,7,9,0,6,8,0,5,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step156328 : Forces 13 101 11 [2,1,0,7,0,9,6,8,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step156329 : Forces 13 101 11 [2,1,10,7,0,9,6,8,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x19316a3262502d2714931320a41051862883142),(104,p 0x19316a3262502d271493131ca40e51862883142),(48,p 0x19316a3262502d271493111ca40e51862883142),(19,p 0xc98b51931281693911ca40e51852882942),(200,p 0xc98b519312816939118a40c51852882942),(200,p 0xc98b519312814939118a40c51852882942),(19,p 0xc98b5192d2814939118a40c51852882942),(19,p 0x64c5a8c96940f18a40a51852882942),(57,p 0x19316a325a503c52902946),(38,p 0x19316a3252503c52902946),(19,p 0x19316a2a52503452902946),(915,p 0xc98b50a4a4314a)] ?_
  decide +kernel

theorem step156330 : Forces 13 101 11 [2,1,0,7,10,9,6,8,0,5,0,4] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step156331 : Forces 13 101 11 [2,1,0,7,0,9,6,8,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step156332 : Forces 13 101 11 [2,1,0,7,0,9,6,8,0,5,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step93374 : Forces 13 101 10 [2,1,0,7,0,9,6,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step156328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156329⟩, True.intro⟩, step156330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156331⟩, True.intro⟩, step156332⟩, True.intro⟩
  decide +kernel

theorem step93375 : Forces 13 101 10 [2,1,0,7,0,0,6,8,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step93376 : Forces 13 101 10 [2,1,0,7,0,0,6,8,0,5,9,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step45267 : Forces 13 101 9 [2,1,0,7,0,0,6,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step93371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93372⟩, True.intro⟩, step93373⟩, step93374⟩, True.intro⟩, True.intro⟩, step93375⟩, True.intro⟩, step93376⟩, True.intro⟩
  decide +kernel

theorem step45268 : Forces 13 101 9 [2,1,0,7,0,0,6,0,8,5,0,4] [] Required := by
  refine priced 9997 [(370,p 0x64c5a862d264a41c99e39482c518828c2),(371,p 0x64c5a862d254a41c89e394824418820c2),(740,p 0x64c5a862d24c941c89e314824418820c2)] ?_
  decide +kernel

theorem step93377 : Forces 13 101 10 [2,1,0,7,0,0,6,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step93378 : Forces 13 101 10 [2,1,9,7,0,0,6,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step156333 : Forces 13 101 11 [2,1,0,7,9,0,6,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step156334 : Forces 13 101 11 [2,1,10,7,9,0,6,0,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step156335 : Forces 13 101 11 [2,1,0,7,9,10,6,0,0,5,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step156336 : Forces 13 101 11 [2,1,0,7,9,0,6,10,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step156337 : Forces 13 101 11 [2,1,0,7,9,0,6,0,10,5,8,4] [] Required := by
  refine priced 10000 [(513,p 0x2e520e4c831439882c518828c2),(256,p 0x2a520e44731439882c518828c2),(513,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step93379 : Forces 13 101 10 [2,1,0,7,9,0,6,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step156333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156334⟩, True.intro⟩, True.intro⟩, step156335⟩, True.intro⟩, step156336⟩, step156337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156338 : Forces 13 101 11 [2,1,0,7,0,9,6,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156339 : Forces 13 101 11 [2,1,10,7,0,9,6,0,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step156340 : Forces 13 101 11 [2,1,0,7,10,9,6,0,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step238100 : Forces 13 101 12 [2,1,0,7,0,9,6,10,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238101 : Forces 13 101 12 [2,1,11,7,0,9,6,10,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step429101 : Forces 13 101 15 [2,1,0,7,11,9,6,10,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429102 : Forces 13 101 15 [2,1,14,7,11,9,6,10,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429103 : Forces 13 101 15 [2,1,0,7,11,9,6,10,14,5,8,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step396052 : Forces 13 101 14 [2,1,0,7,11,9,6,10,0,5,8,4] [] Required := by
  refine splitGap ?_ step429101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333393 : Forces 13 101 13 [2,1,0,7,11,9,6,10,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step396052
  decide +kernel

theorem step238102 : Forces 13 101 12 [2,1,0,7,11,9,6,10,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step333393
  decide +kernel

theorem step238103 : Forces 13 101 12 [2,1,0,7,0,9,6,10,11,5,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step156341 : Forces 13 101 11 [2,1,0,7,0,9,6,10,0,5,8,4] [] Required := by
  refine splitGap ?_ step238100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238101⟩, True.intro⟩, step238102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156342 : Forces 13 101 11 [2,1,0,7,0,9,6,0,10,5,8,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step93380 : Forces 13 101 10 [2,1,0,7,0,9,6,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step156338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156339⟩, True.intro⟩, step156340⟩, True.intro⟩, True.intro⟩, step156341⟩, step156342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156343 : Forces 13 101 11 [2,1,0,7,0,0,6,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156344 : Forces 13 101 11 [2,1,10,7,0,0,6,9,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step156345 : Forces 13 101 11 [2,1,0,7,10,0,6,9,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step238104 : Forces 13 101 12 [2,1,0,7,0,10,6,9,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238105 : Forces 13 101 12 [2,1,11,7,0,10,6,9,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step429104 : Forces 13 101 15 [2,1,0,7,11,10,6,9,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429105 : Forces 13 101 15 [2,1,14,7,11,10,6,9,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429106 : Forces 13 101 15 [2,1,0,7,11,10,6,9,14,5,8,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step396053 : Forces 13 101 14 [2,1,0,7,11,10,6,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step429104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333394 : Forces 13 101 13 [2,1,0,7,11,10,6,9,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step396053
  decide +kernel

theorem step238106 : Forces 13 101 12 [2,1,0,7,11,10,6,9,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step333394
  decide +kernel

theorem step238107 : Forces 13 101 12 [2,1,0,7,0,10,6,9,11,5,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step156346 : Forces 13 101 11 [2,1,0,7,0,10,6,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step238104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238105⟩, True.intro⟩, step238106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156347 : Forces 13 101 11 [2,1,0,7,0,0,6,9,10,5,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step93381 : Forces 13 101 10 [2,1,0,7,0,0,6,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step156343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156344⟩, True.intro⟩, step156345⟩, step156346⟩, True.intro⟩, True.intro⟩, step156347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93382 : Forces 13 101 10 [2,1,0,7,0,0,6,0,9,5,8,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step45269 : Forces 13 101 9 [2,1,0,7,0,0,6,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step93377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93378⟩, True.intro⟩, step93379⟩, step93380⟩, True.intro⟩, step93381⟩, step93382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20010 : Forces 13 101 8 [2,1,0,7,0,0,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step45263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45264⟩, True.intro⟩, step45265⟩, step45266⟩, True.intro⟩, step45267⟩, step45268⟩, True.intro⟩, step45269⟩, True.intro⟩
  decide +kernel

theorem step45270 : Forces 13 101 9 [2,1,0,0,7,0,6,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step45271 : Forces 13 101 9 [2,1,8,0,7,0,6,0,0,5,0,4] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c73142908),(2,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step45272 : Forces 13 101 9 [2,1,0,8,7,0,6,0,0,5,0,4] [] Required := by
  refine priced 10000 [(741,p 0x64c5a8cae520e4c831439882c518828c2),(370,p 0x64c5a8caa4a0e44831439882c518828c2),(370,p 0xb5ac318c)] ?_
  decide +kernel

theorem step45273 : Forces 13 101 9 [2,1,0,0,7,8,6,0,0,5,0,4] [] Required := by
  refine priced 10000 [(154,p 0x64c5a8cb2620e2d061482913c718838c2),(102,p 0x64c5a8cb2620e29061482913c718838c2),(154,p 0x64c5a8cb2620e29061482913c718830c2),(205,p 0x19316a32990838d1c318818c2),(308,p 0x19316a2a890838d1c318818c2),(821,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step93383 : Forces 13 101 10 [2,1,0,0,7,0,6,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step93384 : Forces 13 101 10 [2,1,9,0,7,0,6,8,0,5,0,4] [] Required := by
  refine priced 10003 [(1053,p 0x3262d464a4a0524e44831468a41852082902),(526,p 0x19316a2a4a503c63142108),(1053,p 0xb5ac318c),(526,p 0x5ad6)] ?_
  decide +kernel

theorem step93385 : Forces 13 101 10 [2,1,0,9,7,0,6,8,0,5,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step93386 : Forces 13 101 10 [2,1,0,0,7,9,6,8,0,5,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step93387 : Forces 13 101 10 [2,1,0,0,7,0,6,8,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step93388 : Forces 13 101 10 [2,1,0,0,7,0,6,8,0,5,9,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step45274 : Forces 13 101 9 [2,1,0,0,7,0,6,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step93383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93384⟩, step93385⟩, True.intro⟩, step93386⟩, True.intro⟩, True.intro⟩, step93387⟩, True.intro⟩, step93388⟩, True.intro⟩
  decide +kernel

theorem step45275 : Forces 13 101 9 [2,1,0,0,7,0,6,0,8,5,0,4] [] Required := by
  refine priced 10003 [(575,p 0x64c5a862d25ca41c990628f2c518828c2),(230,p 0x64c5a862d254a41c88e628f2c518828c2),(115,p 0x64c5a862d254941c78e628b24418820c2),(689,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step93389 : Forces 13 101 10 [2,1,0,0,7,0,6,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93390 : Forces 13 101 10 [2,1,9,0,7,0,6,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step156348 : Forces 13 101 11 [2,1,0,9,7,0,6,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step156349 : Forces 13 101 11 [2,1,10,9,7,0,6,0,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step156350 : Forces 13 101 11 [2,1,0,9,7,10,6,0,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step156351 : Forces 13 101 11 [2,1,0,9,7,0,6,10,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step156352 : Forces 13 101 11 [2,1,0,9,7,0,6,0,10,5,8,4] [] Required := by
  refine priced 10000 [(513,p 0x2e520e4c831439882c518828c2),(256,p 0x2a520e44731439882c518828c2),(513,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step93391 : Forces 13 101 10 [2,1,0,9,7,0,6,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step156348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156349⟩, True.intro⟩, True.intro⟩, step156350⟩, True.intro⟩, step156351⟩, step156352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93392 : Forces 13 101 10 [2,1,0,0,7,9,6,0,0,5,8,4] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step156353 : Forces 13 101 11 [2,1,0,0,7,0,6,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156354 : Forces 13 101 11 [2,1,10,0,7,0,6,9,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step156355 : Forces 13 101 11 [2,1,0,10,7,0,6,9,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step156356 : Forces 13 101 11 [2,1,0,0,7,10,6,9,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step156357 : Forces 13 101 11 [2,1,0,0,7,0,6,9,10,5,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step93393 : Forces 13 101 10 [2,1,0,0,7,0,6,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step156353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156354⟩, step156355⟩, True.intro⟩, step156356⟩, True.intro⟩, True.intro⟩, step156357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93394 : Forces 13 101 10 [2,1,0,0,7,0,6,0,9,5,8,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45276 : Forces 13 101 9 [2,1,0,0,7,0,6,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step93389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93390⟩, step93391⟩, True.intro⟩, step93392⟩, True.intro⟩, step93393⟩, step93394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20011 : Forces 13 101 8 [2,1,0,0,7,0,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step45270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45271⟩, step45272⟩, True.intro⟩, step45273⟩, True.intro⟩, step45274⟩, step45275⟩, True.intro⟩, step45276⟩, True.intro⟩
  decide +kernel

theorem step45277 : Forces 13 101 9 [2,1,0,0,0,7,6,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step45278 : Forces 13 101 9 [2,1,8,0,0,7,6,0,0,5,0,4] [] Required := by
  refine priced 10002 [(65,p 0x64c5a8cb2620e2d062a88e41872083902),(194,p 0x64c5a8cb2520e29062678c41862083102),(627,p 0x64c5a8caa4a0e21061e58841842082102),(561,p 0x64c5a8aa2420e21061e58841842082102),(432,p 0x3262d455121071e2108)] ?_
  decide +kernel

theorem step93395 : Forces 13 101 10 [2,1,0,8,0,7,6,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step93396 : Forces 13 101 10 [2,1,9,8,0,7,6,0,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step93397 : Forces 13 101 10 [2,1,0,8,9,7,6,0,0,5,0,4] [] Required := by
  refine priced 84 [(1,p 0x3262d4659310716830a4144a083c718838c2),(3,p 0x3262d46592d0714830941442083c718838c2),(4,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step156358 : Forces 13 101 11 [2,1,0,8,0,7,6,9,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step156359 : Forces 13 101 11 [2,1,10,8,0,7,6,9,0,5,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step156360 : Forces 13 101 11 [2,1,0,8,10,7,6,9,0,5,0,4] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step156361 : Forces 13 101 11 [2,1,0,8,0,7,6,9,10,5,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step156362 : Forces 13 101 11 [2,1,0,8,0,7,6,9,0,5,10,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step93398 : Forces 13 101 10 [2,1,0,8,0,7,6,9,0,5,0,4] [] Required := by
  refine splitGap ?_ step156358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156359⟩, True.intro⟩, step156360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156361⟩, True.intro⟩, step156362⟩, True.intro⟩
  decide +kernel

theorem step93399 : Forces 13 101 10 [2,1,0,8,0,7,6,0,9,5,0,4] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step93400 : Forces 13 101 10 [2,1,0,8,0,7,6,0,0,5,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step45279 : Forces 13 101 9 [2,1,0,8,0,7,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step93395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93396⟩, True.intro⟩, step93397⟩, True.intro⟩, True.intro⟩, step93398⟩, step93399⟩, True.intro⟩, step93400⟩, True.intro⟩
  decide +kernel

theorem step45280 : Forces 13 101 9 [2,1,0,0,8,7,6,0,0,5,0,4] [] Required := by
  refine priced 10000 [(154,p 0x64c5a8cb2620e2d061482913c718838c2),(102,p 0x64c5a8cb2620e29061482913c718838c2),(154,p 0x64c5a8cb2620e29061482913c718830c2),(205,p 0x19316a32990838d1c318818c2),(308,p 0x19316a2a890838d1c318818c2),(821,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step93401 : Forces 13 101 10 [2,1,0,0,0,7,6,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step93402 : Forces 13 101 10 [2,1,9,0,0,7,6,8,0,5,0,4] [] Required := by
  refine priced 10001 [(89,p 0x3262d464c4a0624e2d262a89041882083902),(415,p 0x19316a2a525025271e58841842082102),(1069,p 0xc98b51529281e58841842082102),(415,p 0xc98b51529281e2108),(475,p 0x325ad425291a2108)] ?_
  decide +kernel

theorem step156363 : Forces 13 101 11 [2,1,0,9,0,7,6,8,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step156364 : Forces 13 101 11 [2,1,10,9,0,7,6,8,0,5,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step156365 : Forces 13 101 11 [2,1,0,9,10,7,6,8,0,5,0,4] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step156366 : Forces 13 101 11 [2,1,0,9,0,7,6,8,10,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step156367 : Forces 13 101 11 [2,1,0,9,0,7,6,8,0,5,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step93403 : Forces 13 101 10 [2,1,0,9,0,7,6,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step156363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156364⟩, True.intro⟩, step156365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156366⟩, True.intro⟩, step156367⟩, True.intro⟩
  decide +kernel

theorem step93404 : Forces 13 101 10 [2,1,0,0,9,7,6,8,0,5,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step93405 : Forces 13 101 10 [2,1,0,0,0,7,6,8,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step93406 : Forces 13 101 10 [2,1,0,0,0,7,6,8,0,5,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step45281 : Forces 13 101 9 [2,1,0,0,0,7,6,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step93401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93402⟩, step93403⟩, step93404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93405⟩, True.intro⟩, step93406⟩, True.intro⟩
  decide +kernel

theorem step45282 : Forces 13 101 9 [2,1,0,0,0,7,6,0,8,5,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step45283 : Forces 13 101 9 [2,1,0,0,0,7,6,0,0,5,8,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step20012 : Forces 13 101 8 [2,1,0,0,0,7,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step45277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45278⟩, step45279⟩, step45280⟩, True.intro⟩, True.intro⟩, step45281⟩, step45282⟩, True.intro⟩, step45283⟩, True.intro⟩
  decide +kernel

end Pure13L101
