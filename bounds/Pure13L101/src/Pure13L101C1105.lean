import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35220 : Forces 13 101 9 [1,5,0,3,0,0,0,0,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step35221 : Forces 13 101 9 [1,5,8,3,0,0,0,0,0,4,7,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step35222 : Forces 13 101 9 [1,5,0,3,8,0,0,0,0,4,7,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step134879 : Forces 13 101 11 [1,5,0,3,0,8,0,0,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134880 : Forces 13 101 11 [1,5,10,3,0,8,0,0,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step134881 : Forces 13 101 11 [1,5,0,3,10,8,0,0,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step303762 : Forces 13 101 13 [1,5,0,3,0,8,10,0,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step303763 : Forces 13 101 13 [1,5,12,3,0,8,10,0,0,4,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step303764 : Forces 13 101 13 [1,5,0,3,12,8,10,0,0,4,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x1954841c420c2c418820c2),(1428,p 0x264210),(1429,p 0x4210)] ?_
  decide +kernel

theorem step418311 : Forces 13 101 15 [1,5,0,3,0,8,10,12,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418312 : Forces 13 101 15 [1,5,14,3,0,8,10,12,0,4,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step418313 : Forces 13 101 15 [1,5,0,3,14,8,10,12,0,4,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step418314 : Forces 13 101 15 [1,5,0,3,0,8,10,12,14,4,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step377248 : Forces 13 101 14 [1,5,0,3,0,8,10,12,0,4,7,2] [] Required := by
  refine splitGap ?_ step418311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418312⟩, True.intro⟩, step418313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303765 : Forces 13 101 13 [1,5,0,3,0,8,10,12,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377248
  decide +kernel

theorem step303766 : Forces 13 101 13 [1,5,0,3,0,8,10,0,12,4,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1521071a314824418820c2),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step211250 : Forces 13 101 12 [1,5,0,3,0,8,10,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step303762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303763⟩, True.intro⟩, step303764⟩, True.intro⟩, True.intro⟩, step303765⟩, step303766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134882 : Forces 13 101 11 [1,5,0,3,0,8,10,0,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step211250
  decide +kernel

theorem step303767 : Forces 13 101 13 [1,5,0,3,0,8,0,10,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303768 : Forces 13 101 13 [1,5,12,3,0,8,0,10,0,4,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step418315 : Forces 13 101 15 [1,5,0,3,12,8,0,10,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step418316 : Forces 13 101 15 [1,5,14,3,12,8,0,10,0,4,7,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step446653 : Forces 13 101 17 [1,5,0,3,12,8,14,10,0,4,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446654 : Forces 13 101 17 [1,5,16,3,12,8,14,10,0,4,7,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step446655 : Forces 13 101 17 [1,5,0,3,12,8,14,10,16,4,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step438548 : Forces 13 101 16 [1,5,0,3,12,8,14,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step446653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418317 : Forces 13 101 15 [1,5,0,3,12,8,14,10,0,4,7,2] [] Required := by
  refine advance 3 5 ?_ step438548
  decide +kernel

theorem step418318 : Forces 13 101 15 [1,5,0,3,12,8,0,10,14,4,7,2] [] Required := by
  refine priced 7 [(1,p 0x2239cc2c418820c2)] ?_
  decide +kernel

theorem step377249 : Forces 13 101 14 [1,5,0,3,12,8,0,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step418315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418317⟩, True.intro⟩, step418318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303769 : Forces 13 101 13 [1,5,0,3,12,8,0,10,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377249
  decide +kernel

theorem step418319 : Forces 13 101 15 [1,5,0,3,0,8,12,10,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418320 : Forces 13 101 15 [1,5,14,3,0,8,12,10,0,4,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step418321 : Forces 13 101 15 [1,5,0,3,14,8,12,10,0,4,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step418322 : Forces 13 101 15 [1,5,0,3,0,8,12,10,14,4,7,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step377250 : Forces 13 101 14 [1,5,0,3,0,8,12,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step418319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418320⟩, True.intro⟩, step418321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303770 : Forces 13 101 13 [1,5,0,3,0,8,12,10,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377250
  decide +kernel

theorem step303771 : Forces 13 101 13 [1,5,0,3,0,8,0,10,12,4,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step211251 : Forces 13 101 12 [1,5,0,3,0,8,0,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step303767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303768⟩, True.intro⟩, step303769⟩, True.intro⟩, step303770⟩, True.intro⟩, step303771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134883 : Forces 13 101 11 [1,5,0,3,0,8,0,10,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step211251
  decide +kernel

theorem step134884 : Forces 13 101 11 [1,5,0,3,0,8,0,0,10,4,7,2] [] Required := by
  refine priced 33 [(3,p 0x65320e61e39482c418820c2),(2,p 0x5511ce61e314824418820c2),(1,p 0x111ce7162948)] ?_
  decide +kernel

theorem step75038 : Forces 13 101 10 [1,5,0,3,0,8,0,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step134879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134880⟩, True.intro⟩, step134881⟩, True.intro⟩, step134882⟩, step134883⟩, step134884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35223 : Forces 13 101 9 [1,5,0,3,0,8,0,0,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step75038
  decide +kernel

theorem step134885 : Forces 13 101 11 [1,5,0,3,0,0,8,0,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134886 : Forces 13 101 11 [1,5,10,3,0,0,8,0,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step134887 : Forces 13 101 11 [1,5,0,3,10,0,8,0,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step303772 : Forces 13 101 13 [1,5,0,3,0,10,8,0,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step303773 : Forces 13 101 13 [1,5,12,3,0,10,8,0,0,4,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step418323 : Forces 13 101 15 [1,5,0,3,12,10,8,0,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step418324 : Forces 13 101 15 [1,5,14,3,12,10,8,0,0,4,7,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step418325 : Forces 13 101 15 [1,5,0,3,12,10,8,14,0,4,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step418326 : Forces 13 101 15 [1,5,0,3,12,10,8,0,14,4,7,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step377251 : Forces 13 101 14 [1,5,0,3,12,10,8,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step418323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418325⟩, step418326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303774 : Forces 13 101 13 [1,5,0,3,12,10,8,0,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377251
  decide +kernel

theorem step418327 : Forces 13 101 15 [1,5,0,3,0,10,8,12,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418328 : Forces 13 101 15 [1,5,14,3,0,10,8,12,0,4,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step438549 : Forces 13 101 16 [1,5,0,3,14,10,8,12,0,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438550 : Forces 13 101 16 [1,5,15,3,14,10,8,12,0,4,7,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step438551 : Forces 13 101 16 [1,5,0,3,14,10,8,12,15,4,7,2] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step418329 : Forces 13 101 15 [1,5,0,3,14,10,8,12,0,4,7,2] [] Required := by
  refine splitGap ?_ step438549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418330 : Forces 13 101 15 [1,5,0,3,0,10,8,12,14,4,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step377252 : Forces 13 101 14 [1,5,0,3,0,10,8,12,0,4,7,2] [] Required := by
  refine splitGap ?_ step418327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418328⟩, True.intro⟩, step418329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303775 : Forces 13 101 13 [1,5,0,3,0,10,8,12,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377252
  decide +kernel

theorem step418331 : Forces 13 101 15 [1,5,0,3,0,10,8,0,12,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step418332 : Forces 13 101 15 [1,5,14,3,0,10,8,0,12,4,7,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step438552 : Forces 13 101 16 [1,5,0,3,14,10,8,0,12,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step438553 : Forces 13 101 16 [1,5,15,3,14,10,8,0,12,4,7,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step438554 : Forces 13 101 16 [1,5,0,3,14,10,8,15,12,4,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step418333 : Forces 13 101 15 [1,5,0,3,14,10,8,0,12,4,7,2] [] Required := by
  refine splitGap ?_ step438552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438555 : Forces 13 101 16 [1,5,0,3,0,10,8,14,12,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step438556 : Forces 13 101 16 [1,5,15,3,0,10,8,14,12,4,7,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step438557 : Forces 13 101 16 [1,5,0,3,15,10,8,14,12,4,7,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step418334 : Forces 13 101 15 [1,5,0,3,0,10,8,14,12,4,7,2] [] Required := by
  refine splitGap ?_ step438555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438556⟩, True.intro⟩, step438557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377253 : Forces 13 101 14 [1,5,0,3,0,10,8,0,12,4,7,2] [] Required := by
  refine splitGap ?_ step418331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418332⟩, True.intro⟩, step418333⟩, True.intro⟩, True.intro⟩, step418334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303776 : Forces 13 101 13 [1,5,0,3,0,10,8,0,12,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377253
  decide +kernel

theorem step211252 : Forces 13 101 12 [1,5,0,3,0,10,8,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step303772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303773⟩, True.intro⟩, step303774⟩, True.intro⟩, True.intro⟩, step303775⟩, step303776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134888 : Forces 13 101 11 [1,5,0,3,0,10,8,0,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step211252
  decide +kernel

theorem step303777 : Forces 13 101 13 [1,5,0,3,0,0,8,10,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303778 : Forces 13 101 13 [1,5,12,3,0,0,8,10,0,4,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step418335 : Forces 13 101 15 [1,5,0,3,12,0,8,10,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step418336 : Forces 13 101 15 [1,5,14,3,12,0,8,10,0,4,7,2] [] Required := by
  refine priced 2 [(1,p 0xa4a4398c)] ?_
  decide +kernel

theorem step446656 : Forces 13 101 17 [1,5,0,3,12,14,8,10,0,4,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446657 : Forces 13 101 17 [1,5,16,3,12,14,8,10,0,4,7,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step446658 : Forces 13 101 17 [1,5,0,3,12,14,8,10,16,4,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step438558 : Forces 13 101 16 [1,5,0,3,12,14,8,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step446656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418337 : Forces 13 101 15 [1,5,0,3,12,14,8,10,0,4,7,2] [] Required := by
  refine advance 3 5 ?_ step438558
  decide +kernel

theorem step418338 : Forces 13 101 15 [1,5,0,3,12,0,8,10,14,4,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step377254 : Forces 13 101 14 [1,5,0,3,12,0,8,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step418335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418336⟩, True.intro⟩, True.intro⟩, step418337⟩, True.intro⟩, True.intro⟩, step418338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303779 : Forces 13 101 13 [1,5,0,3,12,0,8,10,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377254
  decide +kernel

theorem step418339 : Forces 13 101 15 [1,5,0,3,0,12,8,10,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418340 : Forces 13 101 15 [1,5,14,3,0,12,8,10,0,4,7,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step438559 : Forces 13 101 16 [1,5,0,3,14,12,8,10,0,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438560 : Forces 13 101 16 [1,5,15,3,14,12,8,10,0,4,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step438561 : Forces 13 101 16 [1,5,0,3,14,12,8,10,15,4,7,2] [] Required := by
  refine collision 4 6 8 11 26 ?_
  decide +kernel

theorem step418341 : Forces 13 101 15 [1,5,0,3,14,12,8,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step438559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418342 : Forces 13 101 15 [1,5,0,3,0,12,8,10,14,4,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step377255 : Forces 13 101 14 [1,5,0,3,0,12,8,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step418339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418340⟩, True.intro⟩, step418341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303780 : Forces 13 101 13 [1,5,0,3,0,12,8,10,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377255
  decide +kernel

theorem step303781 : Forces 13 101 13 [1,5,0,3,0,0,8,10,12,4,7,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step211253 : Forces 13 101 12 [1,5,0,3,0,0,8,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step303777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303778⟩, True.intro⟩, step303779⟩, step303780⟩, True.intro⟩, True.intro⟩, step303781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134889 : Forces 13 101 11 [1,5,0,3,0,0,8,10,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step211253
  decide +kernel

theorem step134890 : Forces 13 101 11 [1,5,0,3,0,0,8,0,10,4,7,2] [] Required := by
  refine priced 10003 [(417,p 0x64a41c89e314824418820c2),(1250,p 0x4c841c79a314824418820c2),(2500,p 0x21081a294a)] ?_
  decide +kernel

theorem step75039 : Forces 13 101 10 [1,5,0,3,0,0,8,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step134885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134886⟩, True.intro⟩, step134887⟩, step134888⟩, True.intro⟩, step134889⟩, step134890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35224 : Forces 13 101 9 [1,5,0,3,0,0,8,0,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step75039
  decide +kernel

theorem step134891 : Forces 13 101 11 [1,5,0,3,0,0,0,8,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step134892 : Forces 13 101 11 [1,5,10,3,0,0,0,8,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step134893 : Forces 13 101 11 [1,5,0,3,10,0,0,8,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step303782 : Forces 13 101 13 [1,5,0,3,0,10,0,8,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303783 : Forces 13 101 13 [1,5,12,3,0,10,0,8,0,4,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step418343 : Forces 13 101 15 [1,5,0,3,12,10,0,8,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step418344 : Forces 13 101 15 [1,5,14,3,12,10,0,8,0,4,7,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step418345 : Forces 13 101 15 [1,5,0,3,12,10,14,8,0,4,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step418346 : Forces 13 101 15 [1,5,0,3,12,10,0,8,14,4,7,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step377256 : Forces 13 101 14 [1,5,0,3,12,10,0,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step418343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418345⟩, True.intro⟩, step418346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303784 : Forces 13 101 13 [1,5,0,3,12,10,0,8,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377256
  decide +kernel

theorem step418347 : Forces 13 101 15 [1,5,0,3,0,10,12,8,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418348 : Forces 13 101 15 [1,5,14,3,0,10,12,8,0,4,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step438562 : Forces 13 101 16 [1,5,0,3,14,10,12,8,0,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438563 : Forces 13 101 16 [1,5,15,3,14,10,12,8,0,4,7,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step438564 : Forces 13 101 16 [1,5,0,3,14,10,12,8,15,4,7,2] [] Required := by
  refine collision 4 7 7 12 36 ?_
  decide +kernel

theorem step418349 : Forces 13 101 15 [1,5,0,3,14,10,12,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step438562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418350 : Forces 13 101 15 [1,5,0,3,0,10,12,8,14,4,7,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step377257 : Forces 13 101 14 [1,5,0,3,0,10,12,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step418347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418348⟩, True.intro⟩, step418349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303785 : Forces 13 101 13 [1,5,0,3,0,10,12,8,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377257
  decide +kernel

theorem step303786 : Forces 13 101 13 [1,5,0,3,0,10,0,8,12,4,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step211254 : Forces 13 101 12 [1,5,0,3,0,10,0,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step303782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303783⟩, True.intro⟩, step303784⟩, True.intro⟩, step303785⟩, True.intro⟩, step303786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134894 : Forces 13 101 11 [1,5,0,3,0,10,0,8,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step211254
  decide +kernel

theorem step303787 : Forces 13 101 13 [1,5,0,3,0,0,10,8,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303788 : Forces 13 101 13 [1,5,12,3,0,0,10,8,0,4,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step418351 : Forces 13 101 15 [1,5,0,3,12,0,10,8,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step418352 : Forces 13 101 15 [1,5,14,3,12,0,10,8,0,4,7,2] [] Required := by
  refine priced 2 [(1,p 0xa4a4398c)] ?_
  decide +kernel

theorem step446659 : Forces 13 101 17 [1,5,0,3,12,14,10,8,0,4,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446660 : Forces 13 101 17 [1,5,16,3,12,14,10,8,0,4,7,2] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step446661 : Forces 13 101 17 [1,5,0,3,12,14,10,8,16,4,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step438565 : Forces 13 101 16 [1,5,0,3,12,14,10,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step446659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418353 : Forces 13 101 15 [1,5,0,3,12,14,10,8,0,4,7,2] [] Required := by
  refine advance 3 5 ?_ step438565
  decide +kernel

theorem step418354 : Forces 13 101 15 [1,5,0,3,12,0,10,8,14,4,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step377258 : Forces 13 101 14 [1,5,0,3,12,0,10,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step418351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418352⟩, True.intro⟩, True.intro⟩, step418353⟩, True.intro⟩, True.intro⟩, step418354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303789 : Forces 13 101 13 [1,5,0,3,12,0,10,8,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377258
  decide +kernel

theorem step418355 : Forces 13 101 15 [1,5,0,3,0,12,10,8,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418356 : Forces 13 101 15 [1,5,14,3,0,12,10,8,0,4,7,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step438566 : Forces 13 101 16 [1,5,0,3,14,12,10,8,0,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438567 : Forces 13 101 16 [1,5,15,3,14,12,10,8,0,4,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step438568 : Forces 13 101 16 [1,5,0,3,14,12,10,8,15,4,7,2] [] Required := by
  refine collision 4 6 8 11 26 ?_
  decide +kernel

theorem step418357 : Forces 13 101 15 [1,5,0,3,14,12,10,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step438566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418358 : Forces 13 101 15 [1,5,0,3,0,12,10,8,14,4,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step377259 : Forces 13 101 14 [1,5,0,3,0,12,10,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step418355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418356⟩, True.intro⟩, step418357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303790 : Forces 13 101 13 [1,5,0,3,0,12,10,8,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step377259
  decide +kernel

theorem step303791 : Forces 13 101 13 [1,5,0,3,0,0,10,8,12,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step211255 : Forces 13 101 12 [1,5,0,3,0,0,10,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step303787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303788⟩, True.intro⟩, step303789⟩, step303790⟩, True.intro⟩, True.intro⟩, step303791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134895 : Forces 13 101 11 [1,5,0,3,0,0,10,8,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step211255
  decide +kernel

theorem step134896 : Forces 13 101 11 [1,5,0,3,0,0,0,8,10,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step75040 : Forces 13 101 10 [1,5,0,3,0,0,0,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step134891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134892⟩, True.intro⟩, step134893⟩, step134894⟩, step134895⟩, True.intro⟩, step134896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35225 : Forces 13 101 9 [1,5,0,3,0,0,0,8,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step75040
  decide +kernel

theorem step35226 : Forces 13 101 9 [1,5,0,3,0,0,0,0,8,4,7,2] [] Required := by
  refine priced 10003 [(233,p 0xcaa99e39482c418820c2),(1395,p 0xaa679e314824418820c2),(698,p 0x89e6962948),(232,p 0x1e318c)] ?_
  decide +kernel

theorem step15730 : Forces 13 101 8 [1,5,0,3,0,0,0,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step35220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35221⟩, True.intro⟩, step35222⟩, step35223⟩, step35224⟩, step35225⟩, step35226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2899 : Forces 13 101 6 [1,0,5,3,0,0,0,0,0,4,0,2] [] Required := by
  refine priced 10002 [(168,p 0x19316a32caeaa2414820a31a3082),(207,p 0x19316a32baa89e314818a3162882),(142,p 0x19316a32aa689e314818a3122082),(265,p 0x19316a32aa289e314818a3122082),(142,p 0x19316a32aa289e314814a3122082),(206,p 0x19316a32aa289a294814a3122082),(214,p 0x19316a2aaa2896294814a3122082),(142,p 0xc98b5154d144b14a4122082),(271,p 0x64c5a889e318c)] ?_
  decide +kernel

theorem step2900 : Forces 13 101 6 [1,0,0,3,5,0,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(190,p 0x19316a32caa89062883106962882),(497,p 0x19316a32caa89062883105962882),(190,p 0x19316a32aa289062883105962882),(213,p 0x19316a32aa278e62873105962882),(24,p 0x64c5a8aa289a318a18c40a1082),(189,p 0x64c5a8aa279a318a18c40a1082),(24,p 0x3262d44d11ce70a1082),(261,p 0x64c5a84a521ce70a1082),(23,p 0x3262d41ce70a1082)] ?_
  decide +kernel

end Pure13L101
