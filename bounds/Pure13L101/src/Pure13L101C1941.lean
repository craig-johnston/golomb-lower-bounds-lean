import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46570 : Forces 13 101 9 [3,1,0,0,0,0,5,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step46571 : Forces 13 101 9 [3,1,8,0,0,0,5,6,0,7,0,2] [] Required := by
  refine priced 10001 [(192,p 0x64c5a8b94940949c8a268a41852082902),(1154,p 0x64c5a8b94940949c89e58841842082102),(192,p 0x64c5a8a94940949c89e58841842082102),(193,p 0xc98b50a4a489a58841842082102),(577,p 0xc96b5094a47962108)] ?_
  decide +kernel

theorem step95530 : Forces 13 101 10 [3,1,0,8,0,0,5,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95531 : Forces 13 101 10 [3,1,9,8,0,0,5,6,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step95532 : Forces 13 101 10 [3,1,0,8,9,0,5,6,0,7,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step160009 : Forces 13 101 11 [3,1,0,8,0,9,5,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160010 : Forces 13 101 11 [3,1,10,8,0,9,5,6,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step160011 : Forces 13 101 11 [3,1,0,8,10,9,5,6,0,7,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step160012 : Forces 13 101 11 [3,1,0,8,0,9,5,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step399254 : Forces 13 101 14 [3,1,0,8,0,9,5,6,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399255 : Forces 13 101 14 [3,1,13,8,0,9,5,6,0,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step443659 : Forces 13 101 16 [3,1,0,8,13,9,5,6,0,7,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443660 : Forces 13 101 16 [3,1,15,8,13,9,5,6,0,7,10,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step443661 : Forces 13 101 16 [3,1,0,8,13,9,5,6,15,7,10,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step430312 : Forces 13 101 15 [3,1,0,8,13,9,5,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step443659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399256 : Forces 13 101 14 [3,1,0,8,13,9,5,6,0,7,10,2] [] Required := by
  refine advance 5 7 ?_ step430312
  decide +kernel

theorem step399257 : Forces 13 101 14 [3,1,0,8,0,9,5,6,13,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step340334 : Forces 13 101 13 [3,1,0,8,0,9,5,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step399254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399255⟩, True.intro⟩, step399256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244341 : Forces 13 101 12 [3,1,0,8,0,9,5,6,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step340334
  decide +kernel

theorem step160013 : Forces 13 101 11 [3,1,0,8,0,9,5,6,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step244341
  decide +kernel

theorem step95533 : Forces 13 101 10 [3,1,0,8,0,9,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step160009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160010⟩, True.intro⟩, step160011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160012⟩, True.intro⟩, step160013⟩, True.intro⟩
  decide +kernel

theorem step95534 : Forces 13 101 10 [3,1,0,8,0,0,5,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step95535 : Forces 13 101 10 [3,1,0,8,0,0,5,6,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46572 : Forces 13 101 9 [3,1,0,8,0,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step95530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95531⟩, True.intro⟩, step95532⟩, step95533⟩, True.intro⟩, True.intro⟩, step95534⟩, True.intro⟩, step95535⟩, True.intro⟩
  decide +kernel

theorem step95536 : Forces 13 101 10 [3,1,0,0,8,0,5,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95537 : Forces 13 101 10 [3,1,9,0,8,0,5,6,0,7,0,2] [] Required := by
  refine priced 10000 [(526,p 0x3262d464a4a0524e44831468a41852082902),(1053,p 0x3262d454a4a04a4e44831458841842082102),(526,p 0xc5ac4a52),(790,p 0x62d6)] ?_
  decide +kernel

theorem step95538 : Forces 13 101 10 [3,1,0,9,8,0,5,6,0,7,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step95539 : Forces 13 101 10 [3,1,0,0,8,9,5,6,0,7,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95540 : Forces 13 101 10 [3,1,0,0,8,0,5,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step95541 : Forces 13 101 10 [3,1,0,0,8,0,5,6,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46573 : Forces 13 101 9 [3,1,0,0,8,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step95536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95537⟩, step95538⟩, True.intro⟩, step95539⟩, True.intro⟩, True.intro⟩, step95540⟩, True.intro⟩, step95541⟩, True.intro⟩
  decide +kernel

theorem step95542 : Forces 13 101 10 [3,1,0,0,0,8,5,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95543 : Forces 13 101 10 [3,1,9,0,0,8,5,6,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step160014 : Forces 13 101 11 [3,1,0,9,0,8,5,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160015 : Forces 13 101 11 [3,1,10,9,0,8,5,6,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step160016 : Forces 13 101 11 [3,1,0,9,10,8,5,6,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step160017 : Forces 13 101 11 [3,1,0,9,0,8,5,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step160018 : Forces 13 101 11 [3,1,0,9,0,8,5,6,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step95544 : Forces 13 101 10 [3,1,0,9,0,8,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step160014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160015⟩, True.intro⟩, step160016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160017⟩, True.intro⟩, step160018⟩, True.intro⟩
  decide +kernel

theorem step95545 : Forces 13 101 10 [3,1,0,0,9,8,5,6,0,7,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95546 : Forces 13 101 10 [3,1,0,0,0,8,5,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step95547 : Forces 13 101 10 [3,1,0,0,0,8,5,6,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46574 : Forces 13 101 9 [3,1,0,0,0,8,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step95542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95543⟩, step95544⟩, step95545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95546⟩, True.intro⟩, step95547⟩, True.intro⟩
  decide +kernel

theorem step46575 : Forces 13 101 9 [3,1,0,0,0,0,5,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step95548 : Forces 13 101 10 [3,1,0,0,0,0,5,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step95549 : Forces 13 101 10 [3,1,9,0,0,0,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step340335 : Forces 13 101 13 [3,1,0,9,0,0,5,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step340336 : Forces 13 101 13 [3,1,12,9,0,0,5,6,0,7,8,2] [] Required := by
  refine priced 4 [(1,p 0x4c94a08962948),(1,p 0x4c94a06962948)] ?_
  decide +kernel

theorem step399258 : Forces 13 101 14 [3,1,0,9,12,0,5,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399259 : Forces 13 101 14 [3,1,13,9,12,0,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430313 : Forces 13 101 15 [3,1,0,9,12,13,5,6,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430314 : Forces 13 101 15 [3,1,14,9,12,13,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430315 : Forces 13 101 15 [3,1,0,9,12,13,5,6,14,7,8,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step399260 : Forces 13 101 14 [3,1,0,9,12,13,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step430313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399261 : Forces 13 101 14 [3,1,0,9,12,0,5,6,13,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step340337 : Forces 13 101 13 [3,1,0,9,12,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step399258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399259⟩, True.intro⟩, True.intro⟩, step399260⟩, True.intro⟩, True.intro⟩, step399261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340338 : Forces 13 101 13 [3,1,0,9,0,12,5,6,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step340339 : Forces 13 101 13 [3,1,0,9,0,0,5,6,12,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step244342 : Forces 13 101 12 [3,1,0,9,0,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step340335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340336⟩, True.intro⟩, step340337⟩, step340338⟩, True.intro⟩, True.intro⟩, step340339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160019 : Forces 13 101 11 [3,1,0,9,0,0,5,6,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step244342
  decide +kernel

theorem step95550 : Forces 13 101 10 [3,1,0,9,0,0,5,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step160019
  decide +kernel

theorem step340340 : Forces 13 101 13 [3,1,0,0,9,0,5,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step340341 : Forces 13 101 13 [3,1,12,0,9,0,5,6,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step399262 : Forces 13 101 14 [3,1,0,12,9,0,5,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399263 : Forces 13 101 14 [3,1,13,12,9,0,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430316 : Forces 13 101 15 [3,1,0,12,9,13,5,6,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430317 : Forces 13 101 15 [3,1,14,12,9,13,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430318 : Forces 13 101 15 [3,1,0,12,9,13,5,6,14,7,8,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step399264 : Forces 13 101 14 [3,1,0,12,9,13,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step430316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399265 : Forces 13 101 14 [3,1,0,12,9,0,5,6,13,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step340342 : Forces 13 101 13 [3,1,0,12,9,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step399262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399263⟩, True.intro⟩, True.intro⟩, step399264⟩, True.intro⟩, True.intro⟩, step399265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340343 : Forces 13 101 13 [3,1,0,0,9,12,5,6,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step340344 : Forces 13 101 13 [3,1,0,0,9,0,5,6,12,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step244343 : Forces 13 101 12 [3,1,0,0,9,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step340340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340341⟩, step340342⟩, True.intro⟩, step340343⟩, True.intro⟩, True.intro⟩, step340344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160020 : Forces 13 101 11 [3,1,0,0,9,0,5,6,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step244343
  decide +kernel

theorem step95551 : Forces 13 101 10 [3,1,0,0,9,0,5,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step160020
  decide +kernel

theorem step95552 : Forces 13 101 10 [3,1,0,0,0,9,5,6,0,7,8,2] [] Required := by
  refine priced 10004 [(556,p 0xc96940a49c4a4c44f24418820c2),(2222,p 0x264a503491c318818c2),(1666,p 0x162108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step95553 : Forces 13 101 10 [3,1,0,0,0,0,5,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step46576 : Forces 13 101 9 [3,1,0,0,0,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step95548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95549⟩, step95550⟩, step95551⟩, step95552⟩, True.intro⟩, True.intro⟩, step95553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20377 : Forces 13 101 8 [3,1,0,0,0,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step46570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46571⟩, step46572⟩, step46573⟩, step46574⟩, True.intro⟩, True.intro⟩, step46575⟩, True.intro⟩, step46576⟩, True.intro⟩
  decide +kernel

end Pure13L101
