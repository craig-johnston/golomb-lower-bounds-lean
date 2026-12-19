import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46549 : Forces 13 101 9 [3,1,0,7,0,0,5,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step46550 : Forces 13 101 9 [3,1,8,7,0,0,5,6,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1965925281293913c52902946),(1,p 0x1965525281293913c52902946)] ?_
  decide +kernel

theorem step46551 : Forces 13 101 9 [3,1,0,7,8,0,5,6,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step95488 : Forces 13 101 10 [3,1,0,7,0,8,5,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step95489 : Forces 13 101 10 [3,1,9,7,0,8,5,6,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step95490 : Forces 13 101 10 [3,1,0,7,9,8,5,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step95491 : Forces 13 101 10 [3,1,0,7,0,8,5,6,9,0,0,2] [] Required := by
  refine priced 9996 [(103,p 0x32c98a48c520628e31462a494844818838c2),(35,p 0x32c98a48c520628e2d4626494844818838c2),(103,p 0x32c98a48c520628e2d4626494834618830c2),(1069,p 0x65931491e314824418820c2)] ?_
  decide +kernel

theorem step159993 : Forces 13 101 11 [3,1,0,7,0,8,5,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159994 : Forces 13 101 11 [3,1,10,7,0,8,5,6,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step159995 : Forces 13 101 11 [3,1,0,7,10,8,5,6,0,9,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step159996 : Forces 13 101 11 [3,1,0,7,0,8,5,6,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step159997 : Forces 13 101 11 [3,1,0,7,0,8,5,6,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step95492 : Forces 13 101 10 [3,1,0,7,0,8,5,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step159993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159994⟩, True.intro⟩, step159995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159996⟩, True.intro⟩, step159997⟩, True.intro⟩
  decide +kernel

theorem step95493 : Forces 13 101 10 [3,1,0,7,0,8,5,6,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46552 : Forces 13 101 9 [3,1,0,7,0,8,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step95488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95489⟩, True.intro⟩, step95490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95491⟩, step95492⟩, step95493⟩, True.intro⟩
  decide +kernel

theorem step46553 : Forces 13 101 9 [3,1,0,7,0,0,5,6,8,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step95494 : Forces 13 101 10 [3,1,0,7,0,0,5,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95495 : Forces 13 101 10 [3,1,9,7,0,0,5,6,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step95496 : Forces 13 101 10 [3,1,0,7,9,0,5,6,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step159998 : Forces 13 101 11 [3,1,0,7,0,9,5,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159999 : Forces 13 101 11 [3,1,10,7,0,9,5,6,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step160000 : Forces 13 101 11 [3,1,0,7,10,9,5,6,0,8,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step160001 : Forces 13 101 11 [3,1,0,7,0,9,5,6,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step160002 : Forces 13 101 11 [3,1,0,7,0,9,5,6,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step95497 : Forces 13 101 10 [3,1,0,7,0,9,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step159998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159999⟩, True.intro⟩, step160000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160001⟩, True.intro⟩, step160002⟩, True.intro⟩
  decide +kernel

theorem step95498 : Forces 13 101 10 [3,1,0,7,0,0,5,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step95499 : Forces 13 101 10 [3,1,0,7,0,0,5,6,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46554 : Forces 13 101 9 [3,1,0,7,0,0,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step95494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95495⟩, True.intro⟩, step95496⟩, step95497⟩, True.intro⟩, True.intro⟩, step95498⟩, True.intro⟩, step95499⟩, True.intro⟩
  decide +kernel

theorem step95500 : Forces 13 101 10 [3,1,0,7,0,0,5,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95501 : Forces 13 101 10 [3,1,9,7,0,0,5,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step340308 : Forces 13 101 13 [3,1,0,7,9,0,5,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340309 : Forces 13 101 13 [3,1,12,7,9,0,5,6,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step340310 : Forces 13 101 13 [3,1,0,7,9,12,5,6,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step340311 : Forces 13 101 13 [3,1,0,7,9,0,5,6,12,0,8,2] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c831441882c518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step399232 : Forces 13 101 14 [3,1,0,7,9,0,5,6,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399233 : Forces 13 101 14 [3,1,13,7,9,0,5,6,0,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step399234 : Forces 13 101 14 [3,1,0,7,9,13,5,6,0,12,8,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step399235 : Forces 13 101 14 [3,1,0,7,9,0,5,6,13,12,8,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step340312 : Forces 13 101 13 [3,1,0,7,9,0,5,6,0,12,8,2] [] Required := by
  refine splitGap ?_ step399232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399233⟩, True.intro⟩, True.intro⟩, step399234⟩, True.intro⟩, True.intro⟩, step399235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244335 : Forces 13 101 12 [3,1,0,7,9,0,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step340308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340309⟩, True.intro⟩, True.intro⟩, step340310⟩, True.intro⟩, True.intro⟩, step340311⟩, step340312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160003 : Forces 13 101 11 [3,1,0,7,9,0,5,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step244335
  decide +kernel

theorem step95502 : Forces 13 101 10 [3,1,0,7,9,0,5,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160003
  decide +kernel

theorem step340313 : Forces 13 101 13 [3,1,0,7,0,9,5,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step340314 : Forces 13 101 13 [3,1,12,7,0,9,5,6,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step399236 : Forces 13 101 14 [3,1,0,7,12,9,5,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399237 : Forces 13 101 14 [3,1,13,7,12,9,5,6,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step399238 : Forces 13 101 14 [3,1,0,7,12,9,5,6,13,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step399239 : Forces 13 101 14 [3,1,0,7,12,9,5,6,0,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step340315 : Forces 13 101 13 [3,1,0,7,12,9,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step399236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399238⟩, step399239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399240 : Forces 13 101 14 [3,1,0,7,0,9,5,6,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399241 : Forces 13 101 14 [3,1,13,7,0,9,5,6,12,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step399242 : Forces 13 101 14 [3,1,0,7,13,9,5,6,12,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step399243 : Forces 13 101 14 [3,1,0,7,0,9,5,6,12,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step340316 : Forces 13 101 13 [3,1,0,7,0,9,5,6,12,0,8,2] [] Required := by
  refine splitGap ?_ step399240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399241⟩, True.intro⟩, step399242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340317 : Forces 13 101 13 [3,1,0,7,0,9,5,6,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step244336 : Forces 13 101 12 [3,1,0,7,0,9,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step340313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340314⟩, True.intro⟩, step340315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340316⟩, step340317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160004 : Forces 13 101 11 [3,1,0,7,0,9,5,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step244336
  decide +kernel

theorem step95503 : Forces 13 101 10 [3,1,0,7,0,9,5,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160004
  decide +kernel

theorem step95504 : Forces 13 101 10 [3,1,0,7,0,0,5,6,9,0,8,2] [] Required := by
  refine priced 99 [(8,p 0x19314918a40a51c9a239482c518828c2),(1,p 0xc98a48a5209a239482c518828c2),(3,p 0x64a52489a294824418820c2),(6,p 0x318c)] ?_
  decide +kernel

theorem step340318 : Forces 13 101 13 [3,1,0,7,0,0,5,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step340319 : Forces 13 101 13 [3,1,12,7,0,0,5,6,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step340320 : Forces 13 101 13 [3,1,0,7,12,0,5,6,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step340321 : Forces 13 101 13 [3,1,0,7,0,12,5,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step340322 : Forces 13 101 13 [3,1,0,7,0,0,5,6,12,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step244337 : Forces 13 101 12 [3,1,0,7,0,0,5,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step340318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340319⟩, True.intro⟩, step340320⟩, step340321⟩, True.intro⟩, True.intro⟩, step340322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160005 : Forces 13 101 11 [3,1,0,7,0,0,5,6,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step244337
  decide +kernel

theorem step95505 : Forces 13 101 10 [3,1,0,7,0,0,5,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step160005
  decide +kernel

theorem step46555 : Forces 13 101 9 [3,1,0,7,0,0,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step95500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95501⟩, True.intro⟩, step95502⟩, step95503⟩, True.intro⟩, True.intro⟩, step95504⟩, step95505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20373 : Forces 13 101 8 [3,1,0,7,0,0,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step46549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46550⟩, True.intro⟩, step46551⟩, step46552⟩, True.intro⟩, True.intro⟩, step46553⟩, step46554⟩, step46555⟩, True.intro⟩
  decide +kernel

theorem step46556 : Forces 13 101 9 [3,1,0,0,7,0,5,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step46557 : Forces 13 101 9 [3,1,8,0,7,0,5,6,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65964a4a0524e44831468a41852082902),(1,p 0x65954a4a04a4e44831458a41852082102),(3,p 0x195494a4318c)] ?_
  decide +kernel

theorem step46558 : Forces 13 101 9 [3,1,0,8,7,0,5,6,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step46559 : Forces 13 101 9 [3,1,0,0,7,8,5,6,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step46560 : Forces 13 101 9 [3,1,0,0,7,0,5,6,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step95506 : Forces 13 101 10 [3,1,0,0,7,0,5,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95507 : Forces 13 101 10 [3,1,9,0,7,0,5,6,0,8,0,2] [] Required := by
  refine priced 10000 [(526,p 0x3262d464a4a0524e44831468a41852082902),(1053,p 0x3262d454a4a04a4e44831458841842082102),(526,p 0xc5ac4a52),(790,p 0x62d6)] ?_
  decide +kernel

theorem step95508 : Forces 13 101 10 [3,1,0,9,7,0,5,6,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step95509 : Forces 13 101 10 [3,1,0,0,7,9,5,6,0,8,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95510 : Forces 13 101 10 [3,1,0,0,7,0,5,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step95511 : Forces 13 101 10 [3,1,0,0,7,0,5,6,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46561 : Forces 13 101 9 [3,1,0,0,7,0,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step95506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95507⟩, step95508⟩, True.intro⟩, step95509⟩, True.intro⟩, True.intro⟩, step95510⟩, True.intro⟩, step95511⟩, True.intro⟩
  decide +kernel

theorem step95512 : Forces 13 101 10 [3,1,0,0,7,0,5,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95513 : Forces 13 101 10 [3,1,9,0,7,0,5,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step340323 : Forces 13 101 13 [3,1,0,9,7,0,5,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340324 : Forces 13 101 13 [3,1,12,9,7,0,5,6,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step340325 : Forces 13 101 13 [3,1,0,9,7,12,5,6,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step340326 : Forces 13 101 13 [3,1,0,9,7,0,5,6,12,0,8,2] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c831441882c518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step399244 : Forces 13 101 14 [3,1,0,9,7,0,5,6,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399245 : Forces 13 101 14 [3,1,13,9,7,0,5,6,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step399246 : Forces 13 101 14 [3,1,0,9,7,13,5,6,0,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step399247 : Forces 13 101 14 [3,1,0,9,7,0,5,6,13,12,8,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step340327 : Forces 13 101 13 [3,1,0,9,7,0,5,6,0,12,8,2] [] Required := by
  refine splitGap ?_ step399244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399245⟩, True.intro⟩, True.intro⟩, step399246⟩, True.intro⟩, True.intro⟩, step399247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244338 : Forces 13 101 12 [3,1,0,9,7,0,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step340323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340324⟩, True.intro⟩, True.intro⟩, step340325⟩, True.intro⟩, True.intro⟩, step340326⟩, step340327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160006 : Forces 13 101 11 [3,1,0,9,7,0,5,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step244338
  decide +kernel

theorem step95514 : Forces 13 101 10 [3,1,0,9,7,0,5,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160006
  decide +kernel

theorem step95515 : Forces 13 101 10 [3,1,0,0,7,9,5,6,0,0,8,2] [] Required := by
  refine priced 10002 [(244,p 0x1964c4a0624e312614929344818838c2),(244,p 0x1964c4a0524e25261292912c518828c2),(1219,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step95516 : Forces 13 101 10 [3,1,0,0,7,0,5,6,9,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step340328 : Forces 13 101 13 [3,1,0,0,7,0,5,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step430304 : Forces 13 101 15 [3,1,12,0,7,0,5,6,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step443650 : Forces 13 101 16 [3,1,12,14,7,0,5,6,0,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step443651 : Forces 13 101 16 [3,1,12,14,7,15,5,6,0,9,8,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step443652 : Forces 13 101 16 [3,1,12,14,7,0,5,6,15,9,8,2] [] Required := by
  refine collision 1 5 8 12 34 ?_
  decide +kernel

theorem step430305 : Forces 13 101 15 [3,1,12,14,7,0,5,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step443650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443651⟩, True.intro⟩, True.intro⟩, step443652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430306 : Forces 13 101 15 [3,1,12,0,7,14,5,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step443653 : Forces 13 101 16 [3,1,12,0,7,0,5,6,14,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step443654 : Forces 13 101 16 [3,1,12,15,7,0,5,6,14,9,8,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step443655 : Forces 13 101 16 [3,1,12,0,7,15,5,6,14,9,8,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step430307 : Forces 13 101 15 [3,1,12,0,7,0,5,6,14,9,8,2] [] Required := by
  refine splitGap ?_ step443653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443654⟩, True.intro⟩, step443655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399248 : Forces 13 101 14 [3,1,12,0,7,0,5,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step430304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430305⟩, True.intro⟩, step430306⟩, True.intro⟩, True.intro⟩, step430307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340329 : Forces 13 101 13 [3,1,12,0,7,0,5,6,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step399248
  decide +kernel

theorem step340330 : Forces 13 101 13 [3,1,0,12,7,0,5,6,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step340331 : Forces 13 101 13 [3,1,0,0,7,12,5,6,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step340332 : Forces 13 101 13 [3,1,0,0,7,0,5,6,12,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step244339 : Forces 13 101 12 [3,1,0,0,7,0,5,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step340328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340329⟩, step340330⟩, True.intro⟩, step340331⟩, True.intro⟩, True.intro⟩, step340332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160007 : Forces 13 101 11 [3,1,0,0,7,0,5,6,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step244339
  decide +kernel

theorem step95517 : Forces 13 101 10 [3,1,0,0,7,0,5,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step160007
  decide +kernel

theorem step46562 : Forces 13 101 9 [3,1,0,0,7,0,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step95512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95513⟩, step95514⟩, True.intro⟩, step95515⟩, True.intro⟩, True.intro⟩, step95516⟩, step95517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20374 : Forces 13 101 8 [3,1,0,0,7,0,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step46556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46557⟩, step46558⟩, True.intro⟩, step46559⟩, True.intro⟩, True.intro⟩, step46560⟩, step46561⟩, step46562⟩, True.intro⟩
  decide +kernel

theorem step46563 : Forces 13 101 9 [3,1,0,0,0,7,5,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step46564 : Forces 13 101 9 [3,1,8,0,0,7,5,6,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step46565 : Forces 13 101 9 [3,1,0,8,0,7,5,6,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x65964a4a04a4e252622394824418820c2),(834,p 0x32caa4a5025271e314824418820c2),(833,p 0x325294)] ?_
  decide +kernel

theorem step46566 : Forces 13 101 9 [3,1,0,0,8,7,5,6,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step46567 : Forces 13 101 9 [3,1,0,0,0,7,5,6,8,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step95518 : Forces 13 101 10 [3,1,0,0,0,7,5,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95519 : Forces 13 101 10 [3,1,9,0,0,7,5,6,0,8,0,2] [] Required := by
  refine priced 10007 [(216,p 0x3262d464c4a0524e29262689041882083902),(258,p 0x3262d454a4a04a4e25261e58841842082102),(431,p 0xc98b51525281a58841842082102),(259,p 0xc98b51525281a48841842082102),(733,p 0xc96b51525281a2108),(689,p 0xc96b51325281a2108)] ?_
  decide +kernel

theorem step95520 : Forces 13 101 10 [3,1,0,9,0,7,5,6,0,8,0,2] [] Required := by
  refine priced 10002 [(444,p 0x3262d464a4a0524e252622394824418820c2),(1112,p 0x19316a2a5250252722314824418820c2),(111,p 0x64c5a8a92940949c314a24418820c2),(1222,p 0x62d6)] ?_
  decide +kernel

theorem step95521 : Forces 13 101 10 [3,1,0,0,9,7,5,6,0,8,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95522 : Forces 13 101 10 [3,1,0,0,0,7,5,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step95523 : Forces 13 101 10 [3,1,0,0,0,7,5,6,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46568 : Forces 13 101 9 [3,1,0,0,0,7,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step95518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95519⟩, step95520⟩, step95521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95522⟩, True.intro⟩, step95523⟩, True.intro⟩
  decide +kernel

theorem step95524 : Forces 13 101 10 [3,1,0,0,0,7,5,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step95525 : Forces 13 101 10 [3,1,9,0,0,7,5,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step399249 : Forces 13 101 14 [3,1,0,9,0,7,5,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step399250 : Forces 13 101 14 [3,1,13,9,0,7,5,6,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step399251 : Forces 13 101 14 [3,1,0,9,13,7,5,6,0,0,8,2] [] Required := by
  refine priced 42 [(2,p 0xcb26250312718930a4944a4844818840c2),(1,p 0x195494a04a4e24418820c2)] ?_
  decide +kernel

theorem step399252 : Forces 13 101 14 [3,1,0,9,0,7,5,6,13,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x325292294822314824418820c2)] ?_
  decide +kernel

theorem step430308 : Forces 13 101 15 [3,1,0,9,0,7,5,6,0,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430309 : Forces 13 101 15 [3,1,14,9,0,7,5,6,0,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step430310 : Forces 13 101 15 [3,1,0,9,14,7,5,6,0,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step443656 : Forces 13 101 16 [3,1,0,9,0,7,5,6,14,13,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step443657 : Forces 13 101 16 [3,1,15,9,0,7,5,6,14,13,8,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step443658 : Forces 13 101 16 [3,1,0,9,15,7,5,6,14,13,8,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step430311 : Forces 13 101 15 [3,1,0,9,0,7,5,6,14,13,8,2] [] Required := by
  refine splitGap ?_ step443656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443657⟩, True.intro⟩, step443658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399253 : Forces 13 101 14 [3,1,0,9,0,7,5,6,0,13,8,2] [] Required := by
  refine splitGap ?_ step430308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430309⟩, True.intro⟩, step430310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340333 : Forces 13 101 13 [3,1,0,9,0,7,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step399249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399250⟩, True.intro⟩, step399251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399252⟩, step399253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244340 : Forces 13 101 12 [3,1,0,9,0,7,5,6,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step340333
  decide +kernel

theorem step160008 : Forces 13 101 11 [3,1,0,9,0,7,5,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step244340
  decide +kernel

theorem step95526 : Forces 13 101 10 [3,1,0,9,0,7,5,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160008
  decide +kernel

theorem step95527 : Forces 13 101 10 [3,1,0,0,9,7,5,6,0,0,8,2] [] Required := by
  refine priced 10002 [(244,p 0x1964c4a0624e312614929344818838c2),(244,p 0x1964c4a0524e25261292912c518828c2),(1219,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step95528 : Forces 13 101 10 [3,1,0,0,0,7,5,6,9,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95529 : Forces 13 101 10 [3,1,0,0,0,7,5,6,0,9,8,2] [] Required := by
  refine priced 9999 [(833,p 0xc94940a49c4a4c44f24418820c2),(417,p 0x2a4a503cb1c318818c2),(1250,p 0x4a523491c318818c2),(2083,p 0x2108)] ?_
  decide +kernel

theorem step46569 : Forces 13 101 9 [3,1,0,0,0,7,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step95524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95525⟩, step95526⟩, step95527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95528⟩, step95529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20375 : Forces 13 101 8 [3,1,0,0,0,7,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step46563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46564⟩, step46565⟩, step46566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46567⟩, step46568⟩, step46569⟩, True.intro⟩
  decide +kernel

theorem step20376 : Forces 13 101 8 [3,1,0,0,0,0,5,6,7,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb26292314816a3934d12c518828c2),(277,p 0xcb26292314816a39344d2c518828c2),(834,p 0xc94a50f2c91c318818c2),(555,p 0xb5ac2108)] ?_
  decide +kernel

end Pure13L101
