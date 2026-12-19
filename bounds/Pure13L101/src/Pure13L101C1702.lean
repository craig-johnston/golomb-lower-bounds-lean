import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43232 : Forces 13 101 9 [1,0,0,0,7,0,6,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step233672 : Forces 13 101 12 [1,8,0,0,7,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step328744 : Forces 13 101 13 [1,8,11,0,7,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step328745 : Forces 13 101 13 [1,8,11,12,7,0,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step328746 : Forces 13 101 13 [1,8,11,0,7,12,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step394379 : Forces 13 101 14 [1,8,11,0,7,0,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step394380 : Forces 13 101 14 [1,8,11,13,7,0,6,4,12,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step394381 : Forces 13 101 14 [1,8,11,0,7,13,6,4,12,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394382 : Forces 13 101 14 [1,8,11,0,7,0,6,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328747 : Forces 13 101 13 [1,8,11,0,7,0,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394380⟩, True.intro⟩, step394381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394383 : Forces 13 101 14 [1,8,11,0,7,0,6,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step394384 : Forces 13 101 14 [1,8,11,13,7,0,6,4,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step394385 : Forces 13 101 14 [1,8,11,0,7,13,6,4,0,12,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394386 : Forces 13 101 14 [1,8,11,0,7,0,6,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step328748 : Forces 13 101 13 [1,8,11,0,7,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step394383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394384⟩, True.intro⟩, step394385⟩, True.intro⟩, True.intro⟩, step394386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233673 : Forces 13 101 12 [1,8,11,0,7,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328745⟩, True.intro⟩, step328746⟩, True.intro⟩, True.intro⟩, step328747⟩, step328748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328749 : Forces 13 101 13 [1,8,0,11,7,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step394387 : Forces 13 101 14 [1,8,12,11,7,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394388 : Forces 13 101 14 [1,8,12,11,7,13,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step394389 : Forces 13 101 14 [1,8,12,11,7,0,6,4,13,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step394390 : Forces 13 101 14 [1,8,12,11,7,0,6,4,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step328750 : Forces 13 101 13 [1,8,12,11,7,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394388⟩, True.intro⟩, True.intro⟩, step394389⟩, step394390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328751 : Forces 13 101 13 [1,8,0,11,7,12,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step328752 : Forces 13 101 13 [1,8,0,11,7,0,6,4,12,0,3,2] [] Required := by
  refine priced 9999 [(286,p 0xc98a48c520628e4c931441883c518828c2),(285,p 0xc98a48c520628e4c931441882c518828c2),(286,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step394391 : Forces 13 101 14 [1,8,0,11,7,0,6,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step428359 : Forces 13 101 15 [1,8,13,11,7,0,6,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step428360 : Forces 13 101 15 [1,8,13,11,7,14,6,4,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step428361 : Forces 13 101 15 [1,8,13,11,7,0,6,4,14,12,3,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step394392 : Forces 13 101 14 [1,8,13,11,7,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428360⟩, True.intro⟩, True.intro⟩, step428361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428362 : Forces 13 101 15 [1,8,0,11,7,13,6,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428363 : Forces 13 101 15 [1,8,14,11,7,13,6,4,0,12,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step428364 : Forces 13 101 15 [1,8,0,11,7,13,6,4,14,12,3,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step394393 : Forces 13 101 14 [1,8,0,11,7,13,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394394 : Forces 13 101 14 [1,8,0,11,7,0,6,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step328753 : Forces 13 101 13 [1,8,0,11,7,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step394391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394392⟩, True.intro⟩, True.intro⟩, step394393⟩, True.intro⟩, True.intro⟩, step394394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233674 : Forces 13 101 12 [1,8,0,11,7,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328750⟩, True.intro⟩, True.intro⟩, step328751⟩, True.intro⟩, True.intro⟩, step328752⟩, step328753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328754 : Forces 13 101 13 [1,8,0,0,7,11,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step328755 : Forces 13 101 13 [1,8,12,0,7,11,6,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step394395 : Forces 13 101 14 [1,8,0,12,7,11,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step394396 : Forces 13 101 14 [1,8,13,12,7,11,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step394397 : Forces 13 101 14 [1,8,0,12,7,11,6,4,13,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step394398 : Forces 13 101 14 [1,8,0,12,7,11,6,4,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328756 : Forces 13 101 13 [1,8,0,12,7,11,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394397⟩, step394398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328757 : Forces 13 101 13 [1,8,0,0,7,11,6,4,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x326292314818a39134518828c2)] ?_
  decide +kernel

theorem step328758 : Forces 13 101 13 [1,8,0,0,7,11,6,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233675 : Forces 13 101 12 [1,8,0,0,7,11,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328755⟩, step328756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328757⟩, step328758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233676 : Forces 13 101 12 [1,8,0,0,7,0,6,4,11,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262913c518828c2),(416,p 0x19314918a40c51c99262912c518828c2)] ?_
  decide +kernel

theorem step328759 : Forces 13 101 13 [1,8,0,0,7,0,6,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step394399 : Forces 13 101 14 [1,8,12,0,7,0,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step394400 : Forces 13 101 14 [1,8,12,13,7,0,6,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step394401 : Forces 13 101 14 [1,8,12,0,7,13,6,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step394402 : Forces 13 101 14 [1,8,12,0,7,0,6,4,13,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step328760 : Forces 13 101 13 [1,8,12,0,7,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394400⟩, True.intro⟩, step394401⟩, True.intro⟩, True.intro⟩, step394402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394403 : Forces 13 101 14 [1,8,0,12,7,0,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step443022 : Forces 13 101 16 [1,8,13,12,7,0,6,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step443023 : Forces 13 101 16 [1,8,13,12,7,15,6,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step443024 : Forces 13 101 16 [1,8,13,12,7,0,6,4,15,11,3,2] [] Required := by
  refine collision 1 4 7 11 33 ?_
  decide +kernel

theorem step428365 : Forces 13 101 15 [1,8,13,12,7,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step443022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443023⟩, True.intro⟩, True.intro⟩, step443024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394404 : Forces 13 101 14 [1,8,13,12,7,0,6,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step428365
  decide +kernel

theorem step394405 : Forces 13 101 14 [1,8,0,12,7,13,6,4,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step394406 : Forces 13 101 14 [1,8,0,12,7,0,6,4,13,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step328761 : Forces 13 101 13 [1,8,0,12,7,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394404⟩, True.intro⟩, True.intro⟩, step394405⟩, True.intro⟩, True.intro⟩, step394406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394407 : Forces 13 101 14 [1,8,0,0,7,12,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step394408 : Forces 13 101 14 [1,8,13,0,7,12,6,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step443025 : Forces 13 101 16 [1,8,0,13,7,12,6,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450428 : Forces 13 101 18 [1,8,15,13,7,12,6,4,0,11,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450429 : Forces 13 101 18 [1,8,15,13,7,12,6,4,17,11,3,2] [] Required := by
  refine collision 2 4 8 10 28 ?_
  decide +kernel

theorem step448859 : Forces 13 101 17 [1,8,15,13,7,12,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step450428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443026 : Forces 13 101 16 [1,8,15,13,7,12,6,4,0,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448859
  decide +kernel

theorem step443027 : Forces 13 101 16 [1,8,0,13,7,12,6,4,15,11,3,2] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step428366 : Forces 13 101 15 [1,8,0,13,7,12,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step443025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394409 : Forces 13 101 14 [1,8,0,13,7,12,6,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step428366
  decide +kernel

theorem step394410 : Forces 13 101 14 [1,8,0,0,7,12,6,4,13,11,3,2] [] Required := by
  refine collision 4 8 8 12 29 ?_
  decide +kernel

theorem step328762 : Forces 13 101 13 [1,8,0,0,7,12,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394408⟩, step394409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328763 : Forces 13 101 13 [1,8,0,0,7,0,6,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233677 : Forces 13 101 12 [1,8,0,0,7,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328760⟩, step328761⟩, True.intro⟩, step328762⟩, True.intro⟩, True.intro⟩, step328763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152820 : Forces 13 101 11 [1,8,0,0,7,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233673⟩, step233674⟩, True.intro⟩, step233675⟩, True.intro⟩, True.intro⟩, step233676⟩, step233677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89918 : Forces 13 101 10 [1,8,0,0,7,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152820
  decide +kernel

theorem step43233 : Forces 13 101 9 [1,8,0,0,7,0,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89918
  decide +kernel

theorem step89919 : Forces 13 101 10 [1,0,8,0,7,0,6,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step89920 : Forces 13 101 10 [1,9,8,0,7,0,6,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step233678 : Forces 13 101 12 [1,0,8,9,7,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step394411 : Forces 13 101 14 [1,11,8,9,7,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394412 : Forces 13 101 14 [1,11,8,9,7,13,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394413 : Forces 13 101 14 [1,11,8,9,7,0,6,4,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step394414 : Forces 13 101 14 [1,11,8,9,7,0,6,4,0,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step328764 : Forces 13 101 13 [1,11,8,9,7,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394412⟩, True.intro⟩, True.intro⟩, step394413⟩, step394414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233679 : Forces 13 101 12 [1,11,8,9,7,0,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step328764
  decide +kernel

theorem step233680 : Forces 13 101 12 [1,0,8,9,7,11,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step233681 : Forces 13 101 12 [1,0,8,9,7,0,6,4,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c8314418818c3162882)] ?_
  decide +kernel

theorem step233682 : Forces 13 101 12 [1,0,8,9,7,0,6,4,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step152821 : Forces 13 101 11 [1,0,8,9,7,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233680⟩, True.intro⟩, True.intro⟩, step233681⟩, step233682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89921 : Forces 13 101 10 [1,0,8,9,7,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152821
  decide +kernel

theorem step89922 : Forces 13 101 10 [1,0,8,0,7,9,6,4,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0624e25261292911c83162882),(833,p 0x653252812938b10830e1882),(417,p 0x32992940b10830e1882),(416,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step89923 : Forces 13 101 10 [1,0,8,0,7,0,6,4,9,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step233683 : Forces 13 101 12 [1,0,8,0,7,0,6,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step233684 : Forces 13 101 12 [1,11,8,0,7,0,6,4,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step233685 : Forces 13 101 12 [1,0,8,11,7,0,6,4,0,9,3,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0624e4c831441881cc3162882),(653,p 0x64c4a05a4e448314398818c3162882),(1521,p 0x18c60a1082)] ?_
  decide +kernel

theorem step233686 : Forces 13 101 12 [1,0,8,0,7,11,6,4,0,9,3,2] [] Required := by
  refine priced 10006 [(455,p 0x64c4a0624e2d261292911c83162882),(1363,p 0x992940b10830e1882),(455,p 0xa1082)] ?_
  decide +kernel

theorem step233687 : Forces 13 101 12 [1,0,8,0,7,0,6,4,11,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step152822 : Forces 13 101 11 [1,0,8,0,7,0,6,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step233683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233684⟩, True.intro⟩, step233685⟩, True.intro⟩, step233686⟩, True.intro⟩, True.intro⟩, step233687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89924 : Forces 13 101 10 [1,0,8,0,7,0,6,4,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step152822
  decide +kernel

theorem step43234 : Forces 13 101 9 [1,0,8,0,7,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89920⟩, True.intro⟩, step89921⟩, True.intro⟩, step89922⟩, True.intro⟩, True.intro⟩, step89923⟩, step89924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89925 : Forces 13 101 10 [1,0,0,8,7,0,6,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step89926 : Forces 13 101 10 [1,9,0,8,7,0,6,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step233688 : Forces 13 101 12 [1,0,9,8,7,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step394415 : Forces 13 101 14 [1,11,9,8,7,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394416 : Forces 13 101 14 [1,11,9,8,7,13,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step394417 : Forces 13 101 14 [1,11,9,8,7,0,6,4,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step428367 : Forces 13 101 15 [1,11,9,8,7,0,6,4,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step428368 : Forces 13 101 15 [1,11,9,8,7,14,6,4,0,13,3,2] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step428369 : Forces 13 101 15 [1,11,9,8,7,0,6,4,14,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step394418 : Forces 13 101 14 [1,11,9,8,7,0,6,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step428367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428368⟩, True.intro⟩, True.intro⟩, step428369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328765 : Forces 13 101 13 [1,11,9,8,7,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394416⟩, True.intro⟩, True.intro⟩, step394417⟩, step394418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233689 : Forces 13 101 12 [1,11,9,8,7,0,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step328765
  decide +kernel

theorem step233690 : Forces 13 101 12 [1,0,9,8,7,11,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step233691 : Forces 13 101 12 [1,0,9,8,7,0,6,4,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step233692 : Forces 13 101 12 [1,0,9,8,7,0,6,4,0,11,3,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0624e4c831441881cc3162882),(653,p 0x64c4a05a4e448314398818c3162882),(1521,p 0x18c60a1082)] ?_
  decide +kernel

theorem step152823 : Forces 13 101 11 [1,0,9,8,7,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233690⟩, True.intro⟩, True.intro⟩, step233691⟩, step233692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89927 : Forces 13 101 10 [1,0,9,8,7,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152823
  decide +kernel

theorem step89928 : Forces 13 101 10 [1,0,0,8,7,9,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step89929 : Forces 13 101 10 [1,0,0,8,7,0,6,4,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step89930 : Forces 13 101 10 [1,0,0,8,7,0,6,4,0,9,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062883106962882),(1667,p 0x631838a1082)] ?_
  decide +kernel

theorem step43235 : Forces 13 101 9 [1,0,0,8,7,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89926⟩, step89927⟩, True.intro⟩, True.intro⟩, step89928⟩, True.intro⟩, True.intro⟩, step89929⟩, step89930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43236 : Forces 13 101 9 [1,0,0,0,7,8,6,4,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step43237 : Forces 13 101 9 [1,0,0,0,7,0,6,4,8,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step43238 : Forces 13 101 9 [1,0,0,0,7,0,6,4,0,8,3,2] [] Required := by
  refine priced 9998 [(769,p 0x19312818939320c5226962882),(769,p 0x1cc61238a1082),(1154,p 0x38a1082)] ?_
  decide +kernel

theorem step19338 : Forces 13 101 8 [1,0,0,0,7,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43233⟩, step43234⟩, step43235⟩, True.intro⟩, step43236⟩, True.intro⟩, True.intro⟩, step43237⟩, step43238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43239 : Forces 13 101 9 [1,0,0,0,0,7,6,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812938949889e5962882),(1,p 0x32c92940949c79a4922082),(1,p 0x194c94a069638e1882)] ?_
  decide +kernel

theorem step233693 : Forces 13 101 12 [1,8,0,0,0,7,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step233694 : Forces 13 101 12 [1,8,11,0,0,7,6,4,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(3334,p 0x2529162108)] ?_
  decide +kernel

theorem step328766 : Forces 13 101 13 [1,8,0,11,0,7,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step328767 : Forces 13 101 13 [1,8,12,11,0,7,6,4,0,0,3,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a5025271e2948),(1666,p 0x32992940949c314a)] ?_
  decide +kernel

theorem step428370 : Forces 13 101 15 [1,8,0,11,12,7,6,4,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step428371 : Forces 13 101 15 [1,8,14,11,12,7,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step443028 : Forces 13 101 16 [1,8,0,11,12,7,6,4,14,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443029 : Forces 13 101 16 [1,8,15,11,12,7,6,4,14,0,3,2] [] Required := by
  refine collision 0 3 6 9 24 ?_
  decide +kernel

theorem step443030 : Forces 13 101 16 [1,8,0,11,12,7,6,4,14,15,3,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step428372 : Forces 13 101 15 [1,8,0,11,12,7,6,4,14,0,3,2] [] Required := by
  refine splitGap ?_ step443028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428373 : Forces 13 101 15 [1,8,0,11,12,7,6,4,0,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394419 : Forces 13 101 14 [1,8,0,11,12,7,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step428370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428372⟩, step428373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328768 : Forces 13 101 13 [1,8,0,11,12,7,6,4,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step394419
  decide +kernel

theorem step328769 : Forces 13 101 13 [1,8,0,11,0,7,6,4,12,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step328770 : Forces 13 101 13 [1,8,0,11,0,7,6,4,0,12,3,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step233695 : Forces 13 101 12 [1,8,0,11,0,7,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328767⟩, True.intro⟩, step328768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328769⟩, step328770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233696 : Forces 13 101 12 [1,8,0,0,11,7,6,4,0,0,3,2] [] Required := by
  refine priced 5001 [(139,p 0x1964c4a0624e252612929134518828c2),(833,p 0x653252812938b24318818c2),(278,p 0x65325281218c6)] ?_
  decide +kernel

theorem step233697 : Forces 13 101 12 [1,8,0,0,0,7,6,4,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52859218c6)] ?_
  decide +kernel

theorem step233698 : Forces 13 101 12 [1,8,0,0,0,7,6,4,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a069218c6)] ?_
  decide +kernel

theorem step152824 : Forces 13 101 11 [1,8,0,0,0,7,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233694⟩, step233695⟩, step233696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233697⟩, step233698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89931 : Forces 13 101 10 [1,8,0,0,0,7,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152824
  decide +kernel

theorem step43240 : Forces 13 101 9 [1,8,0,0,0,7,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89931
  decide +kernel

theorem step43241 : Forces 13 101 9 [1,0,8,0,0,7,6,4,0,0,3,2] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(667,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step89932 : Forces 13 101 10 [1,0,0,8,0,7,6,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step89933 : Forces 13 101 10 [1,9,0,8,0,7,6,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step89934 : Forces 13 101 10 [1,0,9,8,0,7,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step89935 : Forces 13 101 10 [1,0,0,8,9,7,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step89936 : Forces 13 101 10 [1,0,0,8,0,7,6,4,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step89937 : Forces 13 101 10 [1,0,0,8,0,7,6,4,0,9,3,2] [] Required := by
  refine priced 10006 [(455,p 0xc98940c49c524c4482906922082),(909,p 0x4a5234529048a1082),(1818,p 0x12948529448a1082),(909,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step43242 : Forces 13 101 9 [1,0,0,8,0,7,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89933⟩, step89934⟩, True.intro⟩, step89935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89936⟩, step89937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43243 : Forces 13 101 9 [1,0,0,0,8,7,6,4,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step43244 : Forces 13 101 9 [1,0,0,0,0,7,6,4,8,0,3,2] [] Required := by
  refine priced 10003 [(143,p 0x326292314818a38c5189a679a3082),(1000,p 0xc98a48a52089a4922082),(143,p 0x64c52479a4922082),(857,p 0x59238a1082)] ?_
  decide +kernel

theorem step43245 : Forces 13 101 9 [1,0,0,0,0,7,6,4,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step19339 : Forces 13 101 8 [1,0,0,0,0,7,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43240⟩, step43241⟩, step43242⟩, step43243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43244⟩, step43245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19340 : Forces 13 101 8 [1,0,0,0,0,0,6,4,7,0,3,2] [] Required := by
  refine priced 9998 [(263,p 0x64c52462903147269a26962882),(263,p 0x64c524629031472699e5962882),(263,p 0x64c524629031472689e5922082),(527,p 0x294a1e59248e1882),(395,p 0x1e59238a1082),(657,p 0x59238a1082)] ?_
  decide +kernel

theorem step19341 : Forces 13 101 8 [1,0,0,0,0,0,6,4,0,7,3,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

end Pure13L101
