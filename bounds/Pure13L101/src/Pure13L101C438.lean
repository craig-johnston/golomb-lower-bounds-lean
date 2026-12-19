import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5901 : Forces 13 101 7 [1,0,5,0,4,0,0,2,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step5902 : Forces 13 101 7 [1,6,5,0,4,0,0,2,0,0,0,3] [] Required := by
  refine priced 9999 [(476,p 0xcb2c98941544831468c41852082902),(476,p 0xcb2b94941344831468a41852082902),(953,p 0xcae99294113463142108),(476,p 0x195494a489a318a)] ?_
  decide +kernel

theorem step5903 : Forces 13 101 7 [1,0,5,6,4,0,0,2,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x65964c4a09a6418a1cc4162882),(1,p 0x6596494a09a2398a18c4122082),(1,p 0x32ca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step5904 : Forces 13 101 7 [1,0,5,0,4,6,0,2,0,0,0,3] [] Required := by
  refine priced 10002 [(893,p 0xcb2c98941324e610728d1883162882),(268,p 0xcb2992941120e610728b10830e1882),(268,p 0x1965325282241cc10840e1882),(178,p 0x3252941ce70e1882),(179,p 0x2e5294)] ?_
  decide +kernel

theorem step5905 : Forces 13 101 7 [1,0,5,0,4,0,6,2,0,0,0,3] [] Required := by
  refine priced 10003 [(39,p 0xcb2c98940c49ca94629120831a3082),(552,p 0xcb2c98940b49c990628f1883162882),(551,p 0xcb2a94940949c890628b1483122082),(472,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step5906 : Forces 13 101 7 [1,0,5,0,4,0,0,2,6,0,0,3] [] Required := by
  refine priced 10 [(1,p 0xcb2629231482a992628d1883162882)] ?_
  decide +kernel

theorem step5907 : Forces 13 101 7 [1,0,5,0,4,0,0,2,0,6,0,3] [] Required := by
  refine priced 10000 [(781,p 0xc98b51931282a890628d1883162882),(313,p 0xc98b51529282288e628b10830e1882),(312,p 0xc98b51525282288e628b10830e1882),(313,p 0x64c5a889a318a10840e1882)] ?_
  decide +kernel

theorem step12859 : Forces 13 101 8 [1,0,5,0,4,0,0,2,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step112948 : Forces 13 101 11 [1,7,5,0,4,0,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step112949 : Forces 13 101 11 [1,7,5,10,4,0,0,2,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step180611 : Forces 13 101 12 [1,7,5,0,4,10,0,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180612 : Forces 13 101 12 [1,7,5,11,4,10,0,2,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step180613 : Forces 13 101 12 [1,7,5,0,4,10,11,2,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step180614 : Forces 13 101 12 [1,7,5,0,4,10,0,2,11,0,6,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step180615 : Forces 13 101 12 [1,7,5,0,4,10,0,2,0,11,6,3] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step112950 : Forces 13 101 11 [1,7,5,0,4,10,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180612⟩, True.intro⟩, True.intro⟩, step180613⟩, True.intro⟩, step180614⟩, step180615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112951 : Forces 13 101 11 [1,7,5,0,4,0,10,2,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step112952 : Forces 13 101 11 [1,7,5,0,4,0,0,2,10,0,6,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step112953 : Forces 13 101 11 [1,7,5,0,4,0,0,2,0,10,6,3] [] Required := by
  refine priced 9 [(1,p 0x2a4a5044f18c5162106),(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142908),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step60372 : Forces 13 101 10 [1,7,5,0,4,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112949⟩, True.intro⟩, step112950⟩, step112951⟩, True.intro⟩, step112952⟩, step112953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28171 : Forces 13 101 9 [1,7,5,0,4,0,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60372
  decide +kernel

theorem step12860 : Forces 13 101 8 [1,7,5,0,4,0,0,2,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step28171
  decide +kernel

theorem step12861 : Forces 13 101 8 [1,0,5,7,4,0,0,2,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step28172 : Forces 13 101 9 [1,0,5,0,4,7,0,2,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step28173 : Forces 13 101 9 [1,8,5,0,4,7,0,2,0,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28174 : Forces 13 101 9 [1,0,5,8,4,7,0,2,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step28175 : Forces 13 101 9 [1,0,5,0,4,7,8,2,0,0,6,3] [] Required := by
  refine priced 10000 [(156,p 0x1964c4a0524e252612928d1883162882),(625,p 0xcb26250252712930d1883162882),(625,p 0x32992940b10830e1882),(313,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step28176 : Forces 13 101 9 [1,0,5,0,4,7,0,2,8,0,6,3] [] Required := by
  refine priced 10002 [(975,p 0x19314918a41324e612728d1883162882),(83,p 0x19314918a41324e610728b10830e1882),(96,p 0x64a524529020e70e1882),(371,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step28177 : Forces 13 101 9 [1,0,5,0,4,7,0,2,0,8,6,3] [] Required := by
  refine priced 10002 [(357,p 0xc98941524e610728d1883162882),(357,p 0xc98941320e610728d1883162882),(715,p 0xa94941120e610728b14830e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step12862 : Forces 13 101 8 [1,0,5,0,4,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step28172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28173⟩, True.intro⟩, step28174⟩, True.intro⟩, True.intro⟩, step28175⟩, True.intro⟩, step28176⟩, step28177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12863 : Forces 13 101 8 [1,0,5,0,4,0,7,2,0,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12864 : Forces 13 101 8 [1,0,5,0,4,0,0,2,7,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step12865 : Forces 13 101 8 [1,0,5,0,4,0,0,2,0,7,6,3] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x15292822890628b14830e1882),(417,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step5908 : Forces 13 101 7 [1,0,5,0,4,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step12859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12860⟩, True.intro⟩, step12861⟩, True.intro⟩, step12862⟩, step12863⟩, True.intro⟩, step12864⟩, step12865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2257 : Forces 13 101 6 [1,0,5,0,4,0,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step5901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5902⟩, True.intro⟩, step5903⟩, True.intro⟩, step5904⟩, step5905⟩, True.intro⟩, step5906⟩, step5907⟩, step5908⟩, True.intro⟩
  decide +kernel

theorem step2258 : Forces 13 101 6 [1,0,0,5,4,0,0,2,0,0,0,3] [] Required := by
  refine priced 10004 [(323,p 0x1965931282e990628831079a3082),(322,p 0x1965931282a89062883105962882),(323,p 0x1965931282689062873105962882)] ?_
  decide +kernel

theorem step2259 : Forces 13 101 6 [1,0,0,0,4,5,0,2,0,0,0,3] [] Required := by
  refine priced 9999 [(286,p 0x1965931283259cc28e52269a3082),(428,p 0x1965931282a49cc24e52269a3082),(1429,p 0x64a52838a1082)] ?_
  decide +kernel

theorem step2260 : Forces 13 101 6 [1,0,0,0,4,0,5,2,0,0,0,3] [] Required := by
  refine priced 9998 [(238,p 0x19659312818939324c52289e3882),(476,p 0x19659312818939324c5226962882),(1429,p 0x64a52838a1082)] ?_
  decide +kernel

theorem step2261 : Forces 13 101 6 [1,0,0,0,4,0,0,2,5,0,0,3] [] Required := by
  refine priced 10001 [(286,p 0x1964c52462905d524c51e6962882),(428,p 0x1964c52462904d320c51e5962882),(286,p 0x1964c52462904d320c51a5962882),(71,p 0xc94a51134631438e1882),(72,p 0x32529434631438e1882),(71,p 0x62d634631438e1882)] ?_
  decide +kernel

theorem step5909 : Forces 13 101 7 [1,0,0,0,4,0,0,2,0,5,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step28178 : Forces 13 101 9 [1,6,0,0,4,0,0,2,0,5,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60373 : Forces 13 101 10 [1,6,8,0,4,0,0,2,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step60374 : Forces 13 101 10 [1,6,8,9,4,0,0,2,0,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step112954 : Forces 13 101 11 [1,6,8,0,4,9,0,2,0,5,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112955 : Forces 13 101 11 [1,6,8,10,4,9,0,2,0,5,0,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step112956 : Forces 13 101 11 [1,6,8,0,4,9,10,2,0,5,0,3] [] Required := by
  refine priced 9996 [(526,p 0x19316a326250312714930949488e41862083102),(1053,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step112957 : Forces 13 101 11 [1,6,8,0,4,9,0,2,10,5,0,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step112958 : Forces 13 101 11 [1,6,8,0,4,9,0,2,0,5,10,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step60375 : Forces 13 101 10 [1,6,8,0,4,9,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step112954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112955⟩, True.intro⟩, True.intro⟩, step112956⟩, True.intro⟩, step112957⟩, True.intro⟩, step112958⟩, True.intro⟩
  decide +kernel

theorem step60376 : Forces 13 101 10 [1,6,8,0,4,0,9,2,0,5,0,3] [] Required := by
  refine priced 10001 [(909,p 0x3262d464b4a0524e44831468a41852082902),(455,p 0x64c5a8a94941120c5162106),(454,p 0x3262d43463142108)] ?_
  decide +kernel

theorem step60377 : Forces 13 101 10 [1,6,8,0,4,0,0,2,9,5,0,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step60378 : Forces 13 101 10 [1,6,8,0,4,0,0,2,0,5,9,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step28179 : Forces 13 101 9 [1,6,8,0,4,0,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step60373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60374⟩, True.intro⟩, step60375⟩, step60376⟩, True.intro⟩, step60377⟩, True.intro⟩, step60378⟩, True.intro⟩
  decide +kernel

theorem step28180 : Forces 13 101 9 [1,6,0,8,4,0,0,2,0,5,0,3] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step60379 : Forces 13 101 10 [1,6,0,0,4,8,0,2,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112959 : Forces 13 101 11 [1,6,9,0,4,8,0,2,0,5,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112960 : Forces 13 101 11 [1,6,9,10,4,8,0,2,0,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step112961 : Forces 13 101 11 [1,6,9,0,4,8,10,2,0,5,0,3] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step112962 : Forces 13 101 11 [1,6,9,0,4,8,0,2,10,5,0,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step112963 : Forces 13 101 11 [1,6,9,0,4,8,0,2,0,5,10,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step60380 : Forces 13 101 10 [1,6,9,0,4,8,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step112959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112960⟩, True.intro⟩, True.intro⟩, step112961⟩, True.intro⟩, step112962⟩, True.intro⟩, step112963⟩, True.intro⟩
  decide +kernel

theorem step60381 : Forces 13 101 10 [1,6,0,9,4,8,0,2,0,5,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60382 : Forces 13 101 10 [1,6,0,0,4,8,9,2,0,5,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60383 : Forces 13 101 10 [1,6,0,0,4,8,0,2,9,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step60384 : Forces 13 101 10 [1,6,0,0,4,8,0,2,0,5,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step28181 : Forces 13 101 9 [1,6,0,0,4,8,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step60379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60380⟩, step60381⟩, True.intro⟩, True.intro⟩, step60382⟩, True.intro⟩, step60383⟩, True.intro⟩, step60384⟩, True.intro⟩
  decide +kernel

theorem step60385 : Forces 13 101 10 [1,6,0,0,4,0,8,2,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step60386 : Forces 13 101 10 [1,6,9,0,4,0,8,2,0,5,0,3] [] Required := by
  refine priced 10000 [(400,p 0x3262d464c4a0524e44831468a41852082902),(933,p 0x3262d454a4a04a4e44831458a41842082102),(267,p 0xc98b515292812939120c5162106),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step60387 : Forces 13 101 10 [1,6,0,9,4,0,8,2,0,5,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e4c8314418834518828c2),(527,p 0x3262d464b4a04a4e44831439882c518828c2),(2105,p 0x5ad6)] ?_
  decide +kernel

theorem step60388 : Forces 13 101 10 [1,6,0,0,4,9,8,2,0,5,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60389 : Forces 13 101 10 [1,6,0,0,4,0,8,2,9,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step180616 : Forces 13 101 12 [1,6,0,0,4,0,8,2,0,5,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180617 : Forces 13 101 12 [1,6,11,0,4,0,8,2,0,5,9,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step180618 : Forces 13 101 12 [1,6,0,11,4,0,8,2,0,5,9,3] [] Required := by
  refine priced 10001 [(741,p 0x64c4a0524e4c831441882c518828c2),(370,p 0x54a4a04a4e44831431882c418820c2),(741,p 0x18c6)] ?_
  decide +kernel

theorem step180619 : Forces 13 101 12 [1,6,0,0,4,11,8,2,0,5,9,3] [] Required := by
  refine priced 10006 [(455,p 0x64c4a0624e252612929134518828c2),(1818,p 0x992940b1c318818c2),(909,p 0x2108)] ?_
  decide +kernel

theorem step180620 : Forces 13 101 12 [1,6,0,0,4,0,8,2,11,5,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step112964 : Forces 13 101 11 [1,6,0,0,4,0,8,2,0,5,9,3] [] Required := by
  refine splitGap ?_ step180616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180617⟩, step180618⟩, True.intro⟩, step180619⟩, True.intro⟩, True.intro⟩, step180620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60390 : Forces 13 101 10 [1,6,0,0,4,0,8,2,0,5,9,3] [] Required := by
  refine advance 6 8 ?_ step112964
  decide +kernel

theorem step28182 : Forces 13 101 9 [1,6,0,0,4,0,8,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step60385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60386⟩, step60387⟩, True.intro⟩, step60388⟩, True.intro⟩, True.intro⟩, step60389⟩, True.intro⟩, step60390⟩, True.intro⟩
  decide +kernel

theorem step28183 : Forces 13 101 9 [1,6,0,0,4,0,0,2,8,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step60391 : Forces 13 101 10 [1,6,0,0,4,0,0,2,0,5,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60392 : Forces 13 101 10 [1,6,9,0,4,0,0,2,0,5,8,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step60393 : Forces 13 101 10 [1,6,0,9,4,0,0,2,0,5,8,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step60394 : Forces 13 101 10 [1,6,0,0,4,9,0,2,0,5,8,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step60395 : Forces 13 101 10 [1,6,0,0,4,0,9,2,0,5,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60396 : Forces 13 101 10 [1,6,0,0,4,0,0,2,9,5,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28184 : Forces 13 101 9 [1,6,0,0,4,0,0,2,0,5,8,3] [] Required := by
  refine splitGap ?_ step60391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60392⟩, step60393⟩, True.intro⟩, step60394⟩, step60395⟩, True.intro⟩, step60396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12866 : Forces 13 101 8 [1,6,0,0,4,0,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step28178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28179⟩, step28180⟩, True.intro⟩, step28181⟩, step28182⟩, True.intro⟩, step28183⟩, True.intro⟩, step28184⟩, True.intro⟩
  decide +kernel

theorem step5910 : Forces 13 101 7 [1,6,0,0,4,0,0,2,0,5,0,3] [] Required := by
  refine advance 0 2 ?_ step12866
  decide +kernel

theorem step5911 : Forces 13 101 7 [1,0,6,0,4,0,0,2,0,5,0,3] [] Required := by
  refine priced 10000 [(781,p 0xc98b51931282a890628d1883162882),(313,p 0xc98b51529282288e628b10830e1882),(312,p 0xc98b51525282288e628b10830e1882),(313,p 0x64c5a889a318a10840e1882)] ?_
  decide +kernel

theorem step5912 : Forces 13 101 7 [1,0,0,6,4,0,0,2,0,5,0,3] [] Required := by
  refine priced 28 [(1,p 0xc98b51931282a99062883106962882),(1,p 0xc98b51931282699062873105962882),(1,p 0xc98b5172d282689062873105962882)] ?_
  decide +kernel

theorem step5913 : Forces 13 101 7 [1,0,0,0,4,6,0,2,0,5,0,3] [] Required := by
  refine priced 50 [(3,p 0xc98b51931282a51cc24e52269a3082),(1,p 0xc98b5192d282241cc20e51a48e1882),(1,p 0xc98b51529282241cc1ce51a48e1882),(3,p 0x64b5a838a1082),(3,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step5914 : Forces 13 101 7 [1,0,0,0,4,0,6,2,0,5,0,3] [] Required := by
  refine priced 10004 [(91,p 0xc98b519312818939528c5227962882),(548,p 0xc98b519312818939320c5227962882),(92,p 0xc98b519312818939320c5225962882),(228,p 0x19316a1294911cc51648e1882),(548,p 0xc5ac38a1082),(685,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step5915 : Forces 13 101 7 [1,0,0,0,4,0,0,2,6,5,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d320c51e5962882),(1,p 0x64c5a862d24d11cc51a4922082),(1,p 0x3262d444f18c51638e1882)] ?_
  decide +kernel

theorem step12867 : Forces 13 101 8 [1,0,0,0,4,0,0,2,0,5,6,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step112965 : Forces 13 101 11 [1,7,0,0,4,0,0,2,0,5,6,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step112966 : Forces 13 101 11 [1,7,10,0,4,0,0,2,0,5,6,3] [] Required := by
  refine priced 9999 [(833,p 0xc98941544831468a41852082902),(834,p 0x99294113c63142908),(416,p 0x113463142908),(834,p 0x318c)] ?_
  decide +kernel

theorem step112967 : Forces 13 101 11 [1,7,0,10,4,0,0,2,0,5,6,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step112968 : Forces 13 101 11 [1,7,0,0,4,10,0,2,0,5,6,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step112969 : Forces 13 101 11 [1,7,0,0,4,0,10,2,0,5,6,3] [] Required := by
  refine priced 10001 [(182,p 0xc98940c49ca92629134518828c2),(727,p 0xc98940a49c890628d2c518828c2),(1273,p 0xd18c51218c6),(363,p 0x18c6)] ?_
  decide +kernel

theorem step112970 : Forces 13 101 11 [1,7,0,0,4,0,0,2,10,5,6,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step60397 : Forces 13 101 10 [1,7,0,0,4,0,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step112965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112966⟩, step112967⟩, True.intro⟩, step112968⟩, step112969⟩, True.intro⟩, step112970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28185 : Forces 13 101 9 [1,7,0,0,4,0,0,2,0,5,6,3] [] Required := by
  refine advance 10 12 ?_ step60397
  decide +kernel

theorem step12868 : Forces 13 101 8 [1,7,0,0,4,0,0,2,0,5,6,3] [] Required := by
  refine advance 0 2 ?_ step28185
  decide +kernel

theorem step12869 : Forces 13 101 8 [1,0,7,0,4,0,0,2,0,5,6,3] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x15292822890628b14830e1882),(417,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step12870 : Forces 13 101 8 [1,0,0,7,4,0,0,2,0,5,6,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step12871 : Forces 13 101 8 [1,0,0,0,4,7,0,2,0,5,6,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step12872 : Forces 13 101 8 [1,0,0,0,4,0,7,2,0,5,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12873 : Forces 13 101 8 [1,0,0,0,4,0,0,2,7,5,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step5916 : Forces 13 101 7 [1,0,0,0,4,0,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step12867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12868⟩, step12869⟩, step12870⟩, True.intro⟩, step12871⟩, step12872⟩, True.intro⟩, step12873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2262 : Forces 13 101 6 [1,0,0,0,4,0,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step5909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5910⟩, step5911⟩, step5912⟩, True.intro⟩, step5913⟩, step5914⟩, True.intro⟩, step5915⟩, True.intro⟩, step5916⟩, True.intro⟩
  decide +kernel

end Pure13L101
