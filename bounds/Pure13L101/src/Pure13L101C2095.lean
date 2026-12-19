import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98401 : Forces 13 101 10 [2,4,0,1,0,0,0,7,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step98402 : Forces 13 101 10 [2,4,9,1,0,0,0,7,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step98403 : Forces 13 101 10 [2,4,0,1,9,0,0,7,0,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941344831439882c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step164319 : Forces 13 101 11 [2,4,0,1,0,9,0,7,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164320 : Forces 13 101 11 [2,4,10,1,0,9,0,7,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164321 : Forces 13 101 11 [2,4,0,1,10,9,0,7,0,0,5,3] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step251339 : Forces 13 101 12 [2,4,0,1,0,9,10,7,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251340 : Forces 13 101 12 [2,4,11,1,0,9,10,7,0,0,5,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step251341 : Forces 13 101 12 [2,4,0,1,11,9,10,7,0,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step347925 : Forces 13 101 13 [2,4,0,1,0,9,10,7,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347926 : Forces 13 101 13 [2,4,12,1,0,9,10,7,11,0,5,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step347927 : Forces 13 101 13 [2,4,0,1,12,9,10,7,11,0,5,3] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step347928 : Forces 13 101 13 [2,4,0,1,0,9,10,7,11,12,5,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step251342 : Forces 13 101 12 [2,4,0,1,0,9,10,7,11,0,5,3] [] Required := by
  refine splitGap ?_ step347925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347926⟩, True.intro⟩, step347927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251343 : Forces 13 101 12 [2,4,0,1,0,9,10,7,0,11,5,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step164322 : Forces 13 101 11 [2,4,0,1,0,9,10,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step251339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251340⟩, True.intro⟩, step251341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251342⟩, step251343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251344 : Forces 13 101 12 [2,4,0,1,0,9,0,7,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251345 : Forces 13 101 12 [2,4,11,1,0,9,0,7,10,0,5,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step251346 : Forces 13 101 12 [2,4,0,1,11,9,0,7,10,0,5,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step347929 : Forces 13 101 13 [2,4,0,1,0,9,11,7,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347930 : Forces 13 101 13 [2,4,12,1,0,9,11,7,10,0,5,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step347931 : Forces 13 101 13 [2,4,0,1,12,9,11,7,10,0,5,3] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step347932 : Forces 13 101 13 [2,4,0,1,0,9,11,7,10,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step251347 : Forces 13 101 12 [2,4,0,1,0,9,11,7,10,0,5,3] [] Required := by
  refine splitGap ?_ step347929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347930⟩, True.intro⟩, step347931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251348 : Forces 13 101 12 [2,4,0,1,0,9,0,7,10,11,5,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step164323 : Forces 13 101 11 [2,4,0,1,0,9,0,7,10,0,5,3] [] Required := by
  refine splitGap ?_ step251344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251345⟩, True.intro⟩, step251346⟩, True.intro⟩, step251347⟩, True.intro⟩, True.intro⟩, step251348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251349 : Forces 13 101 12 [2,4,0,1,0,9,0,7,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251350 : Forces 13 101 12 [2,4,11,1,0,9,0,7,0,10,5,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step251351 : Forces 13 101 12 [2,4,0,1,11,9,0,7,0,10,5,3] [] Required := by
  refine priced 9997 [(476,p 0x64c4a0a92730839441c834618830c2),(476,p 0x64c4a0992730839439c82c518828c2),(477,p 0x39ce)] ?_
  decide +kernel

theorem step251352 : Forces 13 101 12 [2,4,0,1,0,9,11,7,0,10,5,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step251353 : Forces 13 101 12 [2,4,0,1,0,9,0,7,11,10,5,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step164324 : Forces 13 101 11 [2,4,0,1,0,9,0,7,0,10,5,3] [] Required := by
  refine splitGap ?_ step251349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251350⟩, True.intro⟩, step251351⟩, True.intro⟩, step251352⟩, True.intro⟩, step251353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98404 : Forces 13 101 10 [2,4,0,1,0,9,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step164319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164320⟩, True.intro⟩, step164321⟩, True.intro⟩, step164322⟩, True.intro⟩, step164323⟩, step164324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164325 : Forces 13 101 11 [2,4,0,1,0,0,9,7,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164326 : Forces 13 101 11 [2,4,10,1,0,0,9,7,0,0,5,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step164327 : Forces 13 101 11 [2,4,0,1,10,0,9,7,0,0,5,3] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step251354 : Forces 13 101 12 [2,4,0,1,0,10,9,7,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251355 : Forces 13 101 12 [2,4,11,1,0,10,9,7,0,0,5,3] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step251356 : Forces 13 101 12 [2,4,0,1,11,10,9,7,0,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step347933 : Forces 13 101 13 [2,4,0,1,0,10,9,7,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347934 : Forces 13 101 13 [2,4,12,1,0,10,9,7,11,0,5,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step347935 : Forces 13 101 13 [2,4,0,1,12,10,9,7,11,0,5,3] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step347936 : Forces 13 101 13 [2,4,0,1,0,10,9,7,11,12,5,3] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step251357 : Forces 13 101 12 [2,4,0,1,0,10,9,7,11,0,5,3] [] Required := by
  refine splitGap ?_ step347933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347934⟩, True.intro⟩, step347935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251358 : Forces 13 101 12 [2,4,0,1,0,10,9,7,0,11,5,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step164328 : Forces 13 101 11 [2,4,0,1,0,10,9,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step251354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251355⟩, True.intro⟩, step251356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251357⟩, step251358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251359 : Forces 13 101 12 [2,4,0,1,0,0,9,7,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step251360 : Forces 13 101 12 [2,4,11,1,0,0,9,7,10,0,5,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step251361 : Forces 13 101 12 [2,4,0,1,11,0,9,7,10,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step347937 : Forces 13 101 13 [2,4,0,1,0,11,9,7,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347938 : Forces 13 101 13 [2,4,12,1,0,11,9,7,10,0,5,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step347939 : Forces 13 101 13 [2,4,0,1,12,11,9,7,10,0,5,3] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step347940 : Forces 13 101 13 [2,4,0,1,0,11,9,7,10,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step251362 : Forces 13 101 12 [2,4,0,1,0,11,9,7,10,0,5,3] [] Required := by
  refine splitGap ?_ step347937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347938⟩, True.intro⟩, step347939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251363 : Forces 13 101 12 [2,4,0,1,0,0,9,7,10,11,5,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step164329 : Forces 13 101 11 [2,4,0,1,0,0,9,7,10,0,5,3] [] Required := by
  refine splitGap ?_ step251359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251360⟩, True.intro⟩, step251361⟩, step251362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251364 : Forces 13 101 12 [2,4,0,1,0,0,9,7,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251365 : Forces 13 101 12 [2,4,11,1,0,0,9,7,0,10,5,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step251366 : Forces 13 101 12 [2,4,0,1,11,0,9,7,0,10,5,3] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step347941 : Forces 13 101 13 [2,4,0,1,0,11,9,7,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347942 : Forces 13 101 13 [2,4,12,1,0,11,9,7,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step431778 : Forces 13 101 15 [2,4,0,1,12,11,9,7,0,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431779 : Forces 13 101 15 [2,4,14,1,12,11,9,7,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step431780 : Forces 13 101 15 [2,4,0,1,12,11,9,7,14,10,5,3] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step403244 : Forces 13 101 14 [2,4,0,1,12,11,9,7,0,10,5,3] [] Required := by
  refine splitGap ?_ step431778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347943 : Forces 13 101 13 [2,4,0,1,12,11,9,7,0,10,5,3] [] Required := by
  refine advance 3 5 ?_ step403244
  decide +kernel

theorem step347944 : Forces 13 101 13 [2,4,0,1,0,11,9,7,12,10,5,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step251367 : Forces 13 101 12 [2,4,0,1,0,11,9,7,0,10,5,3] [] Required := by
  refine splitGap ?_ step347941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347942⟩, True.intro⟩, step347943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251368 : Forces 13 101 12 [2,4,0,1,0,0,9,7,11,10,5,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step164330 : Forces 13 101 11 [2,4,0,1,0,0,9,7,0,10,5,3] [] Required := by
  refine splitGap ?_ step251364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251365⟩, True.intro⟩, step251366⟩, step251367⟩, True.intro⟩, True.intro⟩, step251368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98405 : Forces 13 101 10 [2,4,0,1,0,0,9,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step164325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164326⟩, True.intro⟩, step164327⟩, step164328⟩, True.intro⟩, True.intro⟩, step164329⟩, step164330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98406 : Forces 13 101 10 [2,4,0,1,0,0,0,7,9,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699e39482c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step164331 : Forces 13 101 11 [2,4,0,1,0,0,0,7,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step164332 : Forces 13 101 11 [2,4,10,1,0,0,0,7,0,9,5,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step164333 : Forces 13 101 11 [2,4,0,1,10,0,0,7,0,9,5,3] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step251369 : Forces 13 101 12 [2,4,0,1,0,10,0,7,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251370 : Forces 13 101 12 [2,4,11,1,0,10,0,7,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step251371 : Forces 13 101 12 [2,4,0,1,11,10,0,7,0,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step347945 : Forces 13 101 13 [2,4,0,1,0,10,11,7,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347946 : Forces 13 101 13 [2,4,12,1,0,10,11,7,0,9,5,3] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step444383 : Forces 13 101 16 [2,4,0,1,12,10,11,7,0,9,5,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444384 : Forces 13 101 16 [2,4,15,1,12,10,11,7,0,9,5,3] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step444385 : Forces 13 101 16 [2,4,0,1,12,10,11,7,15,9,5,3] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step431781 : Forces 13 101 15 [2,4,0,1,12,10,11,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step444383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403245 : Forces 13 101 14 [2,4,0,1,12,10,11,7,0,9,5,3] [] Required := by
  refine advance 9 11 ?_ step431781
  decide +kernel

theorem step347947 : Forces 13 101 13 [2,4,0,1,12,10,11,7,0,9,5,3] [] Required := by
  refine advance 3 5 ?_ step403245
  decide +kernel

theorem step347948 : Forces 13 101 13 [2,4,0,1,0,10,11,7,12,9,5,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step251372 : Forces 13 101 12 [2,4,0,1,0,10,11,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step347945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347946⟩, True.intro⟩, step347947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251373 : Forces 13 101 12 [2,4,0,1,0,10,0,7,11,9,5,3] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164334 : Forces 13 101 11 [2,4,0,1,0,10,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step251369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251370⟩, True.intro⟩, step251371⟩, True.intro⟩, step251372⟩, True.intro⟩, step251373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164335 : Forces 13 101 11 [2,4,0,1,0,0,10,7,0,9,5,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step164336 : Forces 13 101 11 [2,4,0,1,0,0,0,7,10,9,5,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step98407 : Forces 13 101 10 [2,4,0,1,0,0,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step164331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164332⟩, True.intro⟩, step164333⟩, step164334⟩, step164335⟩, True.intro⟩, step164336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48116 : Forces 13 101 9 [2,4,0,1,0,0,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step98401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98402⟩, True.intro⟩, step98403⟩, step98404⟩, step98405⟩, True.intro⟩, step98406⟩, step98407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21028 : Forces 13 101 8 [2,4,0,1,0,0,0,7,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48116
  decide +kernel

theorem step21029 : Forces 13 101 8 [2,4,0,1,0,0,0,0,7,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x64c524ba699e39482c518820c2)] ?_
  decide +kernel

theorem step98408 : Forces 13 101 10 [2,4,0,1,0,0,0,0,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step98409 : Forces 13 101 10 [2,4,9,1,0,0,0,0,0,7,5,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step98410 : Forces 13 101 10 [2,4,0,1,9,0,0,0,0,7,5,3] [] Required := by
  refine priced 10000 [(189,p 0x195d344731439882c518828c2),(566,p 0x194d144731439882c518828c2),(188,p 0x194d13c631431882c518828c2),(755,p 0x4d13c631820c6),(3208,p 0x2689e318c),(754,p 0x9a239ce)] ?_
  decide +kernel

theorem step164337 : Forces 13 101 11 [2,4,0,1,0,9,0,0,0,7,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164338 : Forces 13 101 11 [2,4,10,1,0,9,0,0,0,7,5,3] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step164339 : Forces 13 101 11 [2,4,0,1,10,9,0,0,0,7,5,3] [] Required := by
  refine priced 10 [(1,p 0xcae990730739439c834518828c2),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step251374 : Forces 13 101 12 [2,4,0,1,0,9,10,0,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step251375 : Forces 13 101 12 [2,4,11,1,0,9,10,0,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251376 : Forces 13 101 12 [2,4,0,1,11,9,10,0,0,7,5,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403246 : Forces 13 101 14 [2,4,0,1,0,9,10,11,0,7,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403247 : Forces 13 101 14 [2,4,13,1,0,9,10,11,0,7,5,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step403248 : Forces 13 101 14 [2,4,0,1,13,9,10,11,0,7,5,3] [] Required := by
  refine priced 10003 [(1429,p 0x3252502c418820c2),(1428,p 0x4a52)] ?_
  decide +kernel

theorem step403249 : Forces 13 101 14 [2,4,0,1,0,9,10,11,13,7,5,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step347949 : Forces 13 101 13 [2,4,0,1,0,9,10,11,0,7,5,3] [] Required := by
  refine splitGap ?_ step403246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403247⟩, True.intro⟩, step403248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251377 : Forces 13 101 12 [2,4,0,1,0,9,10,11,0,7,5,3] [] Required := by
  refine advance 9 11 ?_ step347949
  decide +kernel

theorem step251378 : Forces 13 101 12 [2,4,0,1,0,9,10,0,11,7,5,3] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step164340 : Forces 13 101 11 [2,4,0,1,0,9,10,0,0,7,5,3] [] Required := by
  refine splitGap ?_ step251374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251375⟩, True.intro⟩, step251376⟩, True.intro⟩, True.intro⟩, step251377⟩, step251378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251379 : Forces 13 101 12 [2,4,0,1,0,9,0,10,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251380 : Forces 13 101 12 [2,4,11,1,0,9,0,10,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251381 : Forces 13 101 12 [2,4,0,1,11,9,0,10,0,7,5,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403250 : Forces 13 101 14 [2,4,0,1,0,9,11,10,0,7,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403251 : Forces 13 101 14 [2,4,13,1,0,9,11,10,0,7,5,3] [] Required := by
  refine collision 0 4 5 7 20 ?_
  decide +kernel

theorem step449188 : Forces 13 101 17 [2,4,0,1,13,9,11,10,0,7,5,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449189 : Forces 13 101 17 [2,4,16,1,13,9,11,10,0,7,5,3] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step449190 : Forces 13 101 17 [2,4,0,1,13,9,11,10,16,7,5,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step444386 : Forces 13 101 16 [2,4,0,1,13,9,11,10,0,7,5,3] [] Required := by
  refine splitGap ?_ step449188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431782 : Forces 13 101 15 [2,4,0,1,13,9,11,10,0,7,5,3] [] Required := by
  refine advance 9 12 ?_ step444386
  decide +kernel

theorem step403252 : Forces 13 101 14 [2,4,0,1,13,9,11,10,0,7,5,3] [] Required := by
  refine advance 3 5 ?_ step431782
  decide +kernel

theorem step403253 : Forces 13 101 14 [2,4,0,1,0,9,11,10,13,7,5,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step347950 : Forces 13 101 13 [2,4,0,1,0,9,11,10,0,7,5,3] [] Required := by
  refine splitGap ?_ step403250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403251⟩, True.intro⟩, step403252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251382 : Forces 13 101 12 [2,4,0,1,0,9,11,10,0,7,5,3] [] Required := by
  refine advance 9 11 ?_ step347950
  decide +kernel

theorem step251383 : Forces 13 101 12 [2,4,0,1,0,9,0,10,11,7,5,3] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164341 : Forces 13 101 11 [2,4,0,1,0,9,0,10,0,7,5,3] [] Required := by
  refine splitGap ?_ step251379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251380⟩, True.intro⟩, step251381⟩, True.intro⟩, step251382⟩, True.intro⟩, step251383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164342 : Forces 13 101 11 [2,4,0,1,0,9,0,0,10,7,5,3] [] Required := by
  refine priced 10003 [(714,p 0x65320e61e39482c518820c2),(715,p 0x55320e61e394824418820c2)] ?_
  decide +kernel

theorem step98411 : Forces 13 101 10 [2,4,0,1,0,9,0,0,0,7,5,3] [] Required := by
  refine splitGap ?_ step164337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164338⟩, True.intro⟩, step164339⟩, True.intro⟩, step164340⟩, step164341⟩, step164342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164343 : Forces 13 101 11 [2,4,0,1,0,0,9,0,0,7,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step164344 : Forces 13 101 11 [2,4,10,1,0,0,9,0,0,7,5,3] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step164345 : Forces 13 101 11 [2,4,0,1,10,0,9,0,0,7,5,3] [] Required := by
  refine priced 25 [(1,p 0xcb2520e4c831441882c518828c2),(2,p 0xcaa4a0e44731439882c518820c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step251384 : Forces 13 101 12 [2,4,0,1,0,10,9,0,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step251385 : Forces 13 101 12 [2,4,11,1,0,10,9,0,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251386 : Forces 13 101 12 [2,4,0,1,11,10,9,0,0,7,5,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403254 : Forces 13 101 14 [2,4,0,1,0,10,9,11,0,7,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403255 : Forces 13 101 14 [2,4,13,1,0,10,9,11,0,7,5,3] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step449191 : Forces 13 101 17 [2,4,0,1,13,10,9,11,0,7,5,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449192 : Forces 13 101 17 [2,4,16,1,13,10,9,11,0,7,5,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step449193 : Forces 13 101 17 [2,4,0,1,13,10,9,11,16,7,5,3] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step444387 : Forces 13 101 16 [2,4,0,1,13,10,9,11,0,7,5,3] [] Required := by
  refine splitGap ?_ step449191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431783 : Forces 13 101 15 [2,4,0,1,13,10,9,11,0,7,5,3] [] Required := by
  refine advance 9 12 ?_ step444387
  decide +kernel

theorem step403256 : Forces 13 101 14 [2,4,0,1,13,10,9,11,0,7,5,3] [] Required := by
  refine advance 3 5 ?_ step431783
  decide +kernel

theorem step403257 : Forces 13 101 14 [2,4,0,1,0,10,9,11,13,7,5,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step347951 : Forces 13 101 13 [2,4,0,1,0,10,9,11,0,7,5,3] [] Required := by
  refine splitGap ?_ step403254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403255⟩, True.intro⟩, step403256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251387 : Forces 13 101 12 [2,4,0,1,0,10,9,11,0,7,5,3] [] Required := by
  refine advance 9 11 ?_ step347951
  decide +kernel

theorem step251388 : Forces 13 101 12 [2,4,0,1,0,10,9,0,11,7,5,3] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step164346 : Forces 13 101 11 [2,4,0,1,0,10,9,0,0,7,5,3] [] Required := by
  refine splitGap ?_ step251384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251385⟩, True.intro⟩, step251386⟩, True.intro⟩, True.intro⟩, step251387⟩, step251388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251389 : Forces 13 101 12 [2,4,0,1,0,0,9,10,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251390 : Forces 13 101 12 [2,4,11,1,0,0,9,10,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251391 : Forces 13 101 12 [2,4,0,1,11,0,9,10,0,7,5,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403258 : Forces 13 101 14 [2,4,0,1,0,11,9,10,0,7,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403259 : Forces 13 101 14 [2,4,13,1,0,11,9,10,0,7,5,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step449194 : Forces 13 101 17 [2,4,0,1,13,11,9,10,0,7,5,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449195 : Forces 13 101 17 [2,4,16,1,13,11,9,10,0,7,5,3] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step449196 : Forces 13 101 17 [2,4,0,1,13,11,9,10,16,7,5,3] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step444388 : Forces 13 101 16 [2,4,0,1,13,11,9,10,0,7,5,3] [] Required := by
  refine splitGap ?_ step449194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431784 : Forces 13 101 15 [2,4,0,1,13,11,9,10,0,7,5,3] [] Required := by
  refine advance 9 12 ?_ step444388
  decide +kernel

theorem step403260 : Forces 13 101 14 [2,4,0,1,13,11,9,10,0,7,5,3] [] Required := by
  refine advance 3 5 ?_ step431784
  decide +kernel

theorem step403261 : Forces 13 101 14 [2,4,0,1,0,11,9,10,13,7,5,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step347952 : Forces 13 101 13 [2,4,0,1,0,11,9,10,0,7,5,3] [] Required := by
  refine splitGap ?_ step403258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403259⟩, True.intro⟩, step403260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251392 : Forces 13 101 12 [2,4,0,1,0,11,9,10,0,7,5,3] [] Required := by
  refine advance 9 11 ?_ step347952
  decide +kernel

theorem step251393 : Forces 13 101 12 [2,4,0,1,0,0,9,10,11,7,5,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step164347 : Forces 13 101 11 [2,4,0,1,0,0,9,10,0,7,5,3] [] Required := by
  refine splitGap ?_ step251389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251390⟩, True.intro⟩, step251391⟩, step251392⟩, True.intro⟩, True.intro⟩, step251393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164348 : Forces 13 101 11 [2,4,0,1,0,0,9,0,10,7,5,3] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step98412 : Forces 13 101 10 [2,4,0,1,0,0,9,0,0,7,5,3] [] Required := by
  refine splitGap ?_ step164343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164344⟩, True.intro⟩, step164345⟩, step164346⟩, True.intro⟩, step164347⟩, step164348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164349 : Forces 13 101 11 [2,4,0,1,0,0,0,9,0,7,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step164350 : Forces 13 101 11 [2,4,10,1,0,0,0,9,0,7,5,3] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step164351 : Forces 13 101 11 [2,4,0,1,10,0,0,9,0,7,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc989415447314398834518828c2),(527,p 0xc96941344731439882c518828c2),(526,p 0x25291e318c),(1579,p 0x1e318c)] ?_
  decide +kernel

theorem step251394 : Forces 13 101 12 [2,4,0,1,0,10,0,9,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251395 : Forces 13 101 12 [2,4,11,1,0,10,0,9,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251396 : Forces 13 101 12 [2,4,0,1,11,10,0,9,0,7,5,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403262 : Forces 13 101 14 [2,4,0,1,0,10,11,9,0,7,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403263 : Forces 13 101 14 [2,4,13,1,0,10,11,9,0,7,5,3] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step449197 : Forces 13 101 17 [2,4,0,1,13,10,11,9,0,7,5,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449198 : Forces 13 101 17 [2,4,16,1,13,10,11,9,0,7,5,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step449199 : Forces 13 101 17 [2,4,0,1,13,10,11,9,16,7,5,3] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step444389 : Forces 13 101 16 [2,4,0,1,13,10,11,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step449197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431785 : Forces 13 101 15 [2,4,0,1,13,10,11,9,0,7,5,3] [] Required := by
  refine advance 9 12 ?_ step444389
  decide +kernel

theorem step403264 : Forces 13 101 14 [2,4,0,1,13,10,11,9,0,7,5,3] [] Required := by
  refine advance 3 5 ?_ step431785
  decide +kernel

theorem step403265 : Forces 13 101 14 [2,4,0,1,0,10,11,9,13,7,5,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step347953 : Forces 13 101 13 [2,4,0,1,0,10,11,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step403262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403263⟩, True.intro⟩, step403264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251397 : Forces 13 101 12 [2,4,0,1,0,10,11,9,0,7,5,3] [] Required := by
  refine advance 9 11 ?_ step347953
  decide +kernel

theorem step251398 : Forces 13 101 12 [2,4,0,1,0,10,0,9,11,7,5,3] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164352 : Forces 13 101 11 [2,4,0,1,0,10,0,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step251394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251395⟩, True.intro⟩, step251396⟩, True.intro⟩, step251397⟩, True.intro⟩, step251398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251399 : Forces 13 101 12 [2,4,0,1,0,0,10,9,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251400 : Forces 13 101 12 [2,4,11,1,0,0,10,9,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251401 : Forces 13 101 12 [2,4,0,1,11,0,10,9,0,7,5,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403266 : Forces 13 101 14 [2,4,0,1,0,11,10,9,0,7,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403267 : Forces 13 101 14 [2,4,13,1,0,11,10,9,0,7,5,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step449200 : Forces 13 101 17 [2,4,0,1,13,11,10,9,0,7,5,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449201 : Forces 13 101 17 [2,4,16,1,13,11,10,9,0,7,5,3] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step449202 : Forces 13 101 17 [2,4,0,1,13,11,10,9,16,7,5,3] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step444390 : Forces 13 101 16 [2,4,0,1,13,11,10,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step449200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431786 : Forces 13 101 15 [2,4,0,1,13,11,10,9,0,7,5,3] [] Required := by
  refine advance 9 12 ?_ step444390
  decide +kernel

theorem step403268 : Forces 13 101 14 [2,4,0,1,13,11,10,9,0,7,5,3] [] Required := by
  refine advance 3 5 ?_ step431786
  decide +kernel

theorem step403269 : Forces 13 101 14 [2,4,0,1,0,11,10,9,13,7,5,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step347954 : Forces 13 101 13 [2,4,0,1,0,11,10,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step403266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403267⟩, True.intro⟩, step403268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251402 : Forces 13 101 12 [2,4,0,1,0,11,10,9,0,7,5,3] [] Required := by
  refine advance 9 11 ?_ step347954
  decide +kernel

theorem step251403 : Forces 13 101 12 [2,4,0,1,0,0,10,9,11,7,5,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step164353 : Forces 13 101 11 [2,4,0,1,0,0,10,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step251399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251400⟩, True.intro⟩, step251401⟩, step251402⟩, True.intro⟩, True.intro⟩, step251403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164354 : Forces 13 101 11 [2,4,0,1,0,0,0,9,10,7,5,3] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step98413 : Forces 13 101 10 [2,4,0,1,0,0,0,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step164349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164350⟩, True.intro⟩, step164351⟩, step164352⟩, step164353⟩, True.intro⟩, step164354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98414 : Forces 13 101 10 [2,4,0,1,0,0,0,0,9,7,5,3] [] Required := by
  refine priced 8 [(1,p 0xba689e39482c518820c2),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step48117 : Forces 13 101 9 [2,4,0,1,0,0,0,0,0,7,5,3] [] Required := by
  refine splitGap ?_ step98408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98409⟩, True.intro⟩, step98410⟩, step98411⟩, step98412⟩, step98413⟩, step98414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21030 : Forces 13 101 8 [2,4,0,1,0,0,0,0,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step48117
  decide +kernel

theorem step1204 : Forces 13 101 5 [2,0,4,1,0,0,0,0,0,0,0,3] [] Required := by
  refine priced 10001 [(179,p 0x32cb2caa9a241481ca3162882),(90,p 0x32cb2aa689e39481ca3162882),(18,p 0x32cb2aa689e314818a3122082),(788,p 0x32cb2aa689a314818a3122082),(90,p 0x32cb29a689a314818a3122082),(18,p 0x32caa9a689a314818a3122082),(376,p 0x32ca69a6896294814a3122082),(18,p 0x32ca68a2896294814a3122082),(143,p 0x19294a1e318c),(215,p 0x316b1e318c),(144,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step1205 : Forces 13 101 5 [2,0,0,1,4,0,0,0,0,0,0,3] [] Required := by
  refine priced 9999 [(329,p 0x32cb2caa89062883106962882),(66,p 0x32cb2ca689062883105962882),(263,p 0x32cb2ca689062873105962882),(66,p 0x32cb2aa689062873105962882),(197,p 0x32cb2aa688e62873105962882),(197,p 0x32cb29a688e62873105922082),(724,p 0x1955344f18c60a1082)] ?_
  decide +kernel

end Pure13L101
