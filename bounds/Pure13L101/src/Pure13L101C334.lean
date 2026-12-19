import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5289 : Forces 13 101 7 [1,0,0,4,0,2,0,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step58116 : Forces 13 101 10 [1,6,0,4,0,2,0,0,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58117 : Forces 13 101 10 [1,6,9,4,0,2,0,0,0,0,5,3] [] Required := by
  refine priced 10003 [(385,p 0x32cb299273111ca40c51862883142),(384,p 0x6574d120e61a3148),(1154,p 0x6554d120e61a2948)] ?_
  decide +kernel

theorem step58118 : Forces 13 101 10 [1,6,0,4,9,2,0,0,0,0,5,3] [] Required := by
  refine priced 9998 [(769,p 0x32cb2992730839441c834618830c2),(769,p 0x194d13c739818c6),(770,p 0x2a9a239ce),(769,p 0x4a52)] ?_
  decide +kernel

theorem step110422 : Forces 13 101 11 [1,6,0,4,0,2,9,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step110423 : Forces 13 101 11 [1,6,10,4,0,2,9,0,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32ca64a0e21061e3148),(1,p 0x32aa6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step110424 : Forces 13 101 11 [1,6,0,4,10,2,9,0,0,0,5,3] [] Required := by
  refine priced 8 [(1,p 0xcb29928389418420a34418820c2),(1,p 0xba64210)] ?_
  decide +kernel

theorem step265361 : Forces 13 101 13 [1,6,0,4,0,2,9,10,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step265362 : Forces 13 101 13 [1,6,12,4,0,2,9,10,0,0,5,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step265363 : Forces 13 101 13 [1,6,0,4,12,2,9,10,0,0,5,3] [] Required := by
  refine priced 16 [(1,p 0xcb262502d271493094944a4844718838c2)] ?_
  decide +kernel

theorem step355229 : Forces 13 101 14 [1,6,0,4,0,2,9,10,12,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355230 : Forces 13 101 14 [1,6,13,4,0,2,9,10,12,0,5,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step355231 : Forces 13 101 14 [1,6,0,4,13,2,9,10,12,0,5,3] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step355232 : Forces 13 101 14 [1,6,0,4,0,2,9,10,12,13,5,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step265364 : Forces 13 101 13 [1,6,0,4,0,2,9,10,12,0,5,3] [] Required := by
  refine splitGap ?_ step355229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355230⟩, True.intro⟩, step355231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355233 : Forces 13 101 14 [1,6,0,4,0,2,9,10,0,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355234 : Forces 13 101 14 [1,6,13,4,0,2,9,10,0,12,5,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step355235 : Forces 13 101 14 [1,6,0,4,13,2,9,10,0,12,5,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step406977 : Forces 13 101 15 [1,6,0,4,0,2,9,10,13,12,5,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step406978 : Forces 13 101 15 [1,6,14,4,0,2,9,10,13,12,5,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step406979 : Forces 13 101 15 [1,6,0,4,14,2,9,10,13,12,5,3] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step355236 : Forces 13 101 14 [1,6,0,4,0,2,9,10,13,12,5,3] [] Required := by
  refine splitGap ?_ step406977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406978⟩, True.intro⟩, step406979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265365 : Forces 13 101 13 [1,6,0,4,0,2,9,10,0,12,5,3] [] Required := by
  refine splitGap ?_ step355233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355234⟩, True.intro⟩, step355235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177443 : Forces 13 101 12 [1,6,0,4,0,2,9,10,0,0,5,3] [] Required := by
  refine splitGap ?_ step265361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265362⟩, True.intro⟩, step265363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265364⟩, step265365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110425 : Forces 13 101 11 [1,6,0,4,0,2,9,10,0,0,5,3] [] Required := by
  refine advance 5 7 ?_ step177443
  decide +kernel

theorem step110426 : Forces 13 101 11 [1,6,0,4,0,2,9,0,10,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step265366 : Forces 13 101 13 [1,6,0,4,0,2,9,0,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step265367 : Forces 13 101 13 [1,6,12,4,0,2,9,0,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step265368 : Forces 13 101 13 [1,6,0,4,12,2,9,0,0,10,5,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step355237 : Forces 13 101 14 [1,6,0,4,0,2,9,12,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355238 : Forces 13 101 14 [1,6,13,4,0,2,9,12,0,10,5,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step355239 : Forces 13 101 14 [1,6,0,4,13,2,9,12,0,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step355240 : Forces 13 101 14 [1,6,0,4,0,2,9,12,13,10,5,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step265369 : Forces 13 101 13 [1,6,0,4,0,2,9,12,0,10,5,3] [] Required := by
  refine splitGap ?_ step355237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355238⟩, True.intro⟩, step355239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265370 : Forces 13 101 13 [1,6,0,4,0,2,9,0,12,10,5,3] [] Required := by
  refine priced 6 [(1,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step177444 : Forces 13 101 12 [1,6,0,4,0,2,9,0,0,10,5,3] [] Required := by
  refine splitGap ?_ step265366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265367⟩, True.intro⟩, step265368⟩, True.intro⟩, True.intro⟩, step265369⟩, step265370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110427 : Forces 13 101 11 [1,6,0,4,0,2,9,0,0,10,5,3] [] Required := by
  refine advance 5 7 ?_ step177444
  decide +kernel

theorem step58119 : Forces 13 101 10 [1,6,0,4,0,2,9,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step110422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110423⟩, True.intro⟩, step110424⟩, True.intro⟩, True.intro⟩, step110425⟩, step110426⟩, step110427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110428 : Forces 13 101 11 [1,6,0,4,0,2,0,9,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110429 : Forces 13 101 11 [1,6,10,4,0,2,0,9,0,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step110430 : Forces 13 101 11 [1,6,0,4,10,2,0,9,0,0,5,3] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step177445 : Forces 13 101 12 [1,6,0,4,0,2,10,9,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step177446 : Forces 13 101 12 [1,6,11,4,0,2,10,9,0,0,5,3] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step177447 : Forces 13 101 12 [1,6,0,4,11,2,10,9,0,0,5,3] [] Required := by
  refine priced 9998 [(769,p 0x32c92940949c4a4c2c418820c2),(769,p 0xcae4a5024418820c2),(1539,p 0x2a4a52)] ?_
  decide +kernel

theorem step355241 : Forces 13 101 14 [1,6,0,4,0,2,10,9,11,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355242 : Forces 13 101 14 [1,6,13,4,0,2,10,9,11,0,5,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step355243 : Forces 13 101 14 [1,6,0,4,13,2,10,9,11,0,5,3] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step355244 : Forces 13 101 14 [1,6,0,4,0,2,10,9,11,13,5,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step265371 : Forces 13 101 13 [1,6,0,4,0,2,10,9,11,0,5,3] [] Required := by
  refine splitGap ?_ step355241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355242⟩, True.intro⟩, step355243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177448 : Forces 13 101 12 [1,6,0,4,0,2,10,9,11,0,5,3] [] Required := by
  refine advance 5 7 ?_ step265371
  decide +kernel

theorem step177449 : Forces 13 101 12 [1,6,0,4,0,2,10,9,0,11,5,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step110431 : Forces 13 101 11 [1,6,0,4,0,2,10,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step177445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177446⟩, True.intro⟩, step177447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177448⟩, step177449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177450 : Forces 13 101 12 [1,6,0,4,0,2,0,9,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177451 : Forces 13 101 12 [1,6,11,4,0,2,0,9,10,0,5,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step177452 : Forces 13 101 12 [1,6,0,4,11,2,0,9,10,0,5,3] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520a94730939441c834618830c2),(166,p 0x64c52462904c939841ca34618830c2)] ?_
  decide +kernel

theorem step265372 : Forces 13 101 13 [1,6,0,4,0,2,11,9,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265373 : Forces 13 101 13 [1,6,12,4,0,2,11,9,10,0,5,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step265374 : Forces 13 101 13 [1,6,0,4,12,2,11,9,10,0,5,3] [] Required := by
  refine priced 9996 [(500,p 0x19314918a40a51c528c34618830c2),(333,p 0x64c5245a9034618830c2)] ?_
  decide +kernel

theorem step265375 : Forces 13 101 13 [1,6,0,4,0,2,11,9,10,12,5,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step177453 : Forces 13 101 12 [1,6,0,4,0,2,11,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step265372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265373⟩, True.intro⟩, step265374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177454 : Forces 13 101 12 [1,6,0,4,0,2,0,9,10,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step110432 : Forces 13 101 11 [1,6,0,4,0,2,0,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step177450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177451⟩, True.intro⟩, step177452⟩, True.intro⟩, step177453⟩, True.intro⟩, True.intro⟩, step177454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177455 : Forces 13 101 12 [1,6,0,4,0,2,0,9,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177456 : Forces 13 101 12 [1,6,11,4,0,2,0,9,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step177457 : Forces 13 101 12 [1,6,0,4,11,2,0,9,0,10,5,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step265376 : Forces 13 101 13 [1,6,0,4,0,2,11,9,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265377 : Forces 13 101 13 [1,6,12,4,0,2,11,9,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step265378 : Forces 13 101 13 [1,6,0,4,12,2,11,9,0,10,5,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step265379 : Forces 13 101 13 [1,6,0,4,0,2,11,9,12,10,5,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step177458 : Forces 13 101 12 [1,6,0,4,0,2,11,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step265376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265377⟩, True.intro⟩, step265378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265380 : Forces 13 101 13 [1,6,0,4,0,2,0,9,11,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265381 : Forces 13 101 13 [1,6,12,4,0,2,0,9,11,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step265382 : Forces 13 101 13 [1,6,0,4,12,2,0,9,11,10,5,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step265383 : Forces 13 101 13 [1,6,0,4,0,2,12,9,11,10,5,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step177459 : Forces 13 101 12 [1,6,0,4,0,2,0,9,11,10,5,3] [] Required := by
  refine splitGap ?_ step265380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265381⟩, True.intro⟩, step265382⟩, True.intro⟩, step265383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110433 : Forces 13 101 11 [1,6,0,4,0,2,0,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step177455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177456⟩, True.intro⟩, step177457⟩, True.intro⟩, step177458⟩, True.intro⟩, step177459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58120 : Forces 13 101 10 [1,6,0,4,0,2,0,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step110428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110429⟩, True.intro⟩, step110430⟩, True.intro⟩, step110431⟩, True.intro⟩, step110432⟩, step110433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110434 : Forces 13 101 11 [1,6,0,4,0,2,0,0,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110435 : Forces 13 101 11 [1,6,10,4,0,2,0,0,9,0,5,3] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step110436 : Forces 13 101 11 [1,6,0,4,10,2,0,0,9,0,5,3] [] Required := by
  refine priced 9998 [(833,p 0x19314932992730839441c834618830c2),(834,p 0xb52889e39cc)] ?_
  decide +kernel

theorem step110437 : Forces 13 101 11 [1,6,0,4,0,2,10,0,9,0,5,3] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e394834418820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step177460 : Forces 13 101 12 [1,6,0,4,0,2,0,10,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177461 : Forces 13 101 12 [1,6,11,4,0,2,0,10,9,0,5,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step177462 : Forces 13 101 12 [1,6,0,4,11,2,0,10,9,0,5,3] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520a94730939441c834618830c2),(166,p 0x64c52462904c939841ca34618830c2)] ?_
  decide +kernel

theorem step265384 : Forces 13 101 13 [1,6,0,4,0,2,11,10,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265385 : Forces 13 101 13 [1,6,12,4,0,2,11,10,9,0,5,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step265386 : Forces 13 101 13 [1,6,0,4,12,2,11,10,9,0,5,3] [] Required := by
  refine priced 9996 [(500,p 0x19314918a40a51c528c34618830c2),(333,p 0x64c5245a9034618830c2)] ?_
  decide +kernel

theorem step265387 : Forces 13 101 13 [1,6,0,4,0,2,11,10,9,12,5,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step177463 : Forces 13 101 12 [1,6,0,4,0,2,11,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step265384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265385⟩, True.intro⟩, step265386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177464 : Forces 13 101 12 [1,6,0,4,0,2,0,10,9,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step110438 : Forces 13 101 11 [1,6,0,4,0,2,0,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step177460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177461⟩, True.intro⟩, step177462⟩, True.intro⟩, step177463⟩, True.intro⟩, True.intro⟩, step177464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177465 : Forces 13 101 12 [1,6,0,4,0,2,0,0,9,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177466 : Forces 13 101 12 [1,6,11,4,0,2,0,0,9,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step177467 : Forces 13 101 12 [1,6,0,4,11,2,0,0,9,10,5,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step177468 : Forces 13 101 12 [1,6,0,4,0,2,11,0,9,10,5,3] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step265388 : Forces 13 101 13 [1,6,0,4,0,2,0,11,9,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265389 : Forces 13 101 13 [1,6,12,4,0,2,0,11,9,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step265390 : Forces 13 101 13 [1,6,0,4,12,2,0,11,9,10,5,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step265391 : Forces 13 101 13 [1,6,0,4,0,2,12,11,9,10,5,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step177469 : Forces 13 101 12 [1,6,0,4,0,2,0,11,9,10,5,3] [] Required := by
  refine splitGap ?_ step265388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265389⟩, True.intro⟩, step265390⟩, True.intro⟩, step265391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110439 : Forces 13 101 11 [1,6,0,4,0,2,0,0,9,10,5,3] [] Required := by
  refine splitGap ?_ step177465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177466⟩, True.intro⟩, step177467⟩, True.intro⟩, step177468⟩, step177469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58121 : Forces 13 101 10 [1,6,0,4,0,2,0,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step110434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110435⟩, True.intro⟩, step110436⟩, True.intro⟩, step110437⟩, step110438⟩, True.intro⟩, step110439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110440 : Forces 13 101 11 [1,6,0,4,0,2,0,0,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110441 : Forces 13 101 11 [1,6,10,4,0,2,0,0,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step110442 : Forces 13 101 11 [1,6,0,4,10,2,0,0,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step177470 : Forces 13 101 12 [1,6,0,4,0,2,10,0,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step177471 : Forces 13 101 12 [1,6,11,4,0,2,10,0,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step177472 : Forces 13 101 12 [1,6,0,4,11,2,10,0,0,9,5,3] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step355245 : Forces 13 101 14 [1,6,0,4,0,2,10,11,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355246 : Forces 13 101 14 [1,6,13,4,0,2,10,11,0,9,5,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step355247 : Forces 13 101 14 [1,6,0,4,13,2,10,11,0,9,5,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step433417 : Forces 13 101 16 [1,6,0,4,0,2,10,11,13,9,5,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433418 : Forces 13 101 16 [1,6,15,4,0,2,10,11,13,9,5,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step433419 : Forces 13 101 16 [1,6,0,4,15,2,10,11,13,9,5,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step406980 : Forces 13 101 15 [1,6,0,4,0,2,10,11,13,9,5,3] [] Required := by
  refine splitGap ?_ step433417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433418⟩, True.intro⟩, step433419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355248 : Forces 13 101 14 [1,6,0,4,0,2,10,11,13,9,5,3] [] Required := by
  refine advance 9 11 ?_ step406980
  decide +kernel

theorem step265392 : Forces 13 101 13 [1,6,0,4,0,2,10,11,0,9,5,3] [] Required := by
  refine splitGap ?_ step355245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355246⟩, True.intro⟩, step355247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177473 : Forces 13 101 12 [1,6,0,4,0,2,10,11,0,9,5,3] [] Required := by
  refine advance 5 7 ?_ step265392
  decide +kernel

theorem step177474 : Forces 13 101 12 [1,6,0,4,0,2,10,0,11,9,5,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step110443 : Forces 13 101 11 [1,6,0,4,0,2,10,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step177470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177471⟩, True.intro⟩, step177472⟩, True.intro⟩, True.intro⟩, step177473⟩, step177474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177475 : Forces 13 101 12 [1,6,0,4,0,2,0,10,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177476 : Forces 13 101 12 [1,6,11,4,0,2,0,10,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step177477 : Forces 13 101 12 [1,6,0,4,11,2,0,10,0,9,5,3] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step265393 : Forces 13 101 13 [1,6,0,4,0,2,11,10,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265394 : Forces 13 101 13 [1,6,12,4,0,2,11,10,0,9,5,3] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step265395 : Forces 13 101 13 [1,6,0,4,12,2,11,10,0,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265396 : Forces 13 101 13 [1,6,0,4,0,2,11,10,12,9,5,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step177478 : Forces 13 101 12 [1,6,0,4,0,2,11,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step265393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265394⟩, True.intro⟩, step265395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265397 : Forces 13 101 13 [1,6,0,4,0,2,0,10,11,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265398 : Forces 13 101 13 [1,6,12,4,0,2,0,10,11,9,5,3] [] Required := by
  refine priced 4 [(1,p 0x1120e61a3148)] ?_
  decide +kernel

theorem step265399 : Forces 13 101 13 [1,6,0,4,12,2,0,10,11,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265400 : Forces 13 101 13 [1,6,0,4,0,2,12,10,11,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step177479 : Forces 13 101 12 [1,6,0,4,0,2,0,10,11,9,5,3] [] Required := by
  refine splitGap ?_ step265397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265398⟩, True.intro⟩, step265399⟩, True.intro⟩, step265400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110444 : Forces 13 101 11 [1,6,0,4,0,2,0,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step177475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177476⟩, True.intro⟩, step177477⟩, True.intro⟩, step177478⟩, True.intro⟩, step177479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177480 : Forces 13 101 12 [1,6,0,4,0,2,0,0,10,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177481 : Forces 13 101 12 [1,6,11,4,0,2,0,0,10,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step177482 : Forces 13 101 12 [1,6,0,4,11,2,0,0,10,9,5,3] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step177483 : Forces 13 101 12 [1,6,0,4,0,2,11,0,10,9,5,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step265401 : Forces 13 101 13 [1,6,0,4,0,2,0,11,10,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265402 : Forces 13 101 13 [1,6,12,4,0,2,0,11,10,9,5,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step265403 : Forces 13 101 13 [1,6,0,4,12,2,0,11,10,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265404 : Forces 13 101 13 [1,6,0,4,0,2,12,11,10,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step177484 : Forces 13 101 12 [1,6,0,4,0,2,0,11,10,9,5,3] [] Required := by
  refine splitGap ?_ step265401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265402⟩, True.intro⟩, step265403⟩, True.intro⟩, step265404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110445 : Forces 13 101 11 [1,6,0,4,0,2,0,0,10,9,5,3] [] Required := by
  refine splitGap ?_ step177480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177481⟩, True.intro⟩, step177482⟩, True.intro⟩, step177483⟩, step177484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58122 : Forces 13 101 10 [1,6,0,4,0,2,0,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step110440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110441⟩, True.intro⟩, step110442⟩, True.intro⟩, step110443⟩, step110444⟩, step110445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26680 : Forces 13 101 9 [1,6,0,4,0,2,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step58116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58117⟩, True.intro⟩, step58118⟩, True.intro⟩, step58119⟩, step58120⟩, step58121⟩, step58122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12123 : Forces 13 101 8 [1,6,0,4,0,2,0,0,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step26680
  decide +kernel

theorem step5290 : Forces 13 101 7 [1,6,0,4,0,2,0,0,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step12123
  decide +kernel

theorem step5291 : Forces 13 101 7 [1,0,6,4,0,2,0,0,0,0,5,3] [] Required := by
  refine priced 10002 [(15,p 0x65965324e62241481ca31a3082),(122,p 0x6595d324e62239481ca3122082),(638,p 0x6595d324e61e314818a3122082),(106,p 0x6594d320e61e314814a3122082),(304,p 0x6574d120e61e314814a3122082),(107,p 0x32ba6890730f18a4122082),(365,p 0x329a6890730d14a4122082)] ?_
  decide +kernel

theorem step5292 : Forces 13 101 7 [1,0,0,4,6,2,0,0,0,0,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step5293 : Forces 13 101 7 [1,0,0,4,0,2,6,0,0,0,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step12124 : Forces 13 101 8 [1,0,0,4,0,2,0,6,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step12125 : Forces 13 101 8 [1,7,0,4,0,2,0,6,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12126 : Forces 13 101 8 [1,0,7,4,0,2,0,6,0,0,5,3] [] Required := by
  refine priced 10002 [(122,p 0x32c98941930e626414820a31a3082),(488,p 0x32c98941324e61e314818a3122082),(122,p 0x32b94941324e61e314818a3122082),(488,p 0x32a92941120e61a314818a3122082),(365,p 0x65325282241cc18a5122082)] ?_
  decide +kernel

theorem step12127 : Forces 13 101 8 [1,0,0,4,7,2,0,6,0,0,5,3] [] Required := by
  refine priced 10001 [(250,p 0x32c98941324e610728839079a3082),(750,p 0x32c98941324e61072873905962882),(167,p 0x18a5111ce60a1082)] ?_
  decide +kernel

theorem step12128 : Forces 13 101 8 [1,0,0,4,0,2,7,6,0,0,5,3] [] Required := by
  refine priced 10001 [(333,p 0x32c98940a49c4a4c4482906962882),(334,p 0x32c98940a49c4a4c4482906922082),(666,p 0x195494a04a4e3462904922082),(667,p 0x294a0a1082)] ?_
  decide +kernel

theorem step12129 : Forces 13 101 8 [1,0,0,4,0,2,0,6,7,0,5,3] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4c829079a3082),(371,p 0x32629231482649cc3c62906922082),(370,p 0x32629229482649cc3462904922082),(926,p 0xa1082)] ?_
  decide +kernel

theorem step58123 : Forces 13 101 10 [1,0,0,4,0,2,0,6,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step177485 : Forces 13 101 12 [1,9,0,4,0,2,0,6,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177486 : Forces 13 101 12 [1,9,11,4,0,2,0,6,0,7,5,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step177487 : Forces 13 101 12 [1,9,0,4,11,2,0,6,0,7,5,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step406981 : Forces 13 101 15 [1,9,0,4,0,2,11,6,0,7,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step444946 : Forces 13 101 17 [1,9,14,4,0,2,11,6,0,7,5,3] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step444947 : Forces 13 101 17 [1,9,14,4,16,2,11,6,0,7,5,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step444948 : Forces 13 101 17 [1,9,14,4,0,2,11,6,16,7,5,3] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step433420 : Forces 13 101 16 [1,9,14,4,0,2,11,6,0,7,5,3] [] Required := by
  refine splitGap ?_ step444946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406982 : Forces 13 101 15 [1,9,14,4,0,2,11,6,0,7,5,3] [] Required := by
  refine advance 9 12 ?_ step433420
  decide +kernel

theorem step406983 : Forces 13 101 15 [1,9,0,4,14,2,11,6,0,7,5,3] [] Required := by
  refine priced 4 [(1,p 0x2a4a5024318818c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step406984 : Forces 13 101 15 [1,9,0,4,0,2,11,6,14,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step355249 : Forces 13 101 14 [1,9,0,4,0,2,11,6,0,7,5,3] [] Required := by
  refine splitGap ?_ step406981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406982⟩, True.intro⟩, step406983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265405 : Forces 13 101 13 [1,9,0,4,0,2,11,6,0,7,5,3] [] Required := by
  refine advance 5 7 ?_ step355249
  decide +kernel

theorem step177488 : Forces 13 101 12 [1,9,0,4,0,2,11,6,0,7,5,3] [] Required := by
  refine advance 9 11 ?_ step265405
  decide +kernel

theorem step177489 : Forces 13 101 12 [1,9,0,4,0,2,0,6,11,7,5,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step110446 : Forces 13 101 11 [1,9,0,4,0,2,0,6,0,7,5,3] [] Required := by
  refine splitGap ?_ step177485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177486⟩, True.intro⟩, step177487⟩, True.intro⟩, step177488⟩, True.intro⟩, step177489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58124 : Forces 13 101 10 [1,9,0,4,0,2,0,6,0,7,5,3] [] Required := by
  refine advance 0 2 ?_ step110446
  decide +kernel

theorem step58125 : Forces 13 101 10 [1,0,9,4,0,2,0,6,0,7,5,3] [] Required := by
  refine priced 9998 [(156,p 0xc98941930e622414820a31a3082),(313,p 0xc98941324e622394818a3122082),(312,p 0xb92941120e61a314814a3122082),(781,p 0x5c94a0890730d18a4122082)] ?_
  decide +kernel

theorem step58126 : Forces 13 101 10 [1,0,0,4,9,2,0,6,0,7,5,3] [] Required := by
  refine collision 3 6 9 12 15 ?_
  decide +kernel

theorem step58127 : Forces 13 101 10 [1,0,0,4,0,2,9,6,0,7,5,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step58128 : Forces 13 101 10 [1,0,0,4,0,2,0,6,9,7,5,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step26681 : Forces 13 101 9 [1,0,0,4,0,2,0,6,0,7,5,3] [] Required := by
  refine splitGap ?_ step58123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58124⟩, step58125⟩, True.intro⟩, step58126⟩, True.intro⟩, step58127⟩, True.intro⟩, step58128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12130 : Forces 13 101 8 [1,0,0,4,0,2,0,6,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step26681
  decide +kernel

theorem step5294 : Forces 13 101 7 [1,0,0,4,0,2,0,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step12124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12125⟩, step12126⟩, True.intro⟩, step12127⟩, True.intro⟩, step12128⟩, True.intro⟩, step12129⟩, step12130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5295 : Forces 13 101 7 [1,0,0,4,0,2,0,0,6,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step12131 : Forces 13 101 8 [1,0,0,4,0,2,0,0,0,6,5,3] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step12132 : Forces 13 101 8 [1,7,0,4,0,2,0,0,0,6,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12133 : Forces 13 101 8 [1,0,7,4,0,2,0,0,0,6,5,3] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step12134 : Forces 13 101 8 [1,0,0,4,7,2,0,0,0,6,5,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step12135 : Forces 13 101 8 [1,0,0,4,0,2,7,0,0,6,5,3] [] Required := by
  refine priced 9999 [(1296,p 0x1954941c420c3c72904922082),(185,p 0x1544841c420c3c72904922082),(556,p 0x1344841c420c2c529048a1082)] ?_
  decide +kernel

theorem step58129 : Forces 13 101 10 [1,0,0,4,0,2,0,7,0,6,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step265406 : Forces 13 101 13 [1,9,0,4,0,2,0,7,0,6,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265407 : Forces 13 101 13 [1,9,12,4,0,2,0,7,0,6,5,3] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61e3148)] ?_
  decide +kernel

theorem step265408 : Forces 13 101 13 [1,9,0,4,12,2,0,7,0,6,5,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step265409 : Forces 13 101 13 [1,9,0,4,0,2,12,7,0,6,5,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step265410 : Forces 13 101 13 [1,9,0,4,0,2,0,7,12,6,5,3] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step177490 : Forces 13 101 12 [1,9,0,4,0,2,0,7,0,6,5,3] [] Required := by
  refine splitGap ?_ step265406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265407⟩, True.intro⟩, step265408⟩, True.intro⟩, step265409⟩, True.intro⟩, step265410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110447 : Forces 13 101 11 [1,9,0,4,0,2,0,7,0,6,5,3] [] Required := by
  refine advance 9 11 ?_ step177490
  decide +kernel

theorem step58130 : Forces 13 101 10 [1,9,0,4,0,2,0,7,0,6,5,3] [] Required := by
  refine advance 0 2 ?_ step110447
  decide +kernel

theorem step58131 : Forces 13 101 10 [1,0,9,4,0,2,0,7,0,6,5,3] [] Required := by
  refine priced 9998 [(156,p 0xc98941930e622414820a31a3082),(313,p 0xc98941324e622394818a3122082),(312,p 0xb92941120e61a314814a3122082),(781,p 0x5c94a0890730d18a4122082)] ?_
  decide +kernel

theorem step58132 : Forces 13 101 10 [1,0,0,4,9,2,0,7,0,6,5,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step58133 : Forces 13 101 10 [1,0,0,4,0,2,9,7,0,6,5,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step58134 : Forces 13 101 10 [1,0,0,4,0,2,0,7,9,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step26682 : Forces 13 101 9 [1,0,0,4,0,2,0,7,0,6,5,3] [] Required := by
  refine splitGap ?_ step58129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58130⟩, step58131⟩, True.intro⟩, step58132⟩, True.intro⟩, step58133⟩, True.intro⟩, step58134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12136 : Forces 13 101 8 [1,0,0,4,0,2,0,7,0,6,5,3] [] Required := by
  refine advance 10 12 ?_ step26682
  decide +kernel

theorem step12137 : Forces 13 101 8 [1,0,0,4,0,2,0,0,7,6,5,3] [] Required := by
  refine priced 10001 [(172,p 0xcaa49cc4482906922082),(518,p 0xca641cc3c72906922082),(689,p 0x9a641cc3c62904922082),(173,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step5296 : Forces 13 101 7 [1,0,0,4,0,2,0,0,0,6,5,3] [] Required := by
  refine splitGap ?_ step12131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12132⟩, step12133⟩, True.intro⟩, step12134⟩, True.intro⟩, step12135⟩, step12136⟩, step12137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1978 : Forces 13 101 6 [1,0,0,4,0,2,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step5289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5290⟩, step5291⟩, True.intro⟩, step5292⟩, True.intro⟩, step5293⟩, step5294⟩, step5295⟩, step5296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step607 : Forces 13 101 5 [1,0,0,0,4,2,0,0,0,0,0,3] [] Required := by
  refine priced 20 [(1,p 0x32cb2ca649cc24e51e69a3082),(1,p 0x32cb29a241cc1ce51a48e1882),(1,p 0x32caa9a241cc1ce51a38e1882),(1,p 0x6554c842038a1082)] ?_
  decide +kernel

theorem step608 : Forces 13 101 5 [1,0,0,0,0,2,4,0,0,0,0,3] [] Required := by
  refine priced 10001 [(741,p 0x32cb2992838941889e4922082),(463,p 0x32cb2992838841879a4922082),(92,p 0x32cae990838841879a4922082),(93,p 0x32cae990838841879a48e1882),(92,p 0x32caa990838841879a48e1882),(278,p 0x32caa990838841879248e1882),(93,p 0x32caa890838841879248e1882)] ?_
  decide +kernel

theorem step1979 : Forces 13 101 6 [1,0,0,0,0,2,0,4,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504c939889e5962882),(1,p 0x32cb24a504c839879a4922082),(1,p 0x32ca64a5044739869638e1882)] ?_
  decide +kernel

theorem step12138 : Forces 13 101 8 [1,5,0,0,0,2,0,4,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26683 : Forces 13 101 9 [1,5,7,0,0,2,0,4,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step26684 : Forces 13 101 9 [1,5,7,8,0,2,0,4,0,0,0,3] [] Required := by
  refine priced 9999 [(370,p 0x65964c4a0992730f18a40c51862883142),(371,p 0xcb2a94941120e61a3148),(740,p 0xcb2a92941120e61a2948),(371,p 0x32baa4a50447398314a),(370,p 0x32aa64a50447398314a),(371,p 0x32aa64a503c7398314a)] ?_
  decide +kernel

theorem step26685 : Forces 13 101 9 [1,5,7,0,8,2,0,4,0,0,0,3] [] Required := by
  refine priced 9998 [(704,p 0x65964c4a0a94730939488c41862083102),(141,p 0x32ca64a504483982108),(282,p 0x6554c94a039ce),(1549,p 0x325294)] ?_
  decide +kernel

theorem step26686 : Forces 13 101 9 [1,5,7,0,0,2,8,4,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step26687 : Forces 13 101 9 [1,5,7,0,0,2,0,4,8,0,0,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step58135 : Forces 13 101 10 [1,5,7,0,0,2,0,4,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step58136 : Forces 13 101 10 [1,5,7,9,0,2,0,4,0,8,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58137 : Forces 13 101 10 [1,5,7,0,9,2,0,4,0,8,0,3] [] Required := by
  refine priced 5002 [(349,p 0x3262d464c4a0a94730939488c41862083102),(116,p 0x19316a2a52504483982108),(872,p 0x62d6)] ?_
  decide +kernel

theorem step58138 : Forces 13 101 10 [1,5,7,0,0,2,9,4,0,8,0,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step58139 : Forces 13 101 10 [1,5,7,0,0,2,0,4,9,8,0,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step58140 : Forces 13 101 10 [1,5,7,0,0,2,0,4,0,8,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step26688 : Forces 13 101 9 [1,5,7,0,0,2,0,4,0,8,0,3] [] Required := by
  refine splitGap ?_ step58135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58136⟩, step58137⟩, True.intro⟩, step58138⟩, True.intro⟩, step58139⟩, True.intro⟩, step58140⟩, True.intro⟩
  decide +kernel

theorem step58141 : Forces 13 101 10 [1,5,7,0,0,2,0,4,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step58142 : Forces 13 101 10 [1,5,7,9,0,2,0,4,0,0,8,3] [] Required := by
  refine priced 10003 [(385,p 0x1964c4a099273111ca40c51862883142),(384,p 0x32b92941120e61a3148),(1154,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step58143 : Forces 13 101 10 [1,5,7,0,9,2,0,4,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58144 : Forces 13 101 10 [1,5,7,0,0,2,9,4,0,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58145 : Forces 13 101 10 [1,5,7,0,0,2,0,4,9,0,8,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step110448 : Forces 13 101 11 [1,5,7,0,0,2,0,4,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step110449 : Forces 13 101 11 [1,5,7,10,0,2,0,4,0,9,8,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step110450 : Forces 13 101 11 [1,5,7,0,10,2,0,4,0,9,8,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step110451 : Forces 13 101 11 [1,5,7,0,0,2,10,4,0,9,8,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step110452 : Forces 13 101 11 [1,5,7,0,0,2,0,4,10,9,8,3] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step58146 : Forces 13 101 10 [1,5,7,0,0,2,0,4,0,9,8,3] [] Required := by
  refine splitGap ?_ step110448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110449⟩, step110450⟩, True.intro⟩, step110451⟩, True.intro⟩, step110452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26689 : Forces 13 101 9 [1,5,7,0,0,2,0,4,0,0,8,3] [] Required := by
  refine splitGap ?_ step58141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58142⟩, step58143⟩, True.intro⟩, step58144⟩, True.intro⟩, step58145⟩, step58146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12139 : Forces 13 101 8 [1,5,7,0,0,2,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step26683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26684⟩, step26685⟩, True.intro⟩, step26686⟩, True.intro⟩, step26687⟩, step26688⟩, step26689⟩, True.intro⟩
  decide +kernel

end Pure13L101
