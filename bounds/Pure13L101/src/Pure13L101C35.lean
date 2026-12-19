import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10493 : Forces 13 101 8 [1,2,0,6,0,0,0,0,0,4,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step10494 : Forces 13 101 8 [1,2,7,6,0,0,0,0,0,4,0,5] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step10495 : Forces 13 101 8 [1,2,0,6,7,0,0,0,0,4,0,5] [] Required := by
  refine priced 10003 [(256,p 0xc98b5196554c8314418834618830c2),(65,p 0xc98b5195d544831441882c518828c2),(641,p 0xc98b5195d544731439882c518828c2),(64,p 0xc98b51955344731439882c518828c2),(192,p 0x64c5a8aa279e318a),(577,p 0x64b5a889e318c)] ?_
  decide +kernel

theorem step22354 : Forces 13 101 9 [1,2,0,6,0,7,0,0,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step22355 : Forces 13 101 9 [1,2,8,6,0,7,0,0,0,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step22356 : Forces 13 101 9 [1,2,0,6,8,7,0,0,0,4,0,5] [] Required := by
  refine priced 10002 [(526,p 0x64c5a8cb2b94730839441c834618830c2),(176,p 0x64c5a8caa890730739439c82c518828c2),(351,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step22357 : Forces 13 101 9 [1,2,0,6,0,7,8,0,0,4,0,5] [] Required := by
  refine priced 9997 [(333,p 0x64c5a8cb25a0e290622414834618830c2),(334,p 0x64c5a8caa4a0e21061e394824418820c2),(666,p 0x64c5a8baa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step22358 : Forces 13 101 9 [1,2,0,6,0,7,0,8,0,4,0,5] [] Required := by
  refine priced 10003 [(439,p 0x64c5a8c98941728e622414834618830c2),(87,p 0x64c5a8c96941320e61e314824418820c2),(351,p 0x64c5a8b94941320e61e314824418820c2),(88,p 0x64c5a8b94941120e61e314824418820c2),(175,p 0x64c5a8a94941120e61e314824418820c2),(88,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step22359 : Forces 13 101 9 [1,2,0,6,0,7,0,0,8,4,0,5] [] Required := by
  refine priced 4998 [(111,p 0x64c5a862d26592ce62a414834618830c2),(111,p 0x64c5a862d25d524e61e394824418820c2),(500,p 0x64c5a862d25511ce61e314824418820c2)] ?_
  decide +kernel

theorem step50315 : Forces 13 101 10 [1,2,0,6,0,7,0,0,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50316 : Forces 13 101 10 [1,2,9,6,0,7,0,0,0,4,8,5] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step50317 : Forces 13 101 10 [1,2,0,6,9,7,0,0,0,4,8,5] [] Required := by
  refine priced 10002 [(556,p 0xcb2a92730839441c834618830c2),(555,p 0xcaa990730739439c824418820c2)] ?_
  decide +kernel

theorem step100955 : Forces 13 101 11 [1,2,0,6,0,7,9,0,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100956 : Forces 13 101 11 [1,2,10,6,0,7,9,0,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100957 : Forces 13 101 11 [1,2,0,6,10,7,9,0,0,4,8,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step165930 : Forces 13 101 12 [1,2,0,6,0,7,9,10,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165931 : Forces 13 101 12 [1,2,11,6,0,7,9,10,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165932 : Forces 13 101 12 [1,2,0,6,11,7,9,10,0,4,8,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step165933 : Forces 13 101 12 [1,2,0,6,0,7,9,10,11,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step100958 : Forces 13 101 11 [1,2,0,6,0,7,9,10,0,4,8,5] [] Required := by
  refine splitGap ?_ step165930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165931⟩, True.intro⟩, step165932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100959 : Forces 13 101 11 [1,2,0,6,0,7,9,0,10,4,8,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step50318 : Forces 13 101 10 [1,2,0,6,0,7,9,0,0,4,8,5] [] Required := by
  refine splitGap ?_ step100955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100956⟩, True.intro⟩, step100957⟩, True.intro⟩, True.intro⟩, step100958⟩, step100959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100960 : Forces 13 101 11 [1,2,0,6,0,7,0,9,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100961 : Forces 13 101 11 [1,2,10,6,0,7,0,9,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100962 : Forces 13 101 11 [1,2,0,6,10,7,0,9,0,4,8,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step100963 : Forces 13 101 11 [1,2,0,6,0,7,10,9,0,4,8,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step100964 : Forces 13 101 11 [1,2,0,6,0,7,0,9,10,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50319 : Forces 13 101 10 [1,2,0,6,0,7,0,9,0,4,8,5] [] Required := by
  refine splitGap ?_ step100960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100961⟩, True.intro⟩, step100962⟩, True.intro⟩, step100963⟩, True.intro⟩, step100964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50320 : Forces 13 101 10 [1,2,0,6,0,7,0,0,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22360 : Forces 13 101 9 [1,2,0,6,0,7,0,0,0,4,8,5] [] Required := by
  refine splitGap ?_ step50315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50316⟩, True.intro⟩, step50317⟩, True.intro⟩, step50318⟩, step50319⟩, step50320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10496 : Forces 13 101 8 [1,2,0,6,0,7,0,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step22354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22355⟩, True.intro⟩, step22356⟩, True.intro⟩, step22357⟩, step22358⟩, step22359⟩, True.intro⟩, step22360⟩, True.intro⟩
  decide +kernel

theorem step22361 : Forces 13 101 9 [1,2,0,6,0,0,7,0,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step22362 : Forces 13 101 9 [1,2,8,6,0,0,7,0,0,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step22363 : Forces 13 101 9 [1,2,0,6,8,0,7,0,0,4,0,5] [] Required := by
  refine priced 10003 [(167,p 0x64c5a8cb2620e54931441883c718838c2),(333,p 0x64c5a8cb2520e4c831439882c518828c2),(167,p 0x64c5a8caa520e44831439882c518828c2),(333,p 0x64c5a8caa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step22364 : Forces 13 101 9 [1,2,0,6,0,8,7,0,0,4,0,5] [] Required := by
  refine priced 9997 [(333,p 0x64c5a8cb25a0e290622414834618830c2),(334,p 0x64c5a8caa4a0e21061e394824418820c2),(666,p 0x64c5a8baa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step22365 : Forces 13 101 9 [1,2,0,6,0,0,7,8,0,4,0,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c8a239482c518828c2),(666,p 0x64c5a8b94940949c89e314824418820c2),(667,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22366 : Forces 13 101 9 [1,2,0,6,0,0,7,0,8,4,0,5] [] Required := by
  refine priced 10001 [(556,p 0x64c5a862d264b41c99e39482c518828c2),(555,p 0x64c5a862d254a41c89e39482c518828c2)] ?_
  decide +kernel

theorem step50321 : Forces 13 101 10 [1,2,0,6,0,0,7,0,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step50322 : Forces 13 101 10 [1,2,9,6,0,0,7,0,0,4,8,5] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step50323 : Forces 13 101 10 [1,2,0,6,9,0,7,0,0,4,8,5] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step100965 : Forces 13 101 11 [1,2,0,6,0,9,7,0,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100966 : Forces 13 101 11 [1,2,10,6,0,9,7,0,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100967 : Forces 13 101 11 [1,2,0,6,10,9,7,0,0,4,8,5] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step100968 : Forces 13 101 11 [1,2,0,6,0,9,7,10,0,4,8,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step100969 : Forces 13 101 11 [1,2,0,6,0,9,7,0,10,4,8,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step50324 : Forces 13 101 10 [1,2,0,6,0,9,7,0,0,4,8,5] [] Required := by
  refine splitGap ?_ step100965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100966⟩, True.intro⟩, step100967⟩, True.intro⟩, True.intro⟩, step100968⟩, step100969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100970 : Forces 13 101 11 [1,2,0,6,0,0,7,9,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100971 : Forces 13 101 11 [1,2,10,6,0,0,7,9,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100972 : Forces 13 101 11 [1,2,0,6,10,0,7,9,0,4,8,5] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step100973 : Forces 13 101 11 [1,2,0,6,0,10,7,9,0,4,8,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step100974 : Forces 13 101 11 [1,2,0,6,0,0,7,9,10,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step50325 : Forces 13 101 10 [1,2,0,6,0,0,7,9,0,4,8,5] [] Required := by
  refine splitGap ?_ step100970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100971⟩, True.intro⟩, step100972⟩, step100973⟩, True.intro⟩, True.intro⟩, step100974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50326 : Forces 13 101 10 [1,2,0,6,0,0,7,0,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22367 : Forces 13 101 9 [1,2,0,6,0,0,7,0,0,4,8,5] [] Required := by
  refine splitGap ?_ step50321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50322⟩, True.intro⟩, step50323⟩, step50324⟩, True.intro⟩, step50325⟩, step50326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10497 : Forces 13 101 8 [1,2,0,6,0,0,7,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step22361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22362⟩, True.intro⟩, step22363⟩, step22364⟩, True.intro⟩, step22365⟩, step22366⟩, True.intro⟩, step22367⟩, True.intro⟩
  decide +kernel

theorem step22368 : Forces 13 101 9 [1,2,0,6,0,0,0,7,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step22369 : Forces 13 101 9 [1,2,8,6,0,0,0,7,0,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step22370 : Forces 13 101 9 [1,2,0,6,8,0,0,7,0,4,0,5] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step22371 : Forces 13 101 9 [1,2,0,6,0,8,0,7,0,4,0,5] [] Required := by
  refine priced 10003 [(439,p 0x64c5a8c98941728e622414834618830c2),(87,p 0x64c5a8c96941320e61e314824418820c2),(351,p 0x64c5a8b94941320e61e314824418820c2),(88,p 0x64c5a8b94941120e61e314824418820c2),(175,p 0x64c5a8a94941120e61e314824418820c2),(88,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step22372 : Forces 13 101 9 [1,2,0,6,0,0,8,7,0,4,0,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c8a239482c518828c2),(666,p 0x64c5a8b94940949c89e314824418820c2),(667,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22373 : Forces 13 101 9 [1,2,0,6,0,0,0,7,8,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step50327 : Forces 13 101 10 [1,2,0,6,0,0,0,7,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50328 : Forces 13 101 10 [1,2,9,6,0,0,0,7,0,4,8,5] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step50329 : Forces 13 101 10 [1,2,0,6,9,0,0,7,0,4,8,5] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step100975 : Forces 13 101 11 [1,2,0,6,0,9,0,7,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100976 : Forces 13 101 11 [1,2,10,6,0,9,0,7,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100977 : Forces 13 101 11 [1,2,0,6,10,9,0,7,0,4,8,5] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step100978 : Forces 13 101 11 [1,2,0,6,0,9,10,7,0,4,8,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step100979 : Forces 13 101 11 [1,2,0,6,0,9,0,7,10,4,8,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step50330 : Forces 13 101 10 [1,2,0,6,0,9,0,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step100975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100976⟩, True.intro⟩, step100977⟩, True.intro⟩, step100978⟩, True.intro⟩, step100979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100980 : Forces 13 101 11 [1,2,0,6,0,0,9,7,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100981 : Forces 13 101 11 [1,2,10,6,0,0,9,7,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100982 : Forces 13 101 11 [1,2,0,6,10,0,9,7,0,4,8,5] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step165934 : Forces 13 101 12 [1,2,0,6,0,10,9,7,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165935 : Forces 13 101 12 [1,2,11,6,0,10,9,7,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165936 : Forces 13 101 12 [1,2,0,6,11,10,9,7,0,4,8,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step165937 : Forces 13 101 12 [1,2,0,6,0,10,9,7,11,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step100983 : Forces 13 101 11 [1,2,0,6,0,10,9,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step165934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165935⟩, True.intro⟩, step165936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100984 : Forces 13 101 11 [1,2,0,6,0,0,9,7,10,4,8,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step50331 : Forces 13 101 10 [1,2,0,6,0,0,9,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step100980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100981⟩, True.intro⟩, step100982⟩, step100983⟩, True.intro⟩, True.intro⟩, step100984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50332 : Forces 13 101 10 [1,2,0,6,0,0,0,7,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22374 : Forces 13 101 9 [1,2,0,6,0,0,0,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step50327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50328⟩, True.intro⟩, step50329⟩, step50330⟩, step50331⟩, True.intro⟩, step50332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10498 : Forces 13 101 8 [1,2,0,6,0,0,0,7,0,4,0,5] [] Required := by
  refine splitGap ?_ step22368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22369⟩, True.intro⟩, step22370⟩, step22371⟩, step22372⟩, True.intro⟩, step22373⟩, True.intro⟩, step22374⟩, True.intro⟩
  decide +kernel

theorem step10499 : Forces 13 101 8 [1,2,0,6,0,0,0,0,7,4,0,5] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4caa89e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22375 : Forces 13 101 9 [1,2,0,6,0,0,0,0,0,4,7,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step22376 : Forces 13 101 9 [1,2,8,6,0,0,0,0,0,4,7,5] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step22377 : Forces 13 101 9 [1,2,0,6,8,0,0,0,0,4,7,5] [] Required := by
  refine priced 9 [(1,p 0x195d344731439882c518828c2),(1,p 0x2689e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step22378 : Forces 13 101 9 [1,2,0,6,0,8,0,0,0,4,7,5] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step50333 : Forces 13 101 10 [1,2,0,6,0,0,8,0,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step50334 : Forces 13 101 10 [1,2,9,6,0,0,8,0,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50335 : Forces 13 101 10 [1,2,0,6,9,0,8,0,0,4,7,5] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step100985 : Forces 13 101 11 [1,2,0,6,0,9,8,0,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100986 : Forces 13 101 11 [1,2,10,6,0,9,8,0,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100987 : Forces 13 101 11 [1,2,0,6,10,9,8,0,0,4,7,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step349153 : Forces 13 101 14 [1,2,0,6,0,9,8,10,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349154 : Forces 13 101 14 [1,2,13,6,0,9,8,10,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404038 : Forces 13 101 15 [1,2,0,6,13,9,8,10,0,4,7,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404039 : Forces 13 101 15 [1,2,14,6,13,9,8,10,0,4,7,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404040 : Forces 13 101 15 [1,2,0,6,13,9,8,10,14,4,7,5] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step349155 : Forces 13 101 14 [1,2,0,6,13,9,8,10,0,4,7,5] [] Required := by
  refine splitGap ?_ step404038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349156 : Forces 13 101 14 [1,2,0,6,0,9,8,10,13,4,7,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step253301 : Forces 13 101 13 [1,2,0,6,0,9,8,10,0,4,7,5] [] Required := by
  refine splitGap ?_ step349153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349154⟩, True.intro⟩, step349155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165938 : Forces 13 101 12 [1,2,0,6,0,9,8,10,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253301
  decide +kernel

theorem step100988 : Forces 13 101 11 [1,2,0,6,0,9,8,10,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165938
  decide +kernel

theorem step100989 : Forces 13 101 11 [1,2,0,6,0,9,8,0,10,4,7,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step50336 : Forces 13 101 10 [1,2,0,6,0,9,8,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step100985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100986⟩, True.intro⟩, step100987⟩, True.intro⟩, True.intro⟩, step100988⟩, step100989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100990 : Forces 13 101 11 [1,2,0,6,0,0,8,9,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100991 : Forces 13 101 11 [1,2,10,6,0,0,8,9,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100992 : Forces 13 101 11 [1,2,0,6,10,0,8,9,0,4,7,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step349157 : Forces 13 101 14 [1,2,0,6,0,10,8,9,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349158 : Forces 13 101 14 [1,2,13,6,0,10,8,9,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404041 : Forces 13 101 15 [1,2,0,6,13,10,8,9,0,4,7,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404042 : Forces 13 101 15 [1,2,14,6,13,10,8,9,0,4,7,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404043 : Forces 13 101 15 [1,2,0,6,13,10,8,9,14,4,7,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step349159 : Forces 13 101 14 [1,2,0,6,13,10,8,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step404041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349160 : Forces 13 101 14 [1,2,0,6,0,10,8,9,13,4,7,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step253302 : Forces 13 101 13 [1,2,0,6,0,10,8,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step349157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349158⟩, True.intro⟩, step349159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165939 : Forces 13 101 12 [1,2,0,6,0,10,8,9,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253302
  decide +kernel

theorem step100993 : Forces 13 101 11 [1,2,0,6,0,10,8,9,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165939
  decide +kernel

theorem step100994 : Forces 13 101 11 [1,2,0,6,0,0,8,9,10,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step50337 : Forces 13 101 10 [1,2,0,6,0,0,8,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step100990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100991⟩, True.intro⟩, step100992⟩, step100993⟩, True.intro⟩, True.intro⟩, step100994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50338 : Forces 13 101 10 [1,2,0,6,0,0,8,0,9,4,7,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22379 : Forces 13 101 9 [1,2,0,6,0,0,8,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step50333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50334⟩, True.intro⟩, step50335⟩, step50336⟩, True.intro⟩, step50337⟩, step50338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50339 : Forces 13 101 10 [1,2,0,6,0,0,0,8,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50340 : Forces 13 101 10 [1,2,9,6,0,0,0,8,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50341 : Forces 13 101 10 [1,2,0,6,9,0,0,8,0,4,7,5] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step100995 : Forces 13 101 11 [1,2,0,6,0,9,0,8,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100996 : Forces 13 101 11 [1,2,10,6,0,9,0,8,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100997 : Forces 13 101 11 [1,2,0,6,10,9,0,8,0,4,7,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step349161 : Forces 13 101 14 [1,2,0,6,0,9,10,8,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349162 : Forces 13 101 14 [1,2,13,6,0,9,10,8,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349163 : Forces 13 101 14 [1,2,0,6,13,9,10,8,0,4,7,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step349164 : Forces 13 101 14 [1,2,0,6,0,9,10,8,13,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step253303 : Forces 13 101 13 [1,2,0,6,0,9,10,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step349161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349162⟩, True.intro⟩, step349163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165940 : Forces 13 101 12 [1,2,0,6,0,9,10,8,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253303
  decide +kernel

theorem step100998 : Forces 13 101 11 [1,2,0,6,0,9,10,8,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165940
  decide +kernel

theorem step100999 : Forces 13 101 11 [1,2,0,6,0,9,0,8,10,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50342 : Forces 13 101 10 [1,2,0,6,0,9,0,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step100995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100996⟩, True.intro⟩, step100997⟩, True.intro⟩, step100998⟩, True.intro⟩, step100999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101000 : Forces 13 101 11 [1,2,0,6,0,0,9,8,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step101001 : Forces 13 101 11 [1,2,10,6,0,0,9,8,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101002 : Forces 13 101 11 [1,2,0,6,10,0,9,8,0,4,7,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step349165 : Forces 13 101 14 [1,2,0,6,0,10,9,8,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349166 : Forces 13 101 14 [1,2,13,6,0,10,9,8,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349167 : Forces 13 101 14 [1,2,0,6,13,10,9,8,0,4,7,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step349168 : Forces 13 101 14 [1,2,0,6,0,10,9,8,13,4,7,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step253304 : Forces 13 101 13 [1,2,0,6,0,10,9,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step349165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349166⟩, True.intro⟩, step349167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165941 : Forces 13 101 12 [1,2,0,6,0,10,9,8,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253304
  decide +kernel

theorem step101003 : Forces 13 101 11 [1,2,0,6,0,10,9,8,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165941
  decide +kernel

theorem step101004 : Forces 13 101 11 [1,2,0,6,0,0,9,8,10,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step50343 : Forces 13 101 10 [1,2,0,6,0,0,9,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step101000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101001⟩, True.intro⟩, step101002⟩, step101003⟩, True.intro⟩, True.intro⟩, step101004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50344 : Forces 13 101 10 [1,2,0,6,0,0,0,8,9,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step22380 : Forces 13 101 9 [1,2,0,6,0,0,0,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step50339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50340⟩, True.intro⟩, step50341⟩, step50342⟩, step50343⟩, True.intro⟩, step50344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22381 : Forces 13 101 9 [1,2,0,6,0,0,0,0,8,4,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step10500 : Forces 13 101 8 [1,2,0,6,0,0,0,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step22375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22376⟩, True.intro⟩, step22377⟩, step22378⟩, step22379⟩, step22380⟩, step22381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4214 : Forces 13 101 7 [1,2,0,6,0,0,0,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step10493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10494⟩, True.intro⟩, step10495⟩, step10496⟩, step10497⟩, step10498⟩, step10499⟩, True.intro⟩, step10500⟩, True.intro⟩
  decide +kernel

end Pure13L101
