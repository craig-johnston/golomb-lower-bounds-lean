import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19728 : Forces 13 101 8 [2,1,0,5,0,0,0,0,0,6,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step19729 : Forces 13 101 8 [2,1,7,5,0,0,0,0,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step19730 : Forces 13 101 8 [2,1,0,5,7,0,0,0,0,6,0,4] [] Required := by
  refine priced 10000 [(270,p 0xc98b519655448314398834518828c2),(541,p 0xc98b5195d544831439882c518828c2),(203,p 0xc98b51955344831439882c518828c2),(67,p 0xc98b51955344731439882c518828c2),(541,p 0x64c5a89a279a318a),(67,p 0x64c5a889e318c)] ?_
  decide +kernel

theorem step44332 : Forces 13 101 9 [2,1,0,5,0,7,0,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44333 : Forces 13 101 9 [2,1,8,5,0,7,0,0,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step44334 : Forces 13 101 9 [2,1,0,5,8,7,0,0,0,6,0,4] [] Required := by
  refine priced 10002 [(533,p 0x64c5a8cb2a94730839441c834618830c2),(134,p 0x64c5a8caa990730739439c82c518828c2),(266,p 0x64c5a8caa990730739439c824418820c2),(134,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step91361 : Forces 13 101 10 [2,1,0,5,0,7,8,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step91362 : Forces 13 101 10 [2,1,9,5,0,7,8,0,0,6,0,4] [] Required := by
  refine collision 1 4 5 7 15 ?_
  decide +kernel

theorem step91363 : Forces 13 101 10 [2,1,0,5,9,7,8,0,0,6,0,4] [] Required := by
  refine priced 10004 [(455,p 0x3262d4659290712830841442082c518828c2),(227,p 0xc98b51954941c420c2c518820c2),(227,p 0xc98b51954941c420c24418820c2),(455,p 0xc98b5174c841c420c24418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step91364 : Forces 13 101 10 [2,1,0,5,0,7,8,9,0,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d464b4a0524e25262239482c518828c2),(444,p 0x19316a2e525025271e314824418820c2),(222,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step91365 : Forces 13 101 10 [2,1,0,5,0,7,8,0,9,6,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step91366 : Forces 13 101 10 [2,1,0,5,0,7,8,0,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step44335 : Forces 13 101 9 [2,1,0,5,0,7,8,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step91361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91362⟩, True.intro⟩, step91363⟩, True.intro⟩, True.intro⟩, step91364⟩, step91365⟩, True.intro⟩, step91366⟩, True.intro⟩
  decide +kernel

theorem step44336 : Forces 13 101 9 [2,1,0,5,0,7,0,8,0,6,0,4] [] Required := by
  refine priced 10002 [(463,p 0x64c5a8c98941728e622414834618830c2),(463,p 0x64c5a8b94941320e61e314824418820c2),(93,p 0x64c5a8b94941120e61e314824418820c2),(92,p 0x64c5a8b94941120e61a314824418820c2),(93,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step44337 : Forces 13 101 9 [2,1,0,5,0,7,0,0,8,6,0,4] [] Required := by
  refine priced 10002 [(408,p 0x64c5a862d265524e622394834618828c2),(102,p 0x64c5a862d25d320e61e394824418820c2),(612,p 0x64c5a862d255320e61e394824418820c2),(102,p 0x64c5a862d255320e61a314824418820c2),(103,p 0x64c5a862d255120e61a314824418820c2)] ?_
  decide +kernel

theorem step91367 : Forces 13 101 10 [2,1,0,5,0,7,0,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91368 : Forces 13 101 10 [2,1,9,5,0,7,0,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91369 : Forces 13 101 10 [2,1,0,5,9,7,0,0,0,6,8,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step154921 : Forces 13 101 11 [2,1,0,5,0,7,9,0,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step154922 : Forces 13 101 11 [2,1,10,5,0,7,9,0,0,6,8,4] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step154923 : Forces 13 101 11 [2,1,0,5,10,7,9,0,0,6,8,4] [] Required := by
  refine priced 17 [(1,p 0x6592907128308414420834618828c2),(1,p 0x1954841c420c24418820c2)] ?_
  decide +kernel

theorem step236740 : Forces 13 101 12 [2,1,0,5,0,7,9,10,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step236741 : Forces 13 101 12 [2,1,11,5,0,7,9,10,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step236742 : Forces 13 101 12 [2,1,0,5,11,7,9,10,0,6,8,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step236743 : Forces 13 101 12 [2,1,0,5,0,7,9,10,11,6,8,4] [] Required := by
  refine priced 10002 [(556,p 0x1e394824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step154924 : Forces 13 101 11 [2,1,0,5,0,7,9,10,0,6,8,4] [] Required := by
  refine splitGap ?_ step236740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236741⟩, True.intro⟩, step236742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154925 : Forces 13 101 11 [2,1,0,5,0,7,9,0,10,6,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step91370 : Forces 13 101 10 [2,1,0,5,0,7,9,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step154921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154922⟩, True.intro⟩, step154923⟩, True.intro⟩, True.intro⟩, step154924⟩, step154925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154926 : Forces 13 101 11 [2,1,0,5,0,7,0,9,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154927 : Forces 13 101 11 [2,1,10,5,0,7,0,9,0,6,8,4] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step154928 : Forces 13 101 11 [2,1,0,5,10,7,0,9,0,6,8,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step236744 : Forces 13 101 12 [2,1,0,5,0,7,10,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step236745 : Forces 13 101 12 [2,1,11,5,0,7,10,9,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step236746 : Forces 13 101 12 [2,1,0,5,11,7,10,9,0,6,8,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step236747 : Forces 13 101 12 [2,1,0,5,0,7,10,9,11,6,8,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step154929 : Forces 13 101 11 [2,1,0,5,0,7,10,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step236744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236745⟩, True.intro⟩, step236746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154930 : Forces 13 101 11 [2,1,0,5,0,7,0,9,10,6,8,4] [] Required := by
  refine priced 10002 [(556,p 0x1320e61e314824418820c2),(1111,p 0x1120e61a314824418820c2),(2222,p 0x739c294a)] ?_
  decide +kernel

theorem step91371 : Forces 13 101 10 [2,1,0,5,0,7,0,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step154926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154927⟩, True.intro⟩, step154928⟩, True.intro⟩, step154929⟩, True.intro⟩, step154930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91372 : Forces 13 101 10 [2,1,0,5,0,7,0,0,9,6,8,4] [] Required := by
  refine priced 10002 [(385,p 0x65524e622394834618828c2),(192,p 0x5d320e61e394824418820c2),(385,p 0x55320e61e394824418820c2),(192,p 0x55320e61e314824418820c2),(192,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step44338 : Forces 13 101 9 [2,1,0,5,0,7,0,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step91367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91368⟩, True.intro⟩, step91369⟩, True.intro⟩, step91370⟩, step91371⟩, step91372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19731 : Forces 13 101 8 [2,1,0,5,0,7,0,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step44332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44333⟩, True.intro⟩, step44334⟩, True.intro⟩, step44335⟩, step44336⟩, step44337⟩, True.intro⟩, step44338⟩, True.intro⟩
  decide +kernel

theorem step44339 : Forces 13 101 9 [2,1,0,5,0,0,7,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step44340 : Forces 13 101 9 [2,1,8,5,0,0,7,0,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step44341 : Forces 13 101 9 [2,1,0,5,8,0,7,0,0,6,0,4] [] Required := by
  refine priced 51 [(3,p 0x64c5a8cae520e4c831441882c518828c2),(2,p 0x64c5a8caa4a0e44731439882c518828c2),(1,p 0x64c5a8caa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step91373 : Forces 13 101 10 [2,1,0,5,0,8,7,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step91374 : Forces 13 101 10 [2,1,9,5,0,8,7,0,0,6,0,4] [] Required := by
  refine collision 1 4 5 7 15 ?_
  decide +kernel

theorem step91375 : Forces 13 101 10 [2,1,0,5,9,8,7,0,0,6,0,4] [] Required := by
  refine priced 10004 [(455,p 0x3262d4659290712830841442082c518828c2),(227,p 0xc98b51954941c420c2c518820c2),(227,p 0xc98b51954941c420c24418820c2),(455,p 0xc98b5174c841c420c24418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step91376 : Forces 13 101 10 [2,1,0,5,0,8,7,9,0,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d464b4a0524e25262239482c518828c2),(444,p 0x19316a2e525025271e314824418820c2),(222,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step91377 : Forces 13 101 10 [2,1,0,5,0,8,7,0,9,6,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step91378 : Forces 13 101 10 [2,1,0,5,0,8,7,0,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step44342 : Forces 13 101 9 [2,1,0,5,0,8,7,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step91373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91374⟩, True.intro⟩, step91375⟩, True.intro⟩, True.intro⟩, step91376⟩, step91377⟩, True.intro⟩, step91378⟩, True.intro⟩
  decide +kernel

theorem step91379 : Forces 13 101 10 [2,1,0,5,0,0,7,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step91380 : Forces 13 101 10 [2,1,9,5,0,0,7,8,0,6,0,4] [] Required := by
  refine collision 1 4 6 8 15 ?_
  decide +kernel

theorem step91381 : Forces 13 101 10 [2,1,0,5,9,0,7,8,0,6,0,4] [] Required := by
  refine priced 10005 [(152,p 0x3262d464c4a0524e4c8314418834618830c2),(606,p 0x3262d464c4a04a4e4c831439882c518828c2),(151,p 0x3262d464b4a04a4e4c831439882c518828c2),(152,p 0x3262d45ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step91382 : Forces 13 101 10 [2,1,0,5,0,9,7,8,0,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d464b4a0524e25262239482c518828c2),(444,p 0x19316a2e525025271e314824418820c2),(222,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step91383 : Forces 13 101 10 [2,1,0,5,0,0,7,8,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step91384 : Forces 13 101 10 [2,1,0,5,0,0,7,8,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step44343 : Forces 13 101 9 [2,1,0,5,0,0,7,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step91379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91380⟩, True.intro⟩, step91381⟩, step91382⟩, True.intro⟩, True.intro⟩, step91383⟩, True.intro⟩, step91384⟩, True.intro⟩
  decide +kernel

theorem step44344 : Forces 13 101 9 [2,1,0,5,0,0,7,0,8,6,0,4] [] Required := by
  refine priced 9997 [(370,p 0x64c5a862d264a41c99e39482c518828c2),(371,p 0x64c5a862d254a41c89e394824418820c2),(740,p 0x64c5a862d24c941c89e314824418820c2)] ?_
  decide +kernel

theorem step91385 : Forces 13 101 10 [2,1,0,5,0,0,7,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step91386 : Forces 13 101 10 [2,1,9,5,0,0,7,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91387 : Forces 13 101 10 [2,1,0,5,9,0,7,0,0,6,8,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step154931 : Forces 13 101 11 [2,1,0,5,0,9,7,0,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step154932 : Forces 13 101 11 [2,1,10,5,0,9,7,0,0,6,8,4] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step236748 : Forces 13 101 12 [2,1,0,5,10,9,7,0,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step236749 : Forces 13 101 12 [2,1,11,5,10,9,7,0,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step236750 : Forces 13 101 12 [2,1,0,5,10,9,7,11,0,6,8,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step236751 : Forces 13 101 12 [2,1,0,5,10,9,7,0,11,6,8,4] [] Required := by
  refine priced 6 [(1,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step154933 : Forces 13 101 11 [2,1,0,5,10,9,7,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step236748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236750⟩, step236751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236752 : Forces 13 101 12 [2,1,0,5,0,9,7,10,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step236753 : Forces 13 101 12 [2,1,11,5,0,9,7,10,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step236754 : Forces 13 101 12 [2,1,0,5,11,9,7,10,0,6,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step236755 : Forces 13 101 12 [2,1,0,5,0,9,7,10,11,6,8,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step154934 : Forces 13 101 11 [2,1,0,5,0,9,7,10,0,6,8,4] [] Required := by
  refine splitGap ?_ step236752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236753⟩, True.intro⟩, step236754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154935 : Forces 13 101 11 [2,1,0,5,0,9,7,0,10,6,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step91388 : Forces 13 101 10 [2,1,0,5,0,9,7,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step154931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154932⟩, True.intro⟩, step154933⟩, True.intro⟩, True.intro⟩, step154934⟩, step154935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154936 : Forces 13 101 11 [2,1,0,5,0,0,7,9,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154937 : Forces 13 101 11 [2,1,10,5,0,0,7,9,0,6,8,4] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step154938 : Forces 13 101 11 [2,1,0,5,10,0,7,9,0,6,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step236756 : Forces 13 101 12 [2,1,0,5,0,10,7,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step236757 : Forces 13 101 12 [2,1,11,5,0,10,7,9,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step236758 : Forces 13 101 12 [2,1,0,5,11,10,7,9,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step236759 : Forces 13 101 12 [2,1,0,5,0,10,7,9,11,6,8,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step154939 : Forces 13 101 11 [2,1,0,5,0,10,7,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step236756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236757⟩, True.intro⟩, step236758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154940 : Forces 13 101 11 [2,1,0,5,0,0,7,9,10,6,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step91389 : Forces 13 101 10 [2,1,0,5,0,0,7,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step154936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154937⟩, True.intro⟩, step154938⟩, step154939⟩, True.intro⟩, True.intro⟩, step154940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91390 : Forces 13 101 10 [2,1,0,5,0,0,7,0,9,6,8,4] [] Required := by
  refine priced 10004 [(455,p 0x64a41c9a239482c518828c2),(151,p 0x54941c89e39482c518828c2),(303,p 0x54941c89e394824418820c2),(455,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step44345 : Forces 13 101 9 [2,1,0,5,0,0,7,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step91385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91386⟩, True.intro⟩, step91387⟩, step91388⟩, True.intro⟩, step91389⟩, step91390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19732 : Forces 13 101 8 [2,1,0,5,0,0,7,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step44339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44340⟩, True.intro⟩, step44341⟩, step44342⟩, True.intro⟩, step44343⟩, step44344⟩, True.intro⟩, step44345⟩, True.intro⟩
  decide +kernel

theorem step44346 : Forces 13 101 9 [2,1,0,5,0,0,0,7,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step44347 : Forces 13 101 9 [2,1,8,5,0,0,0,7,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step44348 : Forces 13 101 9 [2,1,0,5,8,0,0,7,0,6,0,4] [] Required := by
  refine priced 5001 [(173,p 0x64c5a8c9894154c8314418834618830c2),(303,p 0x64c5a8c9894134c831439882c518828c2),(22,p 0xc98b515252822318c2c518828c2)] ?_
  decide +kernel

theorem step91391 : Forces 13 101 10 [2,1,0,5,0,8,0,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91392 : Forces 13 101 10 [2,1,9,5,0,8,0,7,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a099273111ca40a51852882942),(1,p 0x64c5a8c92941320e61e3148),(1,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step91393 : Forces 13 101 10 [2,1,0,5,9,8,0,7,0,6,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step91394 : Forces 13 101 10 [2,1,0,5,0,8,9,7,0,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d464b4a0524e25262239482c518828c2),(444,p 0x19316a2e525025271e314824418820c2),(222,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step91395 : Forces 13 101 10 [2,1,0,5,0,8,0,7,9,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step154941 : Forces 13 101 11 [2,1,0,5,0,8,0,7,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154942 : Forces 13 101 11 [2,1,10,5,0,8,0,7,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step154943 : Forces 13 101 11 [2,1,0,5,10,8,0,7,0,6,9,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step236760 : Forces 13 101 12 [2,1,0,5,0,8,10,7,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step236761 : Forces 13 101 12 [2,1,11,5,0,8,10,7,0,6,9,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step236762 : Forces 13 101 12 [2,1,0,5,11,8,10,7,0,6,9,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step236763 : Forces 13 101 12 [2,1,0,5,0,8,10,7,11,6,9,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step154944 : Forces 13 101 11 [2,1,0,5,0,8,10,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step236760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236761⟩, True.intro⟩, step236762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154945 : Forces 13 101 11 [2,1,0,5,0,8,0,7,10,6,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91396 : Forces 13 101 10 [2,1,0,5,0,8,0,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step154941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154942⟩, True.intro⟩, step154943⟩, True.intro⟩, step154944⟩, True.intro⟩, step154945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44349 : Forces 13 101 9 [2,1,0,5,0,8,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step91391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91392⟩, True.intro⟩, step91393⟩, True.intro⟩, step91394⟩, True.intro⟩, step91395⟩, True.intro⟩, step91396⟩, True.intro⟩
  decide +kernel

theorem step91397 : Forces 13 101 10 [2,1,0,5,0,0,8,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step91398 : Forces 13 101 10 [2,1,9,5,0,0,8,7,0,6,0,4] [] Required := by
  refine collision 1 4 6 8 15 ?_
  decide +kernel

theorem step91399 : Forces 13 101 10 [2,1,0,5,9,0,8,7,0,6,0,4] [] Required := by
  refine priced 10005 [(152,p 0x3262d464c4a0524e4c8314418834618830c2),(606,p 0x3262d464c4a04a4e4c831439882c518828c2),(151,p 0x3262d464b4a04a4e4c831439882c518828c2),(152,p 0x3262d45ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step91400 : Forces 13 101 10 [2,1,0,5,0,9,8,7,0,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d464b4a0524e25262239482c518828c2),(444,p 0x19316a2e525025271e314824418820c2),(222,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step91401 : Forces 13 101 10 [2,1,0,5,0,0,8,7,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step91402 : Forces 13 101 10 [2,1,0,5,0,0,8,7,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step44350 : Forces 13 101 9 [2,1,0,5,0,0,8,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step91397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91398⟩, True.intro⟩, step91399⟩, step91400⟩, True.intro⟩, True.intro⟩, step91401⟩, True.intro⟩, step91402⟩, True.intro⟩
  decide +kernel

theorem step44351 : Forces 13 101 9 [2,1,0,5,0,0,0,7,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step91403 : Forces 13 101 10 [2,1,0,5,0,0,0,7,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step91404 : Forces 13 101 10 [2,1,9,5,0,0,0,7,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91405 : Forces 13 101 10 [2,1,0,5,9,0,0,7,0,6,8,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step154946 : Forces 13 101 11 [2,1,0,5,0,9,0,7,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154947 : Forces 13 101 11 [2,1,10,5,0,9,0,7,0,6,8,4] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step154948 : Forces 13 101 11 [2,1,0,5,10,9,0,7,0,6,8,4] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step236764 : Forces 13 101 12 [2,1,0,5,0,9,10,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step236765 : Forces 13 101 12 [2,1,11,5,0,9,10,7,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step236766 : Forces 13 101 12 [2,1,0,5,11,9,10,7,0,6,8,4] [] Required := by
  refine priced 33 [(2,p 0xc98940a49c4a4c34618830c2),(1,p 0xc98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step236767 : Forces 13 101 12 [2,1,0,5,0,9,10,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step154949 : Forces 13 101 11 [2,1,0,5,0,9,10,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step236764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236765⟩, True.intro⟩, step236766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154950 : Forces 13 101 11 [2,1,0,5,0,9,0,7,10,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91406 : Forces 13 101 10 [2,1,0,5,0,9,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step154946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154947⟩, True.intro⟩, step154948⟩, True.intro⟩, step154949⟩, True.intro⟩, step154950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154951 : Forces 13 101 11 [2,1,0,5,0,0,9,7,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154952 : Forces 13 101 11 [2,1,10,5,0,0,9,7,0,6,8,4] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step154953 : Forces 13 101 11 [2,1,0,5,10,0,9,7,0,6,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step236768 : Forces 13 101 12 [2,1,0,5,0,10,9,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step236769 : Forces 13 101 12 [2,1,11,5,0,10,9,7,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step236770 : Forces 13 101 12 [2,1,0,5,11,10,9,7,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step236771 : Forces 13 101 12 [2,1,0,5,0,10,9,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step154954 : Forces 13 101 11 [2,1,0,5,0,10,9,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step236768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236769⟩, True.intro⟩, step236770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154955 : Forces 13 101 11 [2,1,0,5,0,0,9,7,10,6,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step91407 : Forces 13 101 10 [2,1,0,5,0,0,9,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step154951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154952⟩, True.intro⟩, step154953⟩, step154954⟩, True.intro⟩, True.intro⟩, step154955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91408 : Forces 13 101 10 [2,1,0,5,0,0,0,7,9,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step44352 : Forces 13 101 9 [2,1,0,5,0,0,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step91403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91404⟩, True.intro⟩, step91405⟩, step91406⟩, step91407⟩, True.intro⟩, step91408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19733 : Forces 13 101 8 [2,1,0,5,0,0,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step44346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44347⟩, True.intro⟩, step44348⟩, step44349⟩, step44350⟩, True.intro⟩, step44351⟩, True.intro⟩, step44352⟩, True.intro⟩
  decide +kernel

theorem step19734 : Forces 13 101 8 [2,1,0,5,0,0,0,0,7,6,0,4] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a4baa89e39482c418820c2),(1,p 0xc98b50c5a4aa279e314824418820c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step44353 : Forces 13 101 9 [2,1,0,5,0,0,0,0,0,6,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step44354 : Forces 13 101 9 [2,1,8,5,0,0,0,0,0,6,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44355 : Forces 13 101 9 [2,1,0,5,8,0,0,0,0,6,7,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step91409 : Forces 13 101 10 [2,1,0,5,0,8,0,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91410 : Forces 13 101 10 [2,1,9,5,0,8,0,0,0,6,7,4] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step91411 : Forces 13 101 10 [2,1,0,5,9,8,0,0,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step91412 : Forces 13 101 10 [2,1,0,5,0,8,9,0,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step154956 : Forces 13 101 11 [2,1,0,5,0,8,0,9,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154957 : Forces 13 101 11 [2,1,10,5,0,8,0,9,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332301 : Forces 13 101 13 [2,1,0,5,10,8,0,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332302 : Forces 13 101 13 [2,1,12,5,10,8,0,9,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step428967 : Forces 13 101 15 [2,1,0,5,10,8,12,9,0,6,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428968 : Forces 13 101 15 [2,1,14,5,10,8,12,9,0,6,7,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428969 : Forces 13 101 15 [2,1,0,5,10,8,12,9,14,6,7,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step395679 : Forces 13 101 14 [2,1,0,5,10,8,12,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step428967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332303 : Forces 13 101 13 [2,1,0,5,10,8,12,9,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395679
  decide +kernel

theorem step332304 : Forces 13 101 13 [2,1,0,5,10,8,0,9,12,6,7,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step236772 : Forces 13 101 12 [2,1,0,5,10,8,0,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step332301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332303⟩, True.intro⟩, step332304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154958 : Forces 13 101 11 [2,1,0,5,10,8,0,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step236772
  decide +kernel

theorem step332305 : Forces 13 101 13 [2,1,0,5,0,8,10,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332306 : Forces 13 101 13 [2,1,12,5,0,8,10,9,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step332307 : Forces 13 101 13 [2,1,0,5,12,8,10,9,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step332308 : Forces 13 101 13 [2,1,0,5,0,8,10,9,12,6,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step236773 : Forces 13 101 12 [2,1,0,5,0,8,10,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step332305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332306⟩, True.intro⟩, step332307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154959 : Forces 13 101 11 [2,1,0,5,0,8,10,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step236773
  decide +kernel

theorem step154960 : Forces 13 101 11 [2,1,0,5,0,8,0,9,10,6,7,4] [] Required := by
  refine priced 10002 [(556,p 0x1320e61e314824418820c2),(1111,p 0x1120e61a314824418820c2),(2222,p 0x739c294a)] ?_
  decide +kernel

theorem step91413 : Forces 13 101 10 [2,1,0,5,0,8,0,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step154956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154957⟩, True.intro⟩, step154958⟩, True.intro⟩, step154959⟩, True.intro⟩, step154960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91414 : Forces 13 101 10 [2,1,0,5,0,8,0,0,9,6,7,4] [] Required := by
  refine priced 10002 [(385,p 0x65524e622394834618828c2),(192,p 0x5d320e61e394824418820c2),(385,p 0x55320e61e394824418820c2),(192,p 0x55320e61e314824418820c2),(192,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step44356 : Forces 13 101 9 [2,1,0,5,0,8,0,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step91409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91410⟩, True.intro⟩, step91411⟩, True.intro⟩, step91412⟩, step91413⟩, step91414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91415 : Forces 13 101 10 [2,1,0,5,0,0,8,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step91416 : Forces 13 101 10 [2,1,9,5,0,0,8,0,0,6,7,4] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step154961 : Forces 13 101 11 [2,1,0,5,9,0,8,0,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step154962 : Forces 13 101 11 [2,1,10,5,9,0,8,0,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332309 : Forces 13 101 13 [2,1,0,5,9,10,8,0,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step332310 : Forces 13 101 13 [2,1,12,5,9,10,8,0,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step443182 : Forces 13 101 16 [2,1,0,5,9,10,8,12,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443183 : Forces 13 101 16 [2,1,15,5,9,10,8,12,0,6,7,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step443184 : Forces 13 101 16 [2,1,0,5,9,10,8,12,15,6,7,4] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step428970 : Forces 13 101 15 [2,1,0,5,9,10,8,12,0,6,7,4] [] Required := by
  refine splitGap ?_ step443182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395680 : Forces 13 101 14 [2,1,0,5,9,10,8,12,0,6,7,4] [] Required := by
  refine advance 3 5 ?_ step428970
  decide +kernel

theorem step332311 : Forces 13 101 13 [2,1,0,5,9,10,8,12,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395680
  decide +kernel

theorem step332312 : Forces 13 101 13 [2,1,0,5,9,10,8,0,12,6,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step236774 : Forces 13 101 12 [2,1,0,5,9,10,8,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step332309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332311⟩, step332312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154963 : Forces 13 101 11 [2,1,0,5,9,10,8,0,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step236774
  decide +kernel

theorem step154964 : Forces 13 101 11 [2,1,0,5,9,0,8,10,0,6,7,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step154965 : Forces 13 101 11 [2,1,0,5,9,0,8,0,10,6,7,4] [] Required := by
  refine priced 10001 [(323,p 0x325a0e4c831441882c518828c2),(645,p 0x2a4a0e44731439882c518820c2),(322,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step91417 : Forces 13 101 10 [2,1,0,5,9,0,8,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step154961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154962⟩, True.intro⟩, True.intro⟩, step154963⟩, True.intro⟩, step154964⟩, step154965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91418 : Forces 13 101 10 [2,1,0,5,0,9,8,0,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step91419 : Forces 13 101 10 [2,1,0,5,0,0,8,9,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step91420 : Forces 13 101 10 [2,1,0,5,0,0,8,0,9,6,7,4] [] Required := by
  refine priced 10004 [(455,p 0x64a41c9a239482c518828c2),(151,p 0x54941c89e39482c518828c2),(303,p 0x54941c89e394824418820c2),(455,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step44357 : Forces 13 101 9 [2,1,0,5,0,0,8,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step91415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91416⟩, True.intro⟩, step91417⟩, step91418⟩, True.intro⟩, step91419⟩, step91420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91421 : Forces 13 101 10 [2,1,0,5,0,0,0,8,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step91422 : Forces 13 101 10 [2,1,9,5,0,0,0,8,0,6,7,4] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step91423 : Forces 13 101 10 [2,1,0,5,9,0,0,8,0,6,7,4] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834618830c2),(667,p 0xc98941544831439882c518828c2),(667,p 0x1e318c)] ?_
  decide +kernel

theorem step154966 : Forces 13 101 11 [2,1,0,5,0,9,0,8,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154967 : Forces 13 101 11 [2,1,10,5,0,9,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332313 : Forces 13 101 13 [2,1,0,5,10,9,0,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332314 : Forces 13 101 13 [2,1,12,5,10,9,0,8,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step428971 : Forces 13 101 15 [2,1,0,5,10,9,12,8,0,6,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428972 : Forces 13 101 15 [2,1,14,5,10,9,12,8,0,6,7,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428973 : Forces 13 101 15 [2,1,0,5,10,9,12,8,14,6,7,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step395681 : Forces 13 101 14 [2,1,0,5,10,9,12,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step428971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332315 : Forces 13 101 13 [2,1,0,5,10,9,12,8,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395681
  decide +kernel

theorem step332316 : Forces 13 101 13 [2,1,0,5,10,9,0,8,12,6,7,4] [] Required := by
  refine priced 9999 [(667,p 0x992730839439c82c518828c2),(666,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step236775 : Forces 13 101 12 [2,1,0,5,10,9,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step332313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332315⟩, True.intro⟩, step332316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154968 : Forces 13 101 11 [2,1,0,5,10,9,0,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step236775
  decide +kernel

theorem step332317 : Forces 13 101 13 [2,1,0,5,0,9,10,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332318 : Forces 13 101 13 [2,1,12,5,0,9,10,8,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step332319 : Forces 13 101 13 [2,1,0,5,12,9,10,8,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step332320 : Forces 13 101 13 [2,1,0,5,0,9,10,8,12,6,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step236776 : Forces 13 101 12 [2,1,0,5,0,9,10,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step332317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332318⟩, True.intro⟩, step332319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154969 : Forces 13 101 11 [2,1,0,5,0,9,10,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step236776
  decide +kernel

theorem step154970 : Forces 13 101 11 [2,1,0,5,0,9,0,8,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91424 : Forces 13 101 10 [2,1,0,5,0,9,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step154966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154967⟩, True.intro⟩, step154968⟩, True.intro⟩, step154969⟩, True.intro⟩, step154970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91425 : Forces 13 101 10 [2,1,0,5,0,0,9,8,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step91426 : Forces 13 101 10 [2,1,0,5,0,0,0,8,9,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step44358 : Forces 13 101 9 [2,1,0,5,0,0,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step91421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91422⟩, True.intro⟩, step91423⟩, step91424⟩, step91425⟩, True.intro⟩, step91426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44359 : Forces 13 101 9 [2,1,0,5,0,0,0,0,8,6,7,4] [] Required := by
  refine priced 9999 [(667,p 0xcaa89e39482c518828c2),(666,p 0xaa689e394824418820c2)] ?_
  decide +kernel

theorem step19735 : Forces 13 101 8 [2,1,0,5,0,0,0,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step44353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44354⟩, True.intro⟩, step44355⟩, step44356⟩, step44357⟩, step44358⟩, step44359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8982 : Forces 13 101 7 [2,1,0,5,0,0,0,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step19728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19729⟩, True.intro⟩, step19730⟩, step19731⟩, step19732⟩, step19733⟩, step19734⟩, True.intro⟩, step19735⟩, True.intro⟩
  decide +kernel

theorem step19736 : Forces 13 101 8 [2,1,0,5,0,0,0,0,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step19737 : Forces 13 101 8 [2,1,7,5,0,0,0,0,0,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step19738 : Forces 13 101 8 [2,1,0,5,7,0,0,0,0,0,6,4] [] Required := by
  refine priced 10001 [(556,p 0x6596534c831439882c518828c2),(555,p 0x65955344831439882c518828c2),(556,p 0xba689e318c)] ?_
  decide +kernel

end Pure13L101
