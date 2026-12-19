import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20585 : Forces 13 101 8 [4,1,0,3,0,0,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step20586 : Forces 13 101 8 [4,1,7,3,0,0,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step20587 : Forces 13 101 8 [4,1,0,3,7,0,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(556,p 0xc98b51965544831439882c518828c2),(555,p 0xc98b51955344831439882c518828c2),(556,p 0x64c5a89a279a318a)] ?_
  decide +kernel

theorem step20588 : Forces 13 101 8 [4,1,0,3,0,7,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(354,p 0xc98b51965524e622414834618828c2),(133,p 0xc98b51955320e61e394824418820c2),(221,p 0xc98b51955120e61e394824418820c2),(619,p 0xc98b51955120e61e314824418820c2),(45,p 0xc98b5154d120e61a314824418820c2),(575,p 0x316b2239ce)] ?_
  decide +kernel

theorem step47274 : Forces 13 101 9 [4,1,0,3,0,0,7,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step47275 : Forces 13 101 9 [4,1,8,3,0,0,7,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step47276 : Forces 13 101 9 [4,1,0,3,8,0,7,0,0,6,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2520e4c831441882c518828c2),(833,p 0x64c5a8caa520e44831439882c518828c2),(278,p 0x18b5894a4318c),(278,p 0xc5ac318c)] ?_
  decide +kernel

theorem step47277 : Forces 13 101 9 [4,1,0,3,0,8,7,0,0,6,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x64c5a8caa4a0e21061e394824418820c2),(417,p 0x64c5a8aa6420e21061e394824418820c2),(833,p 0xb5ac4210)] ?_
  decide +kernel

theorem step97123 : Forces 13 101 10 [4,1,0,3,0,0,7,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step97124 : Forces 13 101 10 [4,1,9,3,0,0,7,8,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4d11ca40a51852882942),(1,p 0x64c5a8c92940949c89e3148),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step97125 : Forces 13 101 10 [4,1,0,3,9,0,7,8,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step97126 : Forces 13 101 10 [4,1,0,3,0,9,7,8,0,6,0,2] [] Required := by
  refine priced 9998 [(526,p 0x3262d464c4a05a4e292622414834618828c2),(351,p 0x19316a2e525025271e314824418820c2),(351,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step97127 : Forces 13 101 10 [4,1,0,3,0,0,7,8,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step97128 : Forces 13 101 10 [4,1,0,3,0,0,7,8,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step47278 : Forces 13 101 9 [4,1,0,3,0,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step97123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97124⟩, True.intro⟩, step97125⟩, step97126⟩, True.intro⟩, True.intro⟩, step97127⟩, True.intro⟩, step97128⟩, True.intro⟩
  decide +kernel

theorem step47279 : Forces 13 101 9 [4,1,0,3,0,0,7,0,8,6,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step97129 : Forces 13 101 10 [4,1,0,3,0,0,7,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step97130 : Forces 13 101 10 [4,1,9,3,0,0,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97131 : Forces 13 101 10 [4,1,0,3,9,0,7,0,0,6,8,2] [] Required := by
  refine priced 9 [(1,p 0xcaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] ?_
  decide +kernel

theorem step97132 : Forces 13 101 10 [4,1,0,3,0,9,7,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step97133 : Forces 13 101 10 [4,1,0,3,0,0,7,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step97134 : Forces 13 101 10 [4,1,0,3,0,0,7,0,9,6,8,2] [] Required := by
  refine priced 10001 [(179,p 0x64a41c89e39482c518820c2),(1071,p 0x54941c89e314824418820c2),(357,p 0x4c841c79a314824418820c2),(893,p 0x84206962948)] ?_
  decide +kernel

theorem step47280 : Forces 13 101 9 [4,1,0,3,0,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step97129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97130⟩, True.intro⟩, step97131⟩, step97132⟩, True.intro⟩, step97133⟩, step97134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20589 : Forces 13 101 8 [4,1,0,3,0,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step47274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47275⟩, True.intro⟩, step47276⟩, step47277⟩, True.intro⟩, step47278⟩, step47279⟩, True.intro⟩, step47280⟩, True.intro⟩
  decide +kernel

theorem step47281 : Forces 13 101 9 [4,1,0,3,0,0,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step47282 : Forces 13 101 9 [4,1,8,3,0,0,0,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step47283 : Forces 13 101 9 [4,1,0,3,8,0,0,7,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step47284 : Forces 13 101 9 [4,1,0,3,0,8,0,7,0,6,0,2] [] Required := by
  refine priced 51 [(2,p 0x64c5a8c98941928e622414834618828c2),(1,p 0x64c5a8c98941524e622414834618828c2),(3,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step47285 : Forces 13 101 9 [4,1,0,3,0,0,8,7,0,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x64c5a8c98940a49c9a241482c518828c2),(333,p 0x64c5a8a94940949c89a314824418820c2),(333,p 0x3262d45494a089a314824418820c2)] ?_
  decide +kernel

theorem step47286 : Forces 13 101 9 [4,1,0,3,0,0,0,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step97135 : Forces 13 101 10 [4,1,0,3,0,0,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step97136 : Forces 13 101 10 [4,1,9,3,0,0,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97137 : Forces 13 101 10 [4,1,0,3,9,0,0,7,0,6,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc9894154c8314418834618830c2),(334,p 0xc9894134c831439882c518828c2),(333,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step249334 : Forces 13 101 12 [4,1,0,3,0,9,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249335 : Forces 13 101 12 [4,1,11,3,0,9,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step249336 : Forces 13 101 12 [4,1,0,3,11,9,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step346462 : Forces 13 101 13 [4,1,0,3,0,9,11,7,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346463 : Forces 13 101 13 [4,1,12,3,0,9,11,7,0,6,8,2] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step346464 : Forces 13 101 13 [4,1,0,3,12,9,11,7,0,6,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step346465 : Forces 13 101 13 [4,1,0,3,0,9,11,7,12,6,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step249337 : Forces 13 101 12 [4,1,0,3,0,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step346462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346463⟩, True.intro⟩, step346464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249338 : Forces 13 101 12 [4,1,0,3,0,9,0,7,11,6,8,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162841 : Forces 13 101 11 [4,1,0,3,0,9,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step249334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249335⟩, True.intro⟩, step249336⟩, True.intro⟩, step249337⟩, True.intro⟩, step249338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97138 : Forces 13 101 10 [4,1,0,3,0,9,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162841
  decide +kernel

theorem step97139 : Forces 13 101 10 [4,1,0,3,0,0,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step97140 : Forces 13 101 10 [4,1,0,3,0,0,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step47287 : Forces 13 101 9 [4,1,0,3,0,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step97135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97136⟩, True.intro⟩, step97137⟩, step97138⟩, step97139⟩, True.intro⟩, step97140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20590 : Forces 13 101 8 [4,1,0,3,0,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step47281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47282⟩, True.intro⟩, step47283⟩, step47284⟩, step47285⟩, True.intro⟩, step47286⟩, True.intro⟩, step47287⟩, True.intro⟩
  decide +kernel

theorem step20591 : Forces 13 101 8 [4,1,0,3,0,0,0,0,7,6,0,2] [] Required := by
  refine priced 10002 [(476,p 0xc98b50c5a4caa89e39482c518828c2),(238,p 0xc98b50c5a4caa89e394824418820c2),(715,p 0xc98b50c5a4aa679e394824418820c2)] ?_
  decide +kernel

theorem step47288 : Forces 13 101 9 [4,1,0,3,0,0,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step47289 : Forces 13 101 9 [4,1,8,3,0,0,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47290 : Forces 13 101 9 [4,1,0,3,8,0,0,0,0,6,7,2] [] Required := by
  refine priced 9999 [(370,p 0x196534c831439882c518828c2),(741,p 0x195d344831439882c518828c2),(370,p 0x2689e318c)] ?_
  decide +kernel

theorem step162842 : Forces 13 101 11 [4,1,0,3,0,8,0,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162843 : Forces 13 101 11 [4,1,10,3,0,8,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step162844 : Forces 13 101 11 [4,1,0,3,10,8,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step162845 : Forces 13 101 11 [4,1,0,3,0,8,10,0,0,6,7,2] [] Required := by
  refine priced 6 [(1,p 0xcaa420e21061e394824418820c2)] ?_
  decide +kernel

theorem step249339 : Forces 13 101 12 [4,1,0,3,0,8,0,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249340 : Forces 13 101 12 [4,1,11,3,0,8,0,10,0,6,7,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step249341 : Forces 13 101 12 [4,1,0,3,11,8,0,10,0,6,7,2] [] Required := by
  refine priced 8 [(1,p 0x64a4a0890730739439c82c518820c2),(2,p 0x94a439ce)] ?_
  decide +kernel

theorem step346466 : Forces 13 101 13 [4,1,0,3,0,8,11,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346467 : Forces 13 101 13 [4,1,12,3,0,8,11,10,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step346468 : Forces 13 101 13 [4,1,0,3,12,8,11,10,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346469 : Forces 13 101 13 [4,1,0,3,0,8,11,10,12,6,7,2] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step249342 : Forces 13 101 12 [4,1,0,3,0,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step346466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346467⟩, True.intro⟩, step346468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249343 : Forces 13 101 12 [4,1,0,3,0,8,0,10,11,6,7,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162846 : Forces 13 101 11 [4,1,0,3,0,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step249339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249340⟩, True.intro⟩, step249341⟩, True.intro⟩, step249342⟩, True.intro⟩, step249343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162847 : Forces 13 101 11 [4,1,0,3,0,8,0,0,10,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x55120e61e394824418820c2)] ?_
  decide +kernel

theorem step97141 : Forces 13 101 10 [4,1,0,3,0,8,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step162842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162843⟩, True.intro⟩, step162844⟩, True.intro⟩, step162845⟩, step162846⟩, step162847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47291 : Forces 13 101 9 [4,1,0,3,0,8,0,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step97141
  decide +kernel

theorem step162848 : Forces 13 101 11 [4,1,0,3,0,0,8,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162849 : Forces 13 101 11 [4,1,10,3,0,0,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step162850 : Forces 13 101 11 [4,1,0,3,10,0,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step249344 : Forces 13 101 12 [4,1,0,3,0,10,8,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step249345 : Forces 13 101 12 [4,1,11,3,0,10,8,0,0,6,7,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step249346 : Forces 13 101 12 [4,1,0,3,11,10,8,0,0,6,7,2] [] Required := by
  refine priced 10003 [(714,p 0x1954941c420c2c518820c2),(715,p 0x1954941c420c24418820c2)] ?_
  decide +kernel

theorem step346470 : Forces 13 101 13 [4,1,0,3,0,10,8,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346471 : Forces 13 101 13 [4,1,12,3,0,10,8,11,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step346472 : Forces 13 101 13 [4,1,0,3,12,10,8,11,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346473 : Forces 13 101 13 [4,1,0,3,0,10,8,11,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step249347 : Forces 13 101 12 [4,1,0,3,0,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step346470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346471⟩, True.intro⟩, step346472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249348 : Forces 13 101 12 [4,1,0,3,0,10,8,0,11,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step162851 : Forces 13 101 11 [4,1,0,3,0,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step249344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249345⟩, True.intro⟩, step249346⟩, True.intro⟩, True.intro⟩, step249347⟩, step249348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249349 : Forces 13 101 12 [4,1,0,3,0,0,8,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step249350 : Forces 13 101 12 [4,1,11,3,0,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step249351 : Forces 13 101 12 [4,1,0,3,11,0,8,10,0,6,7,2] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831439882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step346474 : Forces 13 101 13 [4,1,0,3,0,11,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346475 : Forces 13 101 13 [4,1,12,3,0,11,8,10,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step346476 : Forces 13 101 13 [4,1,0,3,12,11,8,10,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346477 : Forces 13 101 13 [4,1,0,3,0,11,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step249352 : Forces 13 101 12 [4,1,0,3,0,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step346474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346475⟩, True.intro⟩, step346476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249353 : Forces 13 101 12 [4,1,0,3,0,0,8,10,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step162852 : Forces 13 101 11 [4,1,0,3,0,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step249349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249350⟩, True.intro⟩, step249351⟩, step249352⟩, True.intro⟩, True.intro⟩, step249353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162853 : Forces 13 101 11 [4,1,0,3,0,0,8,0,10,6,7,2] [] Required := by
  refine priced 10002 [(833,p 0x54941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x84206962948)] ?_
  decide +kernel

theorem step97142 : Forces 13 101 10 [4,1,0,3,0,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step162848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162849⟩, True.intro⟩, step162850⟩, step162851⟩, True.intro⟩, step162852⟩, step162853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47292 : Forces 13 101 9 [4,1,0,3,0,0,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step97142
  decide +kernel

theorem step162854 : Forces 13 101 11 [4,1,0,3,0,0,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step162855 : Forces 13 101 11 [4,1,10,3,0,0,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step162856 : Forces 13 101 11 [4,1,0,3,10,0,0,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step249354 : Forces 13 101 12 [4,1,0,3,0,10,0,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249355 : Forces 13 101 12 [4,1,11,3,0,10,0,8,0,6,7,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step249356 : Forces 13 101 12 [4,1,0,3,11,10,0,8,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step346478 : Forces 13 101 13 [4,1,0,3,0,10,11,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346479 : Forces 13 101 13 [4,1,12,3,0,10,11,8,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step346480 : Forces 13 101 13 [4,1,0,3,12,10,11,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346481 : Forces 13 101 13 [4,1,0,3,0,10,11,8,12,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step249357 : Forces 13 101 12 [4,1,0,3,0,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step346478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346479⟩, True.intro⟩, step346480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249358 : Forces 13 101 12 [4,1,0,3,0,10,0,8,11,6,7,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162857 : Forces 13 101 11 [4,1,0,3,0,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step249354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249355⟩, True.intro⟩, step249356⟩, True.intro⟩, step249357⟩, True.intro⟩, step249358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249359 : Forces 13 101 12 [4,1,0,3,0,0,10,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step249360 : Forces 13 101 12 [4,1,11,3,0,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step249361 : Forces 13 101 12 [4,1,0,3,11,0,10,8,0,6,7,2] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831439882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step346482 : Forces 13 101 13 [4,1,0,3,0,11,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346483 : Forces 13 101 13 [4,1,12,3,0,11,10,8,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step346484 : Forces 13 101 13 [4,1,0,3,12,11,10,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346485 : Forces 13 101 13 [4,1,0,3,0,11,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step249362 : Forces 13 101 12 [4,1,0,3,0,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step346482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346483⟩, True.intro⟩, step346484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249363 : Forces 13 101 12 [4,1,0,3,0,0,10,8,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step162858 : Forces 13 101 11 [4,1,0,3,0,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step249359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249360⟩, True.intro⟩, step249361⟩, step249362⟩, True.intro⟩, True.intro⟩, step249363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162859 : Forces 13 101 11 [4,1,0,3,0,0,0,8,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step97143 : Forces 13 101 10 [4,1,0,3,0,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step162854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162855⟩, True.intro⟩, step162856⟩, step162857⟩, step162858⟩, True.intro⟩, step162859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47293 : Forces 13 101 9 [4,1,0,3,0,0,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step97143
  decide +kernel

theorem step47294 : Forces 13 101 9 [4,1,0,3,0,0,0,0,8,6,7,2] [] Required := by
  refine priced 10003 [(455,p 0xcaa89e39482c518820c2),(454,p 0xba689e39482c518820c2),(455,p 0xaa689e394824418820c2)] ?_
  decide +kernel

theorem step20592 : Forces 13 101 8 [4,1,0,3,0,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step47288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47289⟩, True.intro⟩, step47290⟩, step47291⟩, step47292⟩, step47293⟩, step47294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9227 : Forces 13 101 7 [4,1,0,3,0,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step20585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20586⟩, True.intro⟩, step20587⟩, step20588⟩, step20589⟩, step20590⟩, step20591⟩, True.intro⟩, step20592⟩, True.intro⟩
  decide +kernel

theorem step20593 : Forces 13 101 8 [4,1,0,3,0,0,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step20594 : Forces 13 101 8 [4,1,7,3,0,0,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step20595 : Forces 13 101 8 [4,1,0,3,7,0,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x6596534c831439882c518828c2),(555,p 0x65955344831439882c518828c2),(556,p 0xba689e318c)] ?_
  decide +kernel

end Pure13L101
