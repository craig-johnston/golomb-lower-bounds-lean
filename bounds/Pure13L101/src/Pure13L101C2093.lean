import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1202 : Forces 13 101 5 [2,0,0,1,0,0,0,0,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x6596594d34472905962882),(1,p 0x6596534d13c62904922082),(1,p 0x6594d344f34529038e1882)] ?_
  decide +kernel

theorem step3646 : Forces 13 101 6 [2,4,0,1,0,0,0,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step3647 : Forces 13 101 6 [2,4,5,1,0,0,0,0,0,0,0,3] [] Required := by
  refine collision 0 2 2 4 6 ?_
  decide +kernel

theorem step3648 : Forces 13 101 6 [2,4,0,1,5,0,0,0,0,0,0,3] [] Required := by
  refine collision 0 2 3 5 6 ?_
  decide +kernel

theorem step20999 : Forces 13 101 8 [2,4,0,1,0,5,0,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step21000 : Forces 13 101 8 [2,4,7,1,0,5,0,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step21001 : Forces 13 101 8 [2,4,0,1,7,5,0,0,0,0,0,3] [] Required := by
  refine priced 9998 [(41,p 0xcb2cb2a94730939441c834618830c2),(203,p 0xcb2cb2a92730839441c834618830c2),(203,p 0xcb2cb2a92730839439c834618830c2),(203,p 0xcb2caa990730839439c834618830c2),(244,p 0xcb2caa990730739439c82c518828c2),(1870,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step21002 : Forces 13 101 8 [2,4,0,1,0,5,7,0,0,0,0,3] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step21003 : Forces 13 101 8 [2,4,0,1,0,5,0,7,0,0,0,3] [] Required := by
  refine priced 9997 [(588,p 0xcb2c98941524e622414834618828c2),(588,p 0xcb2b94941320e61a314824418820c2),(589,p 0x64a52839ce)] ?_
  decide +kernel

theorem step21004 : Forces 13 101 8 [2,4,0,1,0,5,0,0,7,0,0,3] [] Required := by
  refine priced 33 [(1,p 0xcb2629265528e622414834618830c2),(2,p 0xcb2629255324e61e39482c418820c2),(1,p 0xcb2629255320e61a31482c418820c2)] ?_
  decide +kernel

theorem step21005 : Forces 13 101 8 [2,4,0,1,0,5,0,0,0,7,0,3] [] Required := by
  refine priced 10002 [(354,p 0xc98b51965524e622414834618828c2),(133,p 0xc98b51955320e61e394824418820c2),(221,p 0xc98b51955120e61e394824418820c2),(619,p 0xc98b51955120e61e314824418820c2),(45,p 0xc98b5154d120e61a314824418820c2),(575,p 0x316b2239ce)] ?_
  decide +kernel

theorem step48093 : Forces 13 101 9 [2,4,0,1,0,5,0,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48094 : Forces 13 101 9 [2,4,8,1,0,5,0,0,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step48095 : Forces 13 101 9 [2,4,0,1,8,5,0,0,0,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x32cb2a92730839441c83c618830c2),(385,p 0xba689e39cc)] ?_
  decide +kernel

theorem step48096 : Forces 13 101 9 [2,4,0,1,0,5,8,0,0,0,7,3] [] Required := by
  refine priced 10003 [(556,p 0x32caa4a0e25061e394824418820c2),(1111,p 0x32ba64a0e21061e394824418820c2),(555,p 0xa5284210)] ?_
  decide +kernel

theorem step98345 : Forces 13 101 10 [2,4,0,1,0,5,0,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98346 : Forces 13 101 10 [2,4,9,1,0,5,0,8,0,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step98347 : Forces 13 101 10 [2,4,0,1,9,5,0,8,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98348 : Forces 13 101 10 [2,4,0,1,0,5,9,8,0,0,7,3] [] Required := by
  refine priced 4999 [(185,p 0x1964c4a0524e292622414834618830c2),(278,p 0x1964a4a04a4e25261e394824418820c2),(185,p 0x65525281a314824418820c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step98349 : Forces 13 101 10 [2,4,0,1,0,5,0,8,9,0,7,3] [] Required := by
  refine priced 102 [(3,p 0x19314918a41528e622414834618830c2),(2,p 0x19314918a41524e622394834618830c2),(6,p 0x19314914a41324e61e314824418820c2),(1,p 0x19314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step251214 : Forces 13 101 12 [2,4,0,1,0,5,0,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251215 : Forces 13 101 12 [2,4,11,1,0,5,0,8,0,9,7,3] [] Required := by
  refine collision 1 4 9 11 16 ?_
  decide +kernel

theorem step251216 : Forces 13 101 12 [2,4,0,1,11,5,0,8,0,9,7,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step251217 : Forces 13 101 12 [2,4,0,1,0,5,11,8,0,9,7,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step251218 : Forces 13 101 12 [2,4,0,1,0,5,0,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164263 : Forces 13 101 11 [2,4,0,1,0,5,0,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step251214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251215⟩, True.intro⟩, step251216⟩, True.intro⟩, step251217⟩, True.intro⟩, step251218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98350 : Forces 13 101 10 [2,4,0,1,0,5,0,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step164263
  decide +kernel

theorem step48097 : Forces 13 101 9 [2,4,0,1,0,5,0,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step98345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98346⟩, True.intro⟩, step98347⟩, True.intro⟩, step98348⟩, True.intro⟩, step98349⟩, step98350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48098 : Forces 13 101 9 [2,4,0,1,0,5,0,0,8,0,7,3] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e39482c518820c2)] ?_
  decide +kernel

theorem step98351 : Forces 13 101 10 [2,4,0,1,0,5,0,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98352 : Forces 13 101 10 [2,4,9,1,0,5,0,0,0,8,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step98353 : Forces 13 101 10 [2,4,0,1,9,5,0,0,0,8,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98354 : Forces 13 101 10 [2,4,0,1,0,5,9,0,0,8,7,3] [] Required := by
  refine priced 6 [(1,p 0xcaa420e21061e394824418820c2)] ?_
  decide +kernel

theorem step251219 : Forces 13 101 12 [2,4,0,1,0,5,0,9,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251220 : Forces 13 101 12 [2,4,11,1,0,5,0,9,0,8,7,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step251221 : Forces 13 101 12 [2,4,0,1,11,5,0,9,0,8,7,3] [] Required := by
  refine priced 9999 [(533,p 0x64c4a0a94730939441c834618830c2),(267,p 0x64c4a0992730839439c834618830c2),(133,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step347853 : Forces 13 101 13 [2,4,0,1,0,5,11,9,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347854 : Forces 13 101 13 [2,4,12,1,0,5,11,9,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step347855 : Forces 13 101 13 [2,4,0,1,12,5,11,9,0,8,7,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step347856 : Forces 13 101 13 [2,4,0,1,0,5,11,9,12,8,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step251222 : Forces 13 101 12 [2,4,0,1,0,5,11,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step347853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347854⟩, True.intro⟩, step347855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251223 : Forces 13 101 12 [2,4,0,1,0,5,0,9,11,8,7,3] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164264 : Forces 13 101 11 [2,4,0,1,0,5,0,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step251219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251220⟩, True.intro⟩, step251221⟩, True.intro⟩, step251222⟩, True.intro⟩, step251223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98355 : Forces 13 101 10 [2,4,0,1,0,5,0,9,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step164264
  decide +kernel

theorem step98356 : Forces 13 101 10 [2,4,0,1,0,5,0,0,9,8,7,3] [] Required := by
  refine priced 5001 [(135,p 0x65524e62239482c418820c2),(676,p 0x55120e61e314824418820c2),(135,p 0x44f1ce61a3148)] ?_
  decide +kernel

theorem step48099 : Forces 13 101 9 [2,4,0,1,0,5,0,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step98351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98352⟩, True.intro⟩, step98353⟩, True.intro⟩, step98354⟩, step98355⟩, step98356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21006 : Forces 13 101 8 [2,4,0,1,0,5,0,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step48093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48094⟩, True.intro⟩, step48095⟩, True.intro⟩, step48096⟩, step48097⟩, step48098⟩, step48099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9460 : Forces 13 101 7 [2,4,0,1,0,5,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step20999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21000⟩, True.intro⟩, step21001⟩, True.intro⟩, step21002⟩, step21003⟩, step21004⟩, step21005⟩, step21006⟩, True.intro⟩
  decide +kernel

theorem step3649 : Forces 13 101 6 [2,4,0,1,0,5,0,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step9460
  decide +kernel

theorem step21007 : Forces 13 101 8 [2,4,0,1,0,0,5,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step21008 : Forces 13 101 8 [2,4,7,1,0,0,5,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step21009 : Forces 13 101 8 [2,4,0,1,7,0,5,0,0,0,0,3] [] Required := by
  refine priced 9999 [(222,p 0xcb2cb2520e4c831441882c518828c2),(222,p 0xcb2cae520e44831439882c518828c2),(445,p 0xcb2caa4a0e44831439882c518828c2),(222,p 0xcb2caa4a0e44731439882c518828c2),(889,p 0x6554c8420318c),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step21010 : Forces 13 101 8 [2,4,0,1,0,7,5,0,0,0,0,3] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step21011 : Forces 13 101 8 [2,4,0,1,0,0,5,7,0,0,0,3] [] Required := by
  refine priced 9999 [(769,p 0xcb2c98940a49c9a241482c518828c2),(513,p 0x6595494a089a294824418820c2),(256,p 0x64a528318c)] ?_
  decide +kernel

theorem step21012 : Forces 13 101 8 [2,4,0,1,0,0,5,0,7,0,0,3] [] Required := by
  refine priced 9999 [(370,p 0xcb262925ca41c9a239482c518828c2),(371,p 0xcb2629254a41c99e39482c518828c2),(185,p 0xcb2629254a41c99e394824418820c2),(370,p 0xcb262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step21013 : Forces 13 101 8 [2,4,0,1,0,0,5,0,0,7,0,3] [] Required := by
  refine priced 10003 [(1429,p 0xc98b51954941c89e39482c418820c2),(1428,p 0xb5ac4210)] ?_
  decide +kernel

theorem step48100 : Forces 13 101 9 [2,4,0,1,0,0,5,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step48101 : Forces 13 101 9 [2,4,8,1,0,0,5,0,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step48102 : Forces 13 101 9 [2,4,0,1,8,0,5,0,0,0,7,3] [] Required := by
  refine priced 10003 [(220,p 0x32cb2620e4c831441882c518828c2),(110,p 0x32caa520e44831439882c518828c2),(769,p 0x32caa4a0e44831439882c518820c2),(110,p 0x32caa4a0e44731439882c518820c2),(110,p 0x2a4a52)] ?_
  decide +kernel

theorem step48103 : Forces 13 101 9 [2,4,0,1,0,8,5,0,0,0,7,3] [] Required := by
  refine priced 10003 [(556,p 0x32caa4a0e25061e394824418820c2),(1111,p 0x32ba64a0e21061e394824418820c2),(555,p 0xa5284210)] ?_
  decide +kernel

theorem step98357 : Forces 13 101 10 [2,4,0,1,0,0,5,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step98358 : Forces 13 101 10 [2,4,9,1,0,0,5,8,0,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step98359 : Forces 13 101 10 [2,4,0,1,9,0,5,8,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98360 : Forces 13 101 10 [2,4,0,1,0,9,5,8,0,0,7,3] [] Required := by
  refine priced 16 [(1,p 0x1964c4a05a4e252622414834518828c2),(1,p 0xcaa4a5025271a314824418820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step98361 : Forces 13 101 10 [2,4,0,1,0,0,5,8,9,0,7,3] [] Required := by
  refine priced 10001 [(471,p 0x19314918a40b51c9a2414834518828c2),(117,p 0xc98a48b52089e39482c518820c2),(118,p 0x64c52489e39482c418820c2),(235,p 0x64c52489e314824418820c2),(353,p 0x64b52489a314824418820c2)] ?_
  decide +kernel

theorem step251224 : Forces 13 101 12 [2,4,0,1,0,0,5,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251225 : Forces 13 101 12 [2,4,11,1,0,0,5,8,0,9,7,3] [] Required := by
  refine collision 1 4 9 11 16 ?_
  decide +kernel

theorem step251226 : Forces 13 101 12 [2,4,0,1,11,0,5,8,0,9,7,3] [] Required := by
  refine priced 20 [(2,p 0x64c4a0524e44831441882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step251227 : Forces 13 101 12 [2,4,0,1,0,11,5,8,0,9,7,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step251228 : Forces 13 101 12 [2,4,0,1,0,0,5,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164265 : Forces 13 101 11 [2,4,0,1,0,0,5,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step251224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251225⟩, True.intro⟩, step251226⟩, step251227⟩, True.intro⟩, True.intro⟩, step251228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98362 : Forces 13 101 10 [2,4,0,1,0,0,5,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step164265
  decide +kernel

theorem step48104 : Forces 13 101 9 [2,4,0,1,0,0,5,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step98357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98358⟩, True.intro⟩, step98359⟩, step98360⟩, True.intro⟩, True.intro⟩, step98361⟩, step98362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48105 : Forces 13 101 9 [2,4,0,1,0,0,5,0,8,0,7,3] [] Required := by
  refine priced 8 [(1,p 0x32629254a41c99e39482c518820c2)] ?_
  decide +kernel

theorem step98363 : Forces 13 101 10 [2,4,0,1,0,0,5,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step98364 : Forces 13 101 10 [2,4,9,1,0,0,5,0,0,8,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step98365 : Forces 13 101 10 [2,4,0,1,9,0,5,0,0,8,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98366 : Forces 13 101 10 [2,4,0,1,0,9,5,0,0,8,7,3] [] Required := by
  refine priced 10003 [(1429,p 0xcaa4a0e21061e39482c418820c2),(1428,p 0x4210)] ?_
  decide +kernel

theorem step251229 : Forces 13 101 12 [2,4,0,1,0,0,5,9,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251230 : Forces 13 101 12 [2,4,11,1,0,0,5,9,0,8,7,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step251231 : Forces 13 101 12 [2,4,0,1,11,0,5,9,0,8,7,3] [] Required := by
  refine priced 25 [(1,p 0x64c4a0524e4c831441882c518828c2),(2,p 0x64a4a04a4e44731439882c518820c2)] ?_
  decide +kernel

theorem step347857 : Forces 13 101 13 [2,4,0,1,0,11,5,9,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347858 : Forces 13 101 13 [2,4,12,1,0,11,5,9,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step347859 : Forces 13 101 13 [2,4,0,1,12,11,5,9,0,8,7,3] [] Required := by
  refine priced 20 [(1,p 0xc98940b49c4a4c34618828c2),(1,p 0x64a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step347860 : Forces 13 101 13 [2,4,0,1,0,11,5,9,12,8,7,3] [] Required := by
  refine priced 10001 [(714,p 0x2241482c518828c2),(715,p 0x1a294824418818c2)] ?_
  decide +kernel

theorem step251232 : Forces 13 101 12 [2,4,0,1,0,11,5,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step347857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347858⟩, True.intro⟩, step347859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251233 : Forces 13 101 12 [2,4,0,1,0,0,5,9,11,8,7,3] [] Required := by
  refine priced 9999 [(370,p 0x9a641482c518828c2),(247,p 0x9a239482c518828c2),(741,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step164266 : Forces 13 101 11 [2,4,0,1,0,0,5,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step251229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251230⟩, True.intro⟩, step251231⟩, step251232⟩, True.intro⟩, True.intro⟩, step251233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98367 : Forces 13 101 10 [2,4,0,1,0,0,5,9,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step164266
  decide +kernel

theorem step98368 : Forces 13 101 10 [2,4,0,1,0,0,5,0,9,8,7,3] [] Required := by
  refine priced 9 [(1,p 0x5ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step48106 : Forces 13 101 9 [2,4,0,1,0,0,5,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step98363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98364⟩, True.intro⟩, step98365⟩, step98366⟩, True.intro⟩, step98367⟩, step98368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21014 : Forces 13 101 8 [2,4,0,1,0,0,5,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step48100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48101⟩, True.intro⟩, step48102⟩, step48103⟩, True.intro⟩, step48104⟩, step48105⟩, step48106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9461 : Forces 13 101 7 [2,4,0,1,0,0,5,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step21007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21008⟩, True.intro⟩, step21009⟩, step21010⟩, True.intro⟩, step21011⟩, step21012⟩, step21013⟩, step21014⟩, True.intro⟩
  decide +kernel

theorem step3650 : Forces 13 101 6 [2,4,0,1,0,0,5,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step9461
  decide +kernel

theorem step3651 : Forces 13 101 6 [2,4,0,1,0,0,0,5,0,0,0,3] [] Required := by
  refine priced 10001 [(625,p 0x1965931282a9a2414834518828c2),(312,p 0x1965729282689a314824418820c2),(157,p 0x1965729282289a314824418820c2),(156,p 0x1965525282289a314824418820c2),(313,p 0x64a52839ce),(1406,p 0x5ad6)] ?_
  decide +kernel

theorem step3652 : Forces 13 101 6 [2,4,0,1,0,0,0,0,5,0,0,3] [] Required := by
  refine priced 9997 [(196,p 0x1964c524caa99e394834518828c2),(392,p 0x1964c524ca699e394834518828c2),(196,p 0x1964c524ca699e39482c418820c2),(392,p 0x1964c524aa699e39482c418820c2),(393,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step21015 : Forces 13 101 8 [2,4,0,1,0,0,0,0,0,5,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step21016 : Forces 13 101 8 [2,4,7,1,0,0,0,0,0,5,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step21017 : Forces 13 101 8 [2,4,0,1,7,0,0,0,0,5,0,3] [] Required := by
  refine priced 10002 [(556,p 0xc98b51965544831439882c518828c2),(555,p 0xc98b51955344831439882c518828c2),(556,p 0x64c5a89a279a318a)] ?_
  decide +kernel

theorem step21018 : Forces 13 101 8 [2,4,0,1,0,7,0,0,0,5,0,3] [] Required := by
  refine priced 10002 [(354,p 0xc98b51965524e622414834618828c2),(133,p 0xc98b51955320e61e394824418820c2),(221,p 0xc98b51955120e61e394824418820c2),(619,p 0xc98b51955120e61e314824418820c2),(45,p 0xc98b5154d120e61a314824418820c2),(575,p 0x316b2239ce)] ?_
  decide +kernel

theorem step21019 : Forces 13 101 8 [2,4,0,1,0,0,7,0,0,5,0,3] [] Required := by
  refine priced 10003 [(1429,p 0xc98b51954941c89e39482c418820c2),(1428,p 0xb5ac4210)] ?_
  decide +kernel

theorem step21020 : Forces 13 101 8 [2,4,0,1,0,0,0,7,0,5,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a9a2414834518828c2),(1,p 0xc98b51729282289a314824418820c2),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step21021 : Forces 13 101 8 [2,4,0,1,0,0,0,0,7,5,0,3] [] Required := by
  refine priced 10002 [(476,p 0xc98b50c5a4caa89e39482c518828c2),(238,p 0xc98b50c5a4caa89e394824418820c2),(715,p 0xc98b50c5a4aa679e394824418820c2)] ?_
  decide +kernel

theorem step48107 : Forces 13 101 9 [2,4,0,1,0,0,0,0,0,5,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step48108 : Forces 13 101 9 [2,4,8,1,0,0,0,0,0,5,7,3] [] Required := by
  refine collision 0 4 9 12 15 ?_
  decide +kernel

theorem step48109 : Forces 13 101 9 [2,4,0,1,8,0,0,0,0,5,7,3] [] Required := by
  refine priced 9 [(1,p 0x195d344731439882c518828c2),(1,p 0x9a279a318a),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step98369 : Forces 13 101 10 [2,4,0,1,0,8,0,0,0,5,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98370 : Forces 13 101 10 [2,4,9,1,0,8,0,0,0,5,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step98371 : Forces 13 101 10 [2,4,0,1,9,8,0,0,0,5,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98372 : Forces 13 101 10 [2,4,0,1,0,8,9,0,0,5,7,3] [] Required := by
  refine priced 10003 [(1429,p 0xcaa4a0e21061e39482c418820c2),(1428,p 0x4210)] ?_
  decide +kernel

theorem step251234 : Forces 13 101 12 [2,4,0,1,0,8,0,9,0,5,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251235 : Forces 13 101 12 [2,4,11,1,0,8,0,9,0,5,7,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251236 : Forces 13 101 12 [2,4,0,1,11,8,0,9,0,5,7,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403224 : Forces 13 101 14 [2,4,0,1,0,8,11,9,0,5,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403225 : Forces 13 101 14 [2,4,13,1,0,8,11,9,0,5,7,3] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step403226 : Forces 13 101 14 [2,4,0,1,13,8,11,9,0,5,7,3] [] Required := by
  refine priced 17 [(1,p 0xc98940a49c4a4c34518828c2),(1,p 0x3252502c418820c2)] ?_
  decide +kernel

theorem step403227 : Forces 13 101 14 [2,4,0,1,0,8,11,9,13,5,7,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step347861 : Forces 13 101 13 [2,4,0,1,0,8,11,9,0,5,7,3] [] Required := by
  refine splitGap ?_ step403224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403225⟩, True.intro⟩, step403226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251237 : Forces 13 101 12 [2,4,0,1,0,8,11,9,0,5,7,3] [] Required := by
  refine advance 9 11 ?_ step347861
  decide +kernel

theorem step251238 : Forces 13 101 12 [2,4,0,1,0,8,0,9,11,5,7,3] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164267 : Forces 13 101 11 [2,4,0,1,0,8,0,9,0,5,7,3] [] Required := by
  refine splitGap ?_ step251234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251235⟩, True.intro⟩, step251236⟩, True.intro⟩, step251237⟩, True.intro⟩, step251238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98373 : Forces 13 101 10 [2,4,0,1,0,8,0,9,0,5,7,3] [] Required := by
  refine advance 10 12 ?_ step164267
  decide +kernel

theorem step98374 : Forces 13 101 10 [2,4,0,1,0,8,0,0,9,5,7,3] [] Required := by
  refine priced 5001 [(135,p 0x65524e62239482c418820c2),(676,p 0x55120e61e314824418820c2),(135,p 0x44f1ce61a3148)] ?_
  decide +kernel

theorem step48110 : Forces 13 101 9 [2,4,0,1,0,8,0,0,0,5,7,3] [] Required := by
  refine splitGap ?_ step98369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98370⟩, True.intro⟩, step98371⟩, True.intro⟩, step98372⟩, step98373⟩, step98374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98375 : Forces 13 101 10 [2,4,0,1,0,0,8,0,0,5,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step98376 : Forces 13 101 10 [2,4,9,1,0,0,8,0,0,5,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step98377 : Forces 13 101 10 [2,4,0,1,9,0,8,0,0,5,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98378 : Forces 13 101 10 [2,4,0,1,0,9,8,0,0,5,7,3] [] Required := by
  refine priced 10003 [(1429,p 0xcaa4a0e21061e39482c418820c2),(1428,p 0x4210)] ?_
  decide +kernel

theorem step251239 : Forces 13 101 12 [2,4,0,1,0,0,8,9,0,5,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251240 : Forces 13 101 12 [2,4,11,1,0,0,8,9,0,5,7,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251241 : Forces 13 101 12 [2,4,0,1,11,0,8,9,0,5,7,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403228 : Forces 13 101 14 [2,4,0,1,0,11,8,9,0,5,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403229 : Forces 13 101 14 [2,4,13,1,0,11,8,9,0,5,7,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step449183 : Forces 13 101 17 [2,4,0,1,13,11,8,9,0,5,7,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449184 : Forces 13 101 17 [2,4,16,1,13,11,8,9,0,5,7,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step449185 : Forces 13 101 17 [2,4,0,1,13,11,8,9,16,5,7,3] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step444379 : Forces 13 101 16 [2,4,0,1,13,11,8,9,0,5,7,3] [] Required := by
  refine splitGap ?_ step449183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431776 : Forces 13 101 15 [2,4,0,1,13,11,8,9,0,5,7,3] [] Required := by
  refine advance 9 12 ?_ step444379
  decide +kernel

theorem step403230 : Forces 13 101 14 [2,4,0,1,13,11,8,9,0,5,7,3] [] Required := by
  refine advance 3 5 ?_ step431776
  decide +kernel

theorem step403231 : Forces 13 101 14 [2,4,0,1,0,11,8,9,13,5,7,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step347862 : Forces 13 101 13 [2,4,0,1,0,11,8,9,0,5,7,3] [] Required := by
  refine splitGap ?_ step403228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403229⟩, True.intro⟩, step403230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251242 : Forces 13 101 12 [2,4,0,1,0,11,8,9,0,5,7,3] [] Required := by
  refine advance 9 11 ?_ step347862
  decide +kernel

theorem step251243 : Forces 13 101 12 [2,4,0,1,0,0,8,9,11,5,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step164268 : Forces 13 101 11 [2,4,0,1,0,0,8,9,0,5,7,3] [] Required := by
  refine splitGap ?_ step251239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251240⟩, True.intro⟩, step251241⟩, step251242⟩, True.intro⟩, True.intro⟩, step251243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98379 : Forces 13 101 10 [2,4,0,1,0,0,8,9,0,5,7,3] [] Required := by
  refine advance 10 12 ?_ step164268
  decide +kernel

theorem step98380 : Forces 13 101 10 [2,4,0,1,0,0,8,0,9,5,7,3] [] Required := by
  refine priced 9 [(1,p 0x5ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step48111 : Forces 13 101 9 [2,4,0,1,0,0,8,0,0,5,7,3] [] Required := by
  refine splitGap ?_ step98375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98376⟩, True.intro⟩, step98377⟩, step98378⟩, True.intro⟩, step98379⟩, step98380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98381 : Forces 13 101 10 [2,4,0,1,0,0,0,8,0,5,7,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step98382 : Forces 13 101 10 [2,4,9,1,0,0,0,8,0,5,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step98383 : Forces 13 101 10 [2,4,0,1,9,0,0,8,0,5,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step251244 : Forces 13 101 12 [2,4,0,1,0,9,0,8,0,5,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251245 : Forces 13 101 12 [2,4,11,1,0,9,0,8,0,5,7,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251246 : Forces 13 101 12 [2,4,0,1,11,9,0,8,0,5,7,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403232 : Forces 13 101 14 [2,4,0,1,0,9,11,8,0,5,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403233 : Forces 13 101 14 [2,4,13,1,0,9,11,8,0,5,7,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step403234 : Forces 13 101 14 [2,4,0,1,13,9,11,8,0,5,7,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e34518828c2)] ?_
  decide +kernel

theorem step403235 : Forces 13 101 14 [2,4,0,1,0,9,11,8,13,5,7,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step347863 : Forces 13 101 13 [2,4,0,1,0,9,11,8,0,5,7,3] [] Required := by
  refine splitGap ?_ step403232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403233⟩, True.intro⟩, step403234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251247 : Forces 13 101 12 [2,4,0,1,0,9,11,8,0,5,7,3] [] Required := by
  refine advance 9 11 ?_ step347863
  decide +kernel

theorem step251248 : Forces 13 101 12 [2,4,0,1,0,9,0,8,11,5,7,3] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164269 : Forces 13 101 11 [2,4,0,1,0,9,0,8,0,5,7,3] [] Required := by
  refine splitGap ?_ step251244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251245⟩, True.intro⟩, step251246⟩, True.intro⟩, step251247⟩, True.intro⟩, step251248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98384 : Forces 13 101 10 [2,4,0,1,0,9,0,8,0,5,7,3] [] Required := by
  refine advance 10 12 ?_ step164269
  decide +kernel

theorem step251249 : Forces 13 101 12 [2,4,0,1,0,0,9,8,0,5,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251250 : Forces 13 101 12 [2,4,11,1,0,0,9,8,0,5,7,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step251251 : Forces 13 101 12 [2,4,0,1,11,0,9,8,0,5,7,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403236 : Forces 13 101 14 [2,4,0,1,0,11,9,8,0,5,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403237 : Forces 13 101 14 [2,4,13,1,0,11,9,8,0,5,7,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step403238 : Forces 13 101 14 [2,4,0,1,13,11,9,8,0,5,7,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e34518828c2)] ?_
  decide +kernel

theorem step403239 : Forces 13 101 14 [2,4,0,1,0,11,9,8,13,5,7,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step347864 : Forces 13 101 13 [2,4,0,1,0,11,9,8,0,5,7,3] [] Required := by
  refine splitGap ?_ step403236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403237⟩, True.intro⟩, step403238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251252 : Forces 13 101 12 [2,4,0,1,0,11,9,8,0,5,7,3] [] Required := by
  refine advance 9 11 ?_ step347864
  decide +kernel

theorem step251253 : Forces 13 101 12 [2,4,0,1,0,0,9,8,11,5,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step164270 : Forces 13 101 11 [2,4,0,1,0,0,9,8,0,5,7,3] [] Required := by
  refine splitGap ?_ step251249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251250⟩, True.intro⟩, step251251⟩, step251252⟩, True.intro⟩, True.intro⟩, step251253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98385 : Forces 13 101 10 [2,4,0,1,0,0,9,8,0,5,7,3] [] Required := by
  refine advance 10 12 ?_ step164270
  decide +kernel

theorem step98386 : Forces 13 101 10 [2,4,0,1,0,0,0,8,9,5,7,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step48112 : Forces 13 101 9 [2,4,0,1,0,0,0,8,0,5,7,3] [] Required := by
  refine splitGap ?_ step98381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98382⟩, True.intro⟩, step98383⟩, step98384⟩, step98385⟩, True.intro⟩, step98386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48113 : Forces 13 101 9 [2,4,0,1,0,0,0,0,8,5,7,3] [] Required := by
  refine priced 10002 [(714,p 0xba689e31482c518820c2),(715,p 0x9a689e314824418820c2),(1428,p 0x2279a294a)] ?_
  decide +kernel

theorem step21022 : Forces 13 101 8 [2,4,0,1,0,0,0,0,0,5,7,3] [] Required := by
  refine splitGap ?_ step48107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48108⟩, True.intro⟩, step48109⟩, step48110⟩, step48111⟩, step48112⟩, step48113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9462 : Forces 13 101 7 [2,4,0,1,0,0,0,0,0,5,0,3] [] Required := by
  refine splitGap ?_ step21015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21016⟩, True.intro⟩, step21017⟩, step21018⟩, step21019⟩, step21020⟩, step21021⟩, True.intro⟩, step21022⟩, True.intro⟩
  decide +kernel

theorem step3653 : Forces 13 101 6 [2,4,0,1,0,0,0,0,0,5,0,3] [] Required := by
  refine advance 0 2 ?_ step9462
  decide +kernel

theorem step21023 : Forces 13 101 8 [2,4,0,1,0,0,0,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step21024 : Forces 13 101 8 [2,4,7,1,0,0,0,0,0,0,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step21025 : Forces 13 101 8 [2,4,0,1,7,0,0,0,0,0,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

end Pure13L101
