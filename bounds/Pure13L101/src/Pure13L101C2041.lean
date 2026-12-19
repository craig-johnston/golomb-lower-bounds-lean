import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20641 : Forces 13 101 8 [4,1,0,6,0,3,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step20642 : Forces 13 101 8 [4,1,7,6,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step20643 : Forces 13 101 8 [4,1,0,6,7,3,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(41,p 0xcb2cb2a94730939441c834618830c2),(203,p 0xcb2cb2a92730839441c834618830c2),(203,p 0xcb2cb2a92730839439c834618830c2),(203,p 0xcb2caa990730839439c834618830c2),(244,p 0xcb2caa990730739439c82c518828c2),(1870,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step20644 : Forces 13 101 8 [4,1,0,6,0,3,7,0,0,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step47374 : Forces 13 101 9 [4,1,0,6,0,3,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47375 : Forces 13 101 9 [4,1,8,6,0,3,0,7,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step47376 : Forces 13 101 9 [4,1,0,6,8,3,0,7,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step47377 : Forces 13 101 9 [4,1,0,6,0,3,8,7,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x65964a4a04a4e252622394824418820c2),(834,p 0x32caa4a5025271e314824418820c2),(833,p 0x325294)] ?_
  decide +kernel

theorem step47378 : Forces 13 101 9 [4,1,0,6,0,3,0,7,8,0,0,2] [] Required := by
  refine priced 10000 [(133,p 0x659314918a41524e622394834618830c2),(667,p 0x659314918a41524e62239482c518828c2),(400,p 0x659294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step47379 : Forces 13 101 9 [4,1,0,6,0,3,0,7,0,8,0,2] [] Required := by
  refine priced 9999 [(519,p 0x64c5a8c98941528e622414834618828c2),(260,p 0x64c5a8c94941324e61e314824418820c2),(130,p 0x64c5a8a94941120e61e314824418820c2),(195,p 0x64c5a8a94941120e61a314824418820c2),(130,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step97263 : Forces 13 101 10 [4,1,0,6,0,3,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97264 : Forces 13 101 10 [4,1,9,6,0,3,0,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97265 : Forces 13 101 10 [4,1,0,6,9,3,0,7,0,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0a92730839441c834618828c2),(1,p 0x1964c4a0990730839439c82c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step97266 : Forces 13 101 10 [4,1,0,6,0,3,9,7,0,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x1964a4a04a4e252622394824418820c2),(834,p 0xcaa4a5025271e314824418820c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step97267 : Forces 13 101 10 [4,1,0,6,0,3,0,7,9,0,8,2] [] Required := by
  refine priced 102 [(3,p 0x19314918a41528e622414834618830c2),(2,p 0x19314918a41524e622394834618830c2),(6,p 0x19314914a41324e61e314824418820c2),(1,p 0x19314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step249715 : Forces 13 101 12 [4,1,0,6,0,3,0,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249716 : Forces 13 101 12 [4,1,11,6,0,3,0,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step249717 : Forces 13 101 12 [4,1,0,6,11,3,0,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step346750 : Forces 13 101 13 [4,1,0,6,0,3,11,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346751 : Forces 13 101 13 [4,1,12,6,0,3,11,7,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step346752 : Forces 13 101 13 [4,1,0,6,12,3,11,7,0,9,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step346753 : Forces 13 101 13 [4,1,0,6,0,3,11,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step249718 : Forces 13 101 12 [4,1,0,6,0,3,11,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step346750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346751⟩, True.intro⟩, step346752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249719 : Forces 13 101 12 [4,1,0,6,0,3,0,7,11,9,8,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163086 : Forces 13 101 11 [4,1,0,6,0,3,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step249715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249716⟩, True.intro⟩, step249717⟩, True.intro⟩, step249718⟩, True.intro⟩, step249719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97268 : Forces 13 101 10 [4,1,0,6,0,3,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step163086
  decide +kernel

theorem step47380 : Forces 13 101 9 [4,1,0,6,0,3,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step97263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97264⟩, True.intro⟩, step97265⟩, True.intro⟩, step97266⟩, True.intro⟩, step97267⟩, step97268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20645 : Forces 13 101 8 [4,1,0,6,0,3,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step47374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47375⟩, True.intro⟩, step47376⟩, True.intro⟩, step47377⟩, True.intro⟩, step47378⟩, step47379⟩, step47380⟩, True.intro⟩
  decide +kernel

theorem step20646 : Forces 13 101 8 [4,1,0,6,0,3,0,0,7,0,0,2] [] Required := by
  refine priced 10002 [(417,p 0xcb2629265524e622394834618830c2),(416,p 0xcb2629255324e61e394824418820c2),(417,p 0xcb2629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step47381 : Forces 13 101 9 [4,1,0,6,0,3,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47382 : Forces 13 101 9 [4,1,8,6,0,3,0,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step47383 : Forces 13 101 9 [4,1,0,6,8,3,0,0,0,7,0,2] [] Required := by
  refine priced 10003 [(556,p 0x64c5a8cb2a92730839441c834618830c2),(370,p 0x64c5a8caa990730839439c82c518828c2),(185,p 0x19316a2a89e39cc),(370,p 0x64c5a8aa239ce),(186,p 0x64c5a89a239ce)] ?_
  decide +kernel

theorem step47384 : Forces 13 101 9 [4,1,0,6,0,3,8,0,0,7,0,2] [] Required := by
  refine priced 10000 [(678,p 0x64c5a8caa4a0e250622394824418820c2),(169,p 0x64c5a8ca64a0e21061e394824418820c2),(339,p 0x64c5a8ca64a0e21061e314824418820c2),(339,p 0x64c5a8aa6420e21061e314824418820c2),(170,p 0x64c5a8aa6420e21061e314824418818c2)] ?_
  decide +kernel

theorem step47385 : Forces 13 101 9 [4,1,0,6,0,3,0,8,0,7,0,2] [] Required := by
  refine priced 10005 [(143,p 0x64c5a8c98941528e622414834618830c2),(286,p 0x64c5a8c98941528e622414834618828c2),(571,p 0x64c5a8c94941320e61e314824418820c2),(286,p 0x64c5a8a92941120e61e314824418820c2)] ?_
  decide +kernel

theorem step47386 : Forces 13 101 9 [4,1,0,6,0,3,0,0,8,7,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step97269 : Forces 13 101 10 [4,1,0,6,0,3,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97270 : Forces 13 101 10 [4,1,9,6,0,3,0,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97271 : Forces 13 101 10 [4,1,0,6,9,3,0,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step97272 : Forces 13 101 10 [4,1,0,6,0,3,9,0,0,7,8,2] [] Required := by
  refine priced 10001 [(1176,p 0xcaa4a0e21061e394824418820c2),(589,p 0xaa6420e21061e314824418818c2),(588,p 0x4210)] ?_
  decide +kernel

theorem step249720 : Forces 13 101 12 [4,1,0,6,0,3,0,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249721 : Forces 13 101 12 [4,1,11,6,0,3,0,9,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step249722 : Forces 13 101 12 [4,1,0,6,11,3,0,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step346754 : Forces 13 101 13 [4,1,0,6,0,3,11,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346755 : Forces 13 101 13 [4,1,12,6,0,3,11,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346756 : Forces 13 101 13 [4,1,0,6,12,3,11,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step346757 : Forces 13 101 13 [4,1,0,6,0,3,11,9,12,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step249723 : Forces 13 101 12 [4,1,0,6,0,3,11,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step346754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346755⟩, True.intro⟩, step346756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249724 : Forces 13 101 12 [4,1,0,6,0,3,0,9,11,7,8,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163087 : Forces 13 101 11 [4,1,0,6,0,3,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step249720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249721⟩, True.intro⟩, step249722⟩, True.intro⟩, step249723⟩, True.intro⟩, step249724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97273 : Forces 13 101 10 [4,1,0,6,0,3,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step163087
  decide +kernel

theorem step97274 : Forces 13 101 10 [4,1,0,6,0,3,0,0,9,7,8,2] [] Required := by
  refine priced 5001 [(135,p 0x65524e62239482c418820c2),(676,p 0x55120e61e314824418820c2),(135,p 0x44f1ce61a3148)] ?_
  decide +kernel

theorem step47387 : Forces 13 101 9 [4,1,0,6,0,3,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step97269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97270⟩, True.intro⟩, step97271⟩, True.intro⟩, step97272⟩, step97273⟩, step97274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20647 : Forces 13 101 8 [4,1,0,6,0,3,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step47381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47382⟩, True.intro⟩, step47383⟩, True.intro⟩, step47384⟩, step47385⟩, step47386⟩, True.intro⟩, step47387⟩, True.intro⟩
  decide +kernel

theorem step47388 : Forces 13 101 9 [4,1,0,6,0,3,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47389 : Forces 13 101 9 [4,1,8,6,0,3,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47390 : Forces 13 101 9 [4,1,0,6,8,3,0,0,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x32cb2a92730839441c834618830c2),(1,p 0x32caa890730739439c82c518820c2),(3,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step47391 : Forces 13 101 9 [4,1,0,6,0,3,8,0,0,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x32caa4a0e25061e394824418820c2),(1,p 0x32aa6420e21061e314824418818c2)] ?_
  decide +kernel

theorem step163088 : Forces 13 101 11 [4,1,0,6,0,3,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163089 : Forces 13 101 11 [4,1,10,6,0,3,0,8,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step163090 : Forces 13 101 11 [4,1,0,6,10,3,0,8,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step249725 : Forces 13 101 12 [4,1,0,6,0,3,10,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249726 : Forces 13 101 12 [4,1,11,6,0,3,10,8,0,0,7,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step249727 : Forces 13 101 12 [4,1,0,6,11,3,10,8,0,0,7,2] [] Required := by
  refine priced 10005 [(556,p 0x65931281493894984a4a34618830c2),(1111,p 0xca64a501c318818c2),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step249728 : Forces 13 101 12 [4,1,0,6,0,3,10,8,11,0,7,2] [] Required := by
  refine priced 10002 [(556,p 0x326292294822394824418820c2),(555,p 0x32629229481e394824418820c2),(556,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step249729 : Forces 13 101 12 [4,1,0,6,0,3,10,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step163091 : Forces 13 101 11 [4,1,0,6,0,3,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step249725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249726⟩, True.intro⟩, step249727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249728⟩, step249729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249730 : Forces 13 101 12 [4,1,0,6,0,3,0,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249731 : Forces 13 101 12 [4,1,11,6,0,3,0,8,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step249732 : Forces 13 101 12 [4,1,0,6,11,3,0,8,10,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step249733 : Forces 13 101 12 [4,1,0,6,0,3,11,8,10,0,7,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c520528e294626414834618830c2),(778,p 0x32629229481e314824418820c2),(222,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step249734 : Forces 13 101 12 [4,1,0,6,0,3,0,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step163092 : Forces 13 101 11 [4,1,0,6,0,3,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step249730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249731⟩, True.intro⟩, step249732⟩, True.intro⟩, step249733⟩, True.intro⟩, True.intro⟩, step249734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249735 : Forces 13 101 12 [4,1,0,6,0,3,0,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249736 : Forces 13 101 12 [4,1,11,6,0,3,0,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step249737 : Forces 13 101 12 [4,1,0,6,11,3,0,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step249738 : Forces 13 101 12 [4,1,0,6,0,3,11,8,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step249739 : Forces 13 101 12 [4,1,0,6,0,3,0,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step163093 : Forces 13 101 11 [4,1,0,6,0,3,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step249735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249736⟩, True.intro⟩, step249737⟩, True.intro⟩, step249738⟩, True.intro⟩, step249739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97275 : Forces 13 101 10 [4,1,0,6,0,3,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step163088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163089⟩, True.intro⟩, step163090⟩, True.intro⟩, step163091⟩, True.intro⟩, step163092⟩, step163093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47392 : Forces 13 101 9 [4,1,0,6,0,3,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97275
  decide +kernel

theorem step163094 : Forces 13 101 11 [4,1,0,6,0,3,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163095 : Forces 13 101 11 [4,1,10,6,0,3,0,0,8,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x1931492a990730f18a40a51852882942),(1,p 0x3252924d11ce61a2948),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step163096 : Forces 13 101 11 [4,1,0,6,10,3,0,0,8,0,7,2] [] Required := by
  refine priced 9999 [(556,p 0x19314932a92730939441c834618830c2),(277,p 0x19314932992730839439c834618830c2),(834,p 0xa52839ce),(1111,p 0x5294)] ?_
  decide +kernel

theorem step163097 : Forces 13 101 11 [4,1,0,6,0,3,10,0,8,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step163098 : Forces 13 101 11 [4,1,0,6,0,3,0,10,8,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x19314918a41524e622394834618828c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step163099 : Forces 13 101 11 [4,1,0,6,0,3,0,0,8,10,7,2] [] Required := by
  refine priced 10002 [(238,p 0x65728e626414834618830c2),(238,p 0x55324e61e394824418820c2),(953,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step97276 : Forces 13 101 10 [4,1,0,6,0,3,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step163094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163095⟩, True.intro⟩, step163096⟩, True.intro⟩, step163097⟩, step163098⟩, True.intro⟩, step163099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47393 : Forces 13 101 9 [4,1,0,6,0,3,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97276
  decide +kernel

theorem step163100 : Forces 13 101 11 [4,1,0,6,0,3,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163101 : Forces 13 101 11 [4,1,10,6,0,3,0,0,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step163102 : Forces 13 101 11 [4,1,0,6,10,3,0,0,0,8,7,2] [] Required := by
  refine priced 10002 [(667,p 0xcb2a92730839441c834618830c2),(333,p 0xcaa890730739439c824418820c2),(333,p 0x2a89e39cc)] ?_
  decide +kernel

theorem step163103 : Forces 13 101 11 [4,1,0,6,0,3,10,0,0,8,7,2] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e21061e394824418820c2),(834,p 0xca6420e21061e394824418820c2)] ?_
  decide +kernel

theorem step249740 : Forces 13 101 12 [4,1,0,6,0,3,0,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249741 : Forces 13 101 12 [4,1,11,6,0,3,0,10,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step249742 : Forces 13 101 12 [4,1,0,6,11,3,0,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step346758 : Forces 13 101 13 [4,1,0,6,0,3,11,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346759 : Forces 13 101 13 [4,1,12,6,0,3,11,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346760 : Forces 13 101 13 [4,1,0,6,12,3,11,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step346761 : Forces 13 101 13 [4,1,0,6,0,3,11,10,12,8,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step249743 : Forces 13 101 12 [4,1,0,6,0,3,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step346758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346759⟩, True.intro⟩, step346760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249744 : Forces 13 101 12 [4,1,0,6,0,3,0,10,11,8,7,2] [] Required := by
  refine priced 5 [(1,p 0x1120e61e314824418818c2)] ?_
  decide +kernel

theorem step163104 : Forces 13 101 11 [4,1,0,6,0,3,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step249740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249741⟩, True.intro⟩, step249742⟩, True.intro⟩, step249743⟩, True.intro⟩, step249744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163105 : Forces 13 101 11 [4,1,0,6,0,3,0,0,10,8,7,2] [] Required := by
  refine priced 10002 [(238,p 0x65728e626414834618830c2),(238,p 0x55324e61e394824418820c2),(953,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step97277 : Forces 13 101 10 [4,1,0,6,0,3,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step163100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163101⟩, True.intro⟩, step163102⟩, True.intro⟩, step163103⟩, step163104⟩, step163105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47394 : Forces 13 101 9 [4,1,0,6,0,3,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97277
  decide +kernel

theorem step20648 : Forces 13 101 8 [4,1,0,6,0,3,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step47388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47389⟩, True.intro⟩, step47390⟩, True.intro⟩, step47391⟩, step47392⟩, step47393⟩, step47394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9240 : Forces 13 101 7 [4,1,0,6,0,3,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step20641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20642⟩, True.intro⟩, step20643⟩, True.intro⟩, step20644⟩, step20645⟩, step20646⟩, step20647⟩, step20648⟩, True.intro⟩
  decide +kernel

theorem step20649 : Forces 13 101 8 [4,1,0,0,6,3,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step20650 : Forces 13 101 8 [4,1,7,0,6,3,0,0,0,0,0,2] [] Required := by
  refine priced 10004 [(487,p 0xcb2caea92730939478c41862083102),(225,p 0xcb2cae990730839468c41862082902),(599,p 0x6595534473982908),(75,p 0x32baa89e39cc),(224,p 0x32ba689e39cc),(375,p 0xcae9a239ce),(300,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step20651 : Forces 13 101 8 [4,1,0,7,6,3,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(41,p 0xcb2cb2a94730939441c834618830c2),(203,p 0xcb2cb2a92730839441c834618830c2),(203,p 0xcb2cb2a92730839439c834618830c2),(203,p 0xcb2caa990730839439c834618830c2),(244,p 0xcb2caa990730739439c82c518828c2),(1870,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step20652 : Forces 13 101 8 [4,1,0,0,6,3,7,0,0,0,0,2] [] Required := by
  refine priced 10003 [(521,p 0xcb2cb2620e29061482913c718838c2),(104,p 0x32cae890838b1c318818c2),(312,p 0x32caa890838b1c318818c2),(1,p 0x32baa89083891c318818c2),(312,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step20653 : Forces 13 101 8 [4,1,0,0,6,3,0,7,0,0,0,2] [] Required := by
  refine priced 10000 [(645,p 0xcb2c98941528e612729134618830c2),(323,p 0xcb2a92941120e60e728d1c318818c2),(645,p 0x65525290e18c4),(968,p 0x325294)] ?_
  decide +kernel

theorem step20654 : Forces 13 101 8 [4,1,0,0,6,3,0,0,7,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0xcb2629265524e612728f34618830c2),(666,p 0xcb25a924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step20655 : Forces 13 101 8 [4,1,0,0,6,3,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(263,p 0xc98b51965524e610728f34618830c2),(263,p 0xc98b51965524e610728f34618828c2),(88,p 0xc98b5195511ce60e728d1c318818c2),(702,p 0xc98b5154d11ce60e728d1c318818c2),(526,p 0x64c5a8aa688e730b1c318818c2),(176,p 0xc5ac4210)] ?_
  decide +kernel

theorem step20656 : Forces 13 101 8 [4,1,0,0,6,3,0,0,0,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step9241 : Forces 13 101 7 [4,1,0,0,6,3,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step20649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20650⟩, step20651⟩, True.intro⟩, True.intro⟩, step20652⟩, step20653⟩, step20654⟩, step20655⟩, step20656⟩, True.intro⟩
  decide +kernel

theorem step20657 : Forces 13 101 8 [4,1,0,0,0,3,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step20658 : Forces 13 101 8 [4,1,7,0,0,3,6,0,0,0,0,2] [] Required := by
  refine priced 10003 [(67,p 0xcb2cb2520e29062678e41872083902),(600,p 0xcb2ca64a0e21061e68841842082102),(1066,p 0xcb2aa64a0e21061e58841842082102),(800,p 0x6554c8420314a)] ?_
  decide +kernel

theorem step20659 : Forces 13 101 8 [4,1,0,7,0,3,6,0,0,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step20660 : Forces 13 101 8 [4,1,0,0,7,3,6,0,0,0,0,2] [] Required := by
  refine priced 10003 [(521,p 0xcb2cb2620e29061482913c718838c2),(104,p 0x32cae890838b1c318818c2),(312,p 0x32caa890838b1c318818c2),(1,p 0x32baa89083891c318818c2),(312,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step20661 : Forces 13 101 8 [4,1,0,0,0,3,6,7,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step20662 : Forces 13 101 8 [4,1,0,0,0,3,6,0,7,0,0,2] [] Required := by
  refine priced 10006 [(49,p 0xcb2629264c41c620c5513c718838c2),(291,p 0xcb262924c941c4a0c44f24418820c2),(388,p 0xcb262924c941c4a0c44d24418820c2),(486,p 0xcb262924c941c420c3cd24418820c2),(339,p 0xcb262924c941c420c3cd24418818c2),(195,p 0x64a52842103c91c318818c2)] ?_
  decide +kernel

theorem step20663 : Forces 13 101 8 [4,1,0,0,0,3,6,0,0,7,0,2] [] Required := by
  refine priced 10006 [(56,p 0xc98b51964c41c620c5513c718838c2),(666,p 0xc98b51954941c420c44f24418820c2),(445,p 0xc98b5194c941c420c3cd24418820c2),(222,p 0xc98b5174c841c420c3cd24418820c2),(167,p 0xc98b51544841c420c3c91c318818c2),(222,p 0xc98b51544841c420c3491c318818c2)] ?_
  decide +kernel

theorem step20664 : Forces 13 101 8 [4,1,0,0,0,3,6,0,0,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step9242 : Forces 13 101 7 [4,1,0,0,0,3,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step20657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20658⟩, step20659⟩, step20660⟩, True.intro⟩, True.intro⟩, step20661⟩, step20662⟩, step20663⟩, step20664⟩, True.intro⟩
  decide +kernel

end Pure13L101
