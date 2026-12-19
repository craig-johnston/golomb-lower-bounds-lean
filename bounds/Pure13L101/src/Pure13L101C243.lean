import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11442 : Forces 13 101 8 [1,5,0,2,0,4,0,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step11443 : Forces 13 101 8 [1,5,7,2,0,4,0,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step11444 : Forces 13 101 8 [1,5,0,2,7,4,0,0,0,0,0,3] [] Required := by
  refine priced 9997 [(833,p 0xcb2cb2a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step11445 : Forces 13 101 8 [1,5,0,2,0,4,7,0,0,0,0,3] [] Required := by
  refine priced 10002 [(1000,p 0xcb2caa4a0e25061e394824418820c2),(667,p 0xcb2aa6420e21061e394824418820c2),(333,p 0x64a5284210)] ?_
  decide +kernel

theorem step25347 : Forces 13 101 9 [1,5,0,2,0,4,0,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25348 : Forces 13 101 9 [1,5,8,2,0,4,0,7,0,0,0,3] [] Required := by
  refine priced 10003 [(198,p 0x65964c4a0c96731120a41051862883142),(39,p 0x65964c4a0b92730f1ca40e51852882942),(237,p 0x65964b4a0a90730f18a40c51852882942),(40,p 0x196592d282641cc3c62903146),(277,p 0x1965925282641cc3c62902946),(39,p 0x1965925282641cc3462902946),(296,p 0x1965525282241cc3452902946),(317,p 0xcb2a92941120e61a2948)] ?_
  decide +kernel

theorem step25349 : Forces 13 101 9 [1,5,0,2,8,4,0,7,0,0,0,3] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step25350 : Forces 13 101 9 [1,5,0,2,0,4,8,7,0,0,0,3] [] Required := by
  refine priced 10000 [(217,p 0x65964c4a05a4e292622414834618830c2),(218,p 0x65964c4a05a4e292622414834518828c2),(869,p 0x32caa525025271e314824418820c2),(435,p 0x2e5294)] ?_
  decide +kernel

theorem step25351 : Forces 13 101 9 [1,5,0,2,0,4,0,7,8,0,0,3] [] Required := by
  refine priced 10004 [(556,p 0x659314918a41528e622414834618830c2),(555,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step25352 : Forces 13 101 9 [1,5,0,2,0,4,0,7,0,8,0,3] [] Required := by
  refine priced 42 [(2,p 0x64c5a8c98941728e622414834618830c2),(1,p 0x64c5a8c94941324e61e394824418820c2),(2,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step56100 : Forces 13 101 10 [1,5,0,2,0,4,0,7,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56101 : Forces 13 101 10 [1,5,9,2,0,4,0,7,0,0,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56102 : Forces 13 101 10 [1,5,0,2,9,4,0,7,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step108015 : Forces 13 101 11 [1,5,0,2,0,4,9,7,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step108016 : Forces 13 101 11 [1,5,10,2,0,4,9,7,0,0,8,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step108017 : Forces 13 101 11 [1,5,0,2,10,4,9,7,0,0,8,3] [] Required := by
  refine collision 3 6 6 8 16 ?_
  decide +kernel

theorem step108018 : Forces 13 101 11 [1,5,0,2,0,4,9,7,10,0,8,3] [] Required := by
  refine priced 10003 [(556,p 0x64c524629029472241482c518828c2),(555,p 0x325a9229481e314824418820c2),(278,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step262597 : Forces 13 101 13 [1,5,0,2,0,4,9,7,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262598 : Forces 13 101 13 [1,5,12,2,0,4,9,7,0,10,8,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step262599 : Forces 13 101 13 [1,5,0,2,12,4,9,7,0,10,8,3] [] Required := by
  refine collision 3 6 9 11 18 ?_
  decide +kernel

theorem step262600 : Forces 13 101 13 [1,5,0,2,0,4,9,7,12,10,8,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step174409 : Forces 13 101 12 [1,5,0,2,0,4,9,7,0,10,8,3] [] Required := by
  refine splitGap ?_ step262597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262598⟩, True.intro⟩, step262599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108019 : Forces 13 101 11 [1,5,0,2,0,4,9,7,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step174409
  decide +kernel

theorem step56103 : Forces 13 101 10 [1,5,0,2,0,4,9,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step108015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108016⟩, True.intro⟩, step108017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108018⟩, step108019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56104 : Forces 13 101 10 [1,5,0,2,0,4,0,7,9,0,8,3] [] Required := by
  refine priced 16 [(1,p 0x19314918a41524e622414834518828c2),(1,p 0x192d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step108020 : Forces 13 101 11 [1,5,0,2,0,4,0,7,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108021 : Forces 13 101 11 [1,5,10,2,0,4,0,7,0,9,8,3] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step108022 : Forces 13 101 11 [1,5,0,2,10,4,0,7,0,9,8,3] [] Required := by
  refine priced 9996 [(313,p 0x64c4a0a92730839441c834618830c2),(312,p 0x64c4a0a92730839441c834518828c2),(312,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step108023 : Forces 13 101 11 [1,5,0,2,0,4,10,7,0,9,8,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step108024 : Forces 13 101 11 [1,5,0,2,0,4,0,7,10,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step56105 : Forces 13 101 10 [1,5,0,2,0,4,0,7,0,9,8,3] [] Required := by
  refine splitGap ?_ step108020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108021⟩, True.intro⟩, step108022⟩, True.intro⟩, step108023⟩, True.intro⟩, step108024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25353 : Forces 13 101 9 [1,5,0,2,0,4,0,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step56100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56101⟩, True.intro⟩, step56102⟩, True.intro⟩, step56103⟩, True.intro⟩, step56104⟩, step56105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11446 : Forces 13 101 8 [1,5,0,2,0,4,0,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step25347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25348⟩, True.intro⟩, step25349⟩, True.intro⟩, step25350⟩, True.intro⟩, step25351⟩, step25352⟩, step25353⟩, True.intro⟩
  decide +kernel

theorem step11447 : Forces 13 101 8 [1,5,0,2,0,4,0,0,7,0,0,3] [] Required := by
  refine priced 17 [(1,p 0xcb2629265524e61e394834518828c2),(1,p 0xcb2629255324e61e39482c418820c2)] ?_
  decide +kernel

theorem step25354 : Forces 13 101 9 [1,5,0,2,0,4,0,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25355 : Forces 13 101 9 [1,5,8,2,0,4,0,0,0,7,0,3] [] Required := by
  refine priced 10003 [(198,p 0x64c5a8cb2c96731120a41051862883142),(39,p 0x64c5a8cb2b92730f1ca40e51852882942),(237,p 0x64c5a8caea90730f18a40c51852882942),(40,p 0x19316a32ba641cc3c62903146),(277,p 0x19316a329a641cc3c62902946),(39,p 0x19316a329a641cc3462902946),(296,p 0x19316a2a9a241cc3452902946),(317,p 0xc98b5154d120e61a2948)] ?_
  decide +kernel

theorem step25356 : Forces 13 101 9 [1,5,0,2,8,4,0,0,0,7,0,3] [] Required := by
  refine priced 10001 [(526,p 0x64c5a8cb2a92730839441c834618830c2),(176,p 0x64c5a8cb2a92730839439c834618830c2),(175,p 0x64c5a8caa990730839439c82c518828c2),(527,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step25357 : Forces 13 101 9 [1,5,0,2,0,4,8,0,0,7,0,3] [] Required := by
  refine priced 10001 [(149,p 0x64c5a8cb2520e29062241483c618830c2),(1045,p 0x64c5a8caa4a0e21061e394824418820c2),(299,p 0x64c5a8aa6420e21061e314824418820c2),(597,p 0xb5ac4210)] ?_
  decide +kernel

theorem step56106 : Forces 13 101 10 [1,5,0,2,0,4,0,8,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56107 : Forces 13 101 10 [1,5,9,2,0,4,0,8,0,7,0,3] [] Required := by
  refine priced 10003 [(198,p 0x3262d464c4a0c96731120a41051862883142),(39,p 0x3262d464c4a0b92730f1ca40e51852882942),(237,p 0x3262d464b4a0a90730f18a40c51852882942),(40,p 0xc98b5192d282641cc3c62903146),(277,p 0xc98b51925282641cc3c62902946),(39,p 0xc98b51925282641cc3462902946),(296,p 0xc98b51525282241cc3452902946),(317,p 0x64c5a8a92941120e61a2948)] ?_
  decide +kernel

theorem step56108 : Forces 13 101 10 [1,5,0,2,9,4,0,8,0,7,0,3] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step56109 : Forces 13 101 10 [1,5,0,2,0,4,9,8,0,7,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0x19316a2a4a5025271a314824418820c2)] ?_
  decide +kernel

theorem step56110 : Forces 13 101 10 [1,5,0,2,0,4,0,8,9,7,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step108025 : Forces 13 101 11 [1,5,0,2,0,4,0,8,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108026 : Forces 13 101 11 [1,5,10,2,0,4,0,8,0,7,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step108027 : Forces 13 101 11 [1,5,0,2,10,4,0,8,0,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step174410 : Forces 13 101 12 [1,5,0,2,0,4,10,8,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174411 : Forces 13 101 12 [1,5,11,2,0,4,10,8,0,7,9,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step174412 : Forces 13 101 12 [1,5,0,2,11,4,10,8,0,7,9,3] [] Required := by
  refine priced 9 [(1,p 0x64a4a04a4e2c518828c2),(2,p 0x4a52)] ?_
  decide +kernel

theorem step174413 : Forces 13 101 12 [1,5,0,2,0,4,10,8,11,7,9,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step108028 : Forces 13 101 11 [1,5,0,2,0,4,10,8,0,7,9,3] [] Required := by
  refine splitGap ?_ step174410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174411⟩, True.intro⟩, step174412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108029 : Forces 13 101 11 [1,5,0,2,0,4,0,8,10,7,9,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step56111 : Forces 13 101 10 [1,5,0,2,0,4,0,8,0,7,9,3] [] Required := by
  refine splitGap ?_ step108025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108026⟩, True.intro⟩, step108027⟩, True.intro⟩, step108028⟩, True.intro⟩, step108029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25358 : Forces 13 101 9 [1,5,0,2,0,4,0,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step56106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56107⟩, True.intro⟩, step56108⟩, True.intro⟩, step56109⟩, True.intro⟩, step56110⟩, True.intro⟩, step56111⟩, True.intro⟩
  decide +kernel

theorem step25359 : Forces 13 101 9 [1,5,0,2,0,4,0,0,8,7,0,3] [] Required := by
  refine priced 10002 [(84,p 0x64c5a862d265728e622414834518828c2),(336,p 0x64c5a862d265524e61e394834518828c2),(84,p 0x64c5a862d265524e61e39482c418820c2),(84,p 0x64c5a862d25d320e61e39482c418820c2),(588,p 0x64c5a862d255320e61e39482c418820c2),(85,p 0x64c5a862d255320e61a314824418820c2)] ?_
  decide +kernel

theorem step56112 : Forces 13 101 10 [1,5,0,2,0,4,0,0,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56113 : Forces 13 101 10 [1,5,9,2,0,4,0,0,0,7,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56114 : Forces 13 101 10 [1,5,0,2,9,4,0,0,0,7,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step108030 : Forces 13 101 11 [1,5,0,2,0,4,9,0,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108031 : Forces 13 101 11 [1,5,10,2,0,4,9,0,0,7,8,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step108032 : Forces 13 101 11 [1,5,0,2,10,4,9,0,0,7,8,3] [] Required := by
  refine priced 10003 [(1429,p 0x1954941c420c2c418820c2),(1428,p 0x4210)] ?_
  decide +kernel

theorem step262601 : Forces 13 101 13 [1,5,0,2,0,4,9,10,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262602 : Forces 13 101 13 [1,5,12,2,0,4,9,10,0,7,8,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262603 : Forces 13 101 13 [1,5,0,2,12,4,9,10,0,7,8,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step262604 : Forces 13 101 13 [1,5,0,2,0,4,9,10,12,7,8,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step174414 : Forces 13 101 12 [1,5,0,2,0,4,9,10,0,7,8,3] [] Required := by
  refine splitGap ?_ step262601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262602⟩, True.intro⟩, step262603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108033 : Forces 13 101 11 [1,5,0,2,0,4,9,10,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step174414
  decide +kernel

theorem step108034 : Forces 13 101 11 [1,5,0,2,0,4,9,0,10,7,8,3] [] Required := by
  refine priced 7 [(1,p 0x2e4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step56115 : Forces 13 101 10 [1,5,0,2,0,4,9,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step108030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108031⟩, True.intro⟩, step108032⟩, True.intro⟩, True.intro⟩, step108033⟩, step108034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108035 : Forces 13 101 11 [1,5,0,2,0,4,0,9,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108036 : Forces 13 101 11 [1,5,10,2,0,4,0,9,0,7,8,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step108037 : Forces 13 101 11 [1,5,0,2,10,4,0,9,0,7,8,3] [] Required := by
  refine priced 9996 [(313,p 0x64c4a0a92730839441c834618830c2),(312,p 0x64c4a0a92730839441c834518828c2),(312,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step262605 : Forces 13 101 13 [1,5,0,2,0,4,10,9,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262606 : Forces 13 101 13 [1,5,12,2,0,4,10,9,0,7,8,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262607 : Forces 13 101 13 [1,5,0,2,12,4,10,9,0,7,8,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step262608 : Forces 13 101 13 [1,5,0,2,0,4,10,9,12,7,8,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step174415 : Forces 13 101 12 [1,5,0,2,0,4,10,9,0,7,8,3] [] Required := by
  refine splitGap ?_ step262605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262606⟩, True.intro⟩, step262607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108038 : Forces 13 101 11 [1,5,0,2,0,4,10,9,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step174415
  decide +kernel

theorem step108039 : Forces 13 101 11 [1,5,0,2,0,4,0,9,10,7,8,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step56116 : Forces 13 101 10 [1,5,0,2,0,4,0,9,0,7,8,3] [] Required := by
  refine splitGap ?_ step108035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108036⟩, True.intro⟩, step108037⟩, True.intro⟩, step108038⟩, True.intro⟩, step108039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56117 : Forces 13 101 10 [1,5,0,2,0,4,0,0,9,7,8,3] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25360 : Forces 13 101 9 [1,5,0,2,0,4,0,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step56112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56113⟩, True.intro⟩, step56114⟩, True.intro⟩, step56115⟩, step56116⟩, step56117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11448 : Forces 13 101 8 [1,5,0,2,0,4,0,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step25354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25355⟩, True.intro⟩, step25356⟩, True.intro⟩, step25357⟩, step25358⟩, step25359⟩, True.intro⟩, step25360⟩, True.intro⟩
  decide +kernel

theorem step25361 : Forces 13 101 9 [1,5,0,2,0,4,0,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25362 : Forces 13 101 9 [1,5,8,2,0,4,0,0,0,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step25363 : Forces 13 101 9 [1,5,0,2,8,4,0,0,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step56118 : Forces 13 101 10 [1,5,0,2,0,4,8,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step56119 : Forces 13 101 10 [1,5,9,2,0,4,8,0,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step56120 : Forces 13 101 10 [1,5,0,2,9,4,8,0,0,0,7,3] [] Required := by
  refine priced 10000 [(556,p 0x19657250710830841442082c518828c2),(555,p 0x6595c941c420c2c518828c2),(1111,p 0xaa64210)] ?_
  decide +kernel

theorem step174416 : Forces 13 101 12 [1,5,0,2,0,4,8,9,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174417 : Forces 13 101 12 [1,5,11,2,0,4,8,9,0,0,7,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step174418 : Forces 13 101 12 [1,5,0,2,11,4,8,9,0,0,7,3] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step174419 : Forces 13 101 12 [1,5,0,2,0,4,8,9,11,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step174420 : Forces 13 101 12 [1,5,0,2,0,4,8,9,0,11,7,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step108040 : Forces 13 101 11 [1,5,0,2,0,4,8,9,0,0,7,3] [] Required := by
  refine splitGap ?_ step174416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174417⟩, True.intro⟩, step174418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174419⟩, step174420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56121 : Forces 13 101 10 [1,5,0,2,0,4,8,9,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108040
  decide +kernel

theorem step56122 : Forces 13 101 10 [1,5,0,2,0,4,8,0,9,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step56123 : Forces 13 101 10 [1,5,0,2,0,4,8,0,0,9,7,3] [] Required := by
  refine priced 10002 [(1111,p 0xcaa4a0e21061e394824418820c2),(556,p 0xba6420e21061e394824418820c2),(1111,p 0x4210)] ?_
  decide +kernel

theorem step25364 : Forces 13 101 9 [1,5,0,2,0,4,8,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step56118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56119⟩, True.intro⟩, step56120⟩, True.intro⟩, True.intro⟩, step56121⟩, step56122⟩, step56123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56124 : Forces 13 101 10 [1,5,0,2,0,4,0,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56125 : Forces 13 101 10 [1,5,9,2,0,4,0,8,0,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step56126 : Forces 13 101 10 [1,5,0,2,9,4,0,8,0,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step174421 : Forces 13 101 12 [1,5,0,2,0,4,9,8,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174422 : Forces 13 101 12 [1,5,11,2,0,4,9,8,0,0,7,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step174423 : Forces 13 101 12 [1,5,0,2,11,4,9,8,0,0,7,3] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step174424 : Forces 13 101 12 [1,5,0,2,0,4,9,8,11,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step174425 : Forces 13 101 12 [1,5,0,2,0,4,9,8,0,11,7,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step108041 : Forces 13 101 11 [1,5,0,2,0,4,9,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step174421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174422⟩, True.intro⟩, step174423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174424⟩, step174425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56127 : Forces 13 101 10 [1,5,0,2,0,4,9,8,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108041
  decide +kernel

theorem step174426 : Forces 13 101 12 [1,5,0,2,0,4,0,8,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174427 : Forces 13 101 12 [1,5,11,2,0,4,0,8,9,0,7,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step174428 : Forces 13 101 12 [1,5,0,2,11,4,0,8,9,0,7,3] [] Required := by
  refine collision 3 6 7 9 17 ?_
  decide +kernel

theorem step174429 : Forces 13 101 12 [1,5,0,2,0,4,11,8,9,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step174430 : Forces 13 101 12 [1,5,0,2,0,4,0,8,9,11,7,3] [] Required := by
  refine priced 25 [(1,p 0x1528e622414834618830c2),(1,p 0x1324e61e39482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step108042 : Forces 13 101 11 [1,5,0,2,0,4,0,8,9,0,7,3] [] Required := by
  refine splitGap ?_ step174426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174427⟩, True.intro⟩, step174428⟩, True.intro⟩, step174429⟩, True.intro⟩, True.intro⟩, step174430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56128 : Forces 13 101 10 [1,5,0,2,0,4,0,8,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108042
  decide +kernel

theorem step174431 : Forces 13 101 12 [1,5,0,2,0,4,0,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174432 : Forces 13 101 12 [1,5,11,2,0,4,0,8,0,9,7,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step174433 : Forces 13 101 12 [1,5,0,2,11,4,0,8,0,9,7,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step174434 : Forces 13 101 12 [1,5,0,2,0,4,11,8,0,9,7,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174435 : Forces 13 101 12 [1,5,0,2,0,4,0,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step108043 : Forces 13 101 11 [1,5,0,2,0,4,0,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step174431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174432⟩, True.intro⟩, step174433⟩, True.intro⟩, step174434⟩, True.intro⟩, step174435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56129 : Forces 13 101 10 [1,5,0,2,0,4,0,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step108043
  decide +kernel

theorem step25365 : Forces 13 101 9 [1,5,0,2,0,4,0,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step56124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56125⟩, True.intro⟩, step56126⟩, True.intro⟩, step56127⟩, True.intro⟩, step56128⟩, step56129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56130 : Forces 13 101 10 [1,5,0,2,0,4,0,0,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56131 : Forces 13 101 10 [1,5,9,2,0,4,0,0,8,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x2e52924d11ce61a2948)] ?_
  decide +kernel

theorem step56132 : Forces 13 101 10 [1,5,0,2,9,4,0,0,8,0,7,3] [] Required := by
  refine priced 9997 [(357,p 0x19314932a92730839441c834518828c2),(714,p 0x1931492e990730739439c82c518828c2),(715,p 0x294a2239ce),(357,p 0x39ce)] ?_
  decide +kernel

theorem step56133 : Forces 13 101 10 [1,5,0,2,0,4,9,0,8,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step174436 : Forces 13 101 12 [1,5,0,2,0,4,0,9,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174437 : Forces 13 101 12 [1,5,11,2,0,4,0,9,8,0,7,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step174438 : Forces 13 101 12 [1,5,0,2,11,4,0,9,8,0,7,3] [] Required := by
  refine collision 3 6 7 9 17 ?_
  decide +kernel

theorem step174439 : Forces 13 101 12 [1,5,0,2,0,4,11,9,8,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step174440 : Forces 13 101 12 [1,5,0,2,0,4,0,9,8,11,7,3] [] Required := by
  refine priced 25 [(1,p 0x1528e622414834618830c2),(1,p 0x1324e61e39482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step108044 : Forces 13 101 11 [1,5,0,2,0,4,0,9,8,0,7,3] [] Required := by
  refine splitGap ?_ step174436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174437⟩, True.intro⟩, step174438⟩, True.intro⟩, step174439⟩, True.intro⟩, True.intro⟩, step174440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56134 : Forces 13 101 10 [1,5,0,2,0,4,0,9,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108044
  decide +kernel

theorem step56135 : Forces 13 101 10 [1,5,0,2,0,4,0,0,8,9,7,3] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25366 : Forces 13 101 9 [1,5,0,2,0,4,0,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step56130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56131⟩, True.intro⟩, step56132⟩, True.intro⟩, step56133⟩, step56134⟩, True.intro⟩, step56135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56136 : Forces 13 101 10 [1,5,0,2,0,4,0,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56137 : Forces 13 101 10 [1,5,9,2,0,4,0,0,0,8,7,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step56138 : Forces 13 101 10 [1,5,0,2,9,4,0,0,0,8,7,3] [] Required := by
  refine collision 3 6 9 11 15 ?_
  decide +kernel

theorem step174441 : Forces 13 101 12 [1,5,0,2,0,4,9,0,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174442 : Forces 13 101 12 [1,5,11,2,0,4,9,0,0,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step174443 : Forces 13 101 12 [1,5,0,2,11,4,9,0,0,8,7,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step262609 : Forces 13 101 13 [1,5,0,2,0,4,9,11,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262610 : Forces 13 101 13 [1,5,12,2,0,4,9,11,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262611 : Forces 13 101 13 [1,5,0,2,12,4,9,11,0,8,7,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step262612 : Forces 13 101 13 [1,5,0,2,0,4,9,11,12,8,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step174444 : Forces 13 101 12 [1,5,0,2,0,4,9,11,0,8,7,3] [] Required := by
  refine splitGap ?_ step262609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262610⟩, True.intro⟩, step262611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174445 : Forces 13 101 12 [1,5,0,2,0,4,9,0,11,8,7,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step108045 : Forces 13 101 11 [1,5,0,2,0,4,9,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step174441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174442⟩, True.intro⟩, step174443⟩, True.intro⟩, True.intro⟩, step174444⟩, step174445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56139 : Forces 13 101 10 [1,5,0,2,0,4,9,0,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step108045
  decide +kernel

theorem step174446 : Forces 13 101 12 [1,5,0,2,0,4,0,9,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174447 : Forces 13 101 12 [1,5,11,2,0,4,0,9,0,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step174448 : Forces 13 101 12 [1,5,0,2,11,4,0,9,0,8,7,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step174449 : Forces 13 101 12 [1,5,0,2,0,4,11,9,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step262613 : Forces 13 101 13 [1,5,0,2,0,4,0,9,11,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262614 : Forces 13 101 13 [1,5,12,2,0,4,0,9,11,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262615 : Forces 13 101 13 [1,5,0,2,12,4,0,9,11,8,7,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step262616 : Forces 13 101 13 [1,5,0,2,0,4,12,9,11,8,7,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step174450 : Forces 13 101 12 [1,5,0,2,0,4,0,9,11,8,7,3] [] Required := by
  refine splitGap ?_ step262613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262614⟩, True.intro⟩, step262615⟩, True.intro⟩, step262616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108046 : Forces 13 101 11 [1,5,0,2,0,4,0,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step174446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174447⟩, True.intro⟩, step174448⟩, True.intro⟩, step174449⟩, True.intro⟩, step174450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56140 : Forces 13 101 10 [1,5,0,2,0,4,0,9,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step108046
  decide +kernel

theorem step56141 : Forces 13 101 10 [1,5,0,2,0,4,0,0,9,8,7,3] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25367 : Forces 13 101 9 [1,5,0,2,0,4,0,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step56136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56137⟩, True.intro⟩, step56138⟩, True.intro⟩, step56139⟩, step56140⟩, step56141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11449 : Forces 13 101 8 [1,5,0,2,0,4,0,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step25361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25362⟩, True.intro⟩, step25363⟩, True.intro⟩, step25364⟩, step25365⟩, step25366⟩, step25367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4674 : Forces 13 101 7 [1,5,0,2,0,4,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step11442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11443⟩, True.intro⟩, step11444⟩, True.intro⟩, step11445⟩, step11446⟩, step11447⟩, step11448⟩, step11449⟩, True.intro⟩
  decide +kernel

theorem step1677 : Forces 13 101 6 [1,5,0,2,0,4,0,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step4674
  decide +kernel

theorem step1678 : Forces 13 101 6 [1,0,5,2,0,4,0,0,0,0,0,3] [] Required := by
  refine priced 10001 [(179,p 0x1965965524e62241481ca3162882),(90,p 0x1965955320e61e39481ca3162882),(18,p 0x1965955320e61e314818a3122082),(788,p 0x1965955320e61a314818a3122082),(90,p 0x196594d320e61a314818a3122082),(18,p 0x196554d320e61a314818a3122082),(376,p 0x196534d320e616294814a3122082),(18,p 0x1965345120e616294814a3122082),(143,p 0x64a52839ce),(359,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step1679 : Forces 13 101 6 [1,0,0,2,5,4,0,0,0,0,0,3] [] Required := by
  refine priced 9999 [(329,p 0x1965965520e61072883906962882),(66,p 0x1965965320e61072883905962882),(263,p 0x1965965320e61072873905962882),(66,p 0x1965955320e61072873905962882),(197,p 0x1965955320e60e72873905962882),(197,p 0x196594d320e60e72873905922082),(724,p 0x6554d11ce70a1082)] ?_
  decide +kernel

theorem step1680 : Forces 13 101 6 [1,0,0,2,0,4,5,0,0,0,0,3] [] Required := by
  refine priced 10001 [(143,p 0x1965964c41c620c44829079a3082),(500,p 0x1965954941c4a0c3c72904922082),(143,p 0x196594c941c420c3c72904922082),(285,p 0x196574c941c420c3c72904922082),(143,p 0x196574c841c420c3c72904922082),(286,p 0x196554c841c420c3c62904922082),(214,p 0x32529421080a1082)] ?_
  decide +kernel

end Pure13L101
