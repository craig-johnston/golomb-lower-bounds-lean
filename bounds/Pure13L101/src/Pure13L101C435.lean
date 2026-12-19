import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12814 : Forces 13 101 8 [1,5,0,4,0,0,0,2,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step12815 : Forces 13 101 8 [1,5,7,4,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 10001 [(411,p 0xcb2c9894154d118a40c51852882942),(222,p 0xcb2c9894134d118a40c51852882942),(126,p 0xcb2c96941345118a40a51852882942),(159,p 0xcb2b94941345114a40a51852882942),(601,p 0x6594c94a08a2314a),(32,p 0x6594c94a089a294a),(31,p 0x195494a489a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step12816 : Forces 13 101 8 [1,5,0,4,7,0,0,2,0,0,0,3] [] Required := by
  refine priced 10005 [(435,p 0xcb2c9894154c8314418834618830c2),(522,p 0xcb2c98941544831439882c518828c2),(86,p 0x32529444631818c6),(87,p 0x19294a22318c),(87,p 0x64a52841ce)] ?_
  decide +kernel

theorem step12817 : Forces 13 101 8 [1,5,0,4,0,7,0,2,0,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2c98941524e622414834518828c2),(1,p 0xcb2a94941320e61a314824418820c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step12818 : Forces 13 101 8 [1,5,0,4,0,0,7,2,0,0,0,3] [] Required := by
  refine priced 10001 [(667,p 0xcb2c98940a49c9a241482c518828c2),(222,p 0xcb2a94940949c8a2314824418820c2),(333,p 0xcb2a92940949c89a294824418820c2),(111,p 0x6594c94a089a294824418820c2),(556,p 0x2e5294),(1444,p 0x5ad6)] ?_
  decide +kernel

theorem step12819 : Forces 13 101 8 [1,5,0,4,0,0,0,2,7,0,0,3] [] Required := by
  refine priced 10001 [(26,p 0xcb26292314832aa6494844618830c2),(775,p 0xcb2629231482a9a2394834518828c2),(181,p 0xcb2629231482a99a31482c418820c2),(103,p 0x64a5289a2294a24418820c2)] ?_
  decide +kernel

theorem step28111 : Forces 13 101 9 [1,5,0,4,0,0,0,2,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step28112 : Forces 13 101 9 [1,5,8,4,0,0,0,2,0,7,0,3] [] Required := by
  refine priced 4 [(1,p 0xc98b51529282289a2948)] ?_
  decide +kernel

theorem step28113 : Forces 13 101 9 [1,5,0,4,8,0,0,2,0,7,0,3] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step28114 : Forces 13 101 9 [1,5,0,4,0,8,0,2,0,7,0,3] [] Required := by
  refine priced 10000 [(208,p 0x64c5a8c98941928e622414834518828c2),(417,p 0x64c5a8c98941524e622414834518828c2),(625,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step28115 : Forces 13 101 9 [1,5,0,4,0,0,8,2,0,7,0,3] [] Required := by
  refine priced 9997 [(714,p 0x64c5a8c98940a49c9a2414834518828c2),(397,p 0x64c5a8a94940949c89a294824418820c2),(79,p 0x3262d44c94a089a294824418820c2),(239,p 0xb5ac318c),(2142,p 0x5ad6)] ?_
  decide +kernel

theorem step28116 : Forces 13 101 9 [1,5,0,4,0,0,0,2,8,7,0,3] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step60272 : Forces 13 101 10 [1,5,0,4,0,0,0,2,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step60273 : Forces 13 101 10 [1,5,9,4,0,0,0,2,0,7,8,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step60274 : Forces 13 101 10 [1,5,0,4,9,0,0,2,0,7,8,3] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step112870 : Forces 13 101 11 [1,5,0,4,0,9,0,2,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112871 : Forces 13 101 11 [1,5,10,4,0,9,0,2,0,7,8,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step112872 : Forces 13 101 11 [1,5,0,4,10,9,0,2,0,7,8,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step357927 : Forces 13 101 14 [1,5,0,4,0,9,10,2,0,7,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357928 : Forces 13 101 14 [1,5,13,4,0,9,10,2,0,7,8,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357929 : Forces 13 101 14 [1,5,0,4,13,9,10,2,0,7,8,3] [] Required := by
  refine priced 10004 [(870,p 0xc98940a49c4a4c34518828c2),(217,p 0x264a5024418820c2)] ?_
  decide +kernel

theorem step357930 : Forces 13 101 14 [1,5,0,4,0,9,10,2,13,7,8,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268445 : Forces 13 101 13 [1,5,0,4,0,9,10,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step357927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357928⟩, True.intro⟩, step357929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180525 : Forces 13 101 12 [1,5,0,4,0,9,10,2,0,7,8,3] [] Required := by
  refine advance 6 8 ?_ step268445
  decide +kernel

theorem step112873 : Forces 13 101 11 [1,5,0,4,0,9,10,2,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step180525
  decide +kernel

theorem step112874 : Forces 13 101 11 [1,5,0,4,0,9,0,2,10,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60275 : Forces 13 101 10 [1,5,0,4,0,9,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step112870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112871⟩, True.intro⟩, step112872⟩, True.intro⟩, step112873⟩, True.intro⟩, step112874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60276 : Forces 13 101 10 [1,5,0,4,0,0,9,2,0,7,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60277 : Forces 13 101 10 [1,5,0,4,0,0,0,2,9,7,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28117 : Forces 13 101 9 [1,5,0,4,0,0,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step60272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60273⟩, True.intro⟩, step60274⟩, step60275⟩, step60276⟩, True.intro⟩, step60277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12820 : Forces 13 101 8 [1,5,0,4,0,0,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step28111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28112⟩, True.intro⟩, step28113⟩, step28114⟩, step28115⟩, True.intro⟩, step28116⟩, True.intro⟩, step28117⟩, True.intro⟩
  decide +kernel

theorem step28118 : Forces 13 101 9 [1,5,0,4,0,0,0,2,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step28119 : Forces 13 101 9 [1,5,8,4,0,0,0,2,0,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step28120 : Forces 13 101 9 [1,5,0,4,8,0,0,2,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x32c989415448314418834518828c2)] ?_
  decide +kernel

theorem step60278 : Forces 13 101 10 [1,5,0,4,0,8,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60279 : Forces 13 101 10 [1,5,9,4,0,8,0,2,0,0,7,3] [] Required := by
  refine priced 10002 [(323,p 0x1964c4a0992731118a40c51862883142),(967,p 0x32a94941320e61a3148),(645,p 0x3299294111ce61a2948),(323,p 0x2a992940839c294a)] ?_
  decide +kernel

theorem step60280 : Forces 13 101 10 [1,5,0,4,9,8,0,2,0,0,7,3] [] Required := by
  refine priced 9999 [(143,p 0x1964c4a0c94730939441c834618830c2),(571,p 0x1964c4a0a92730839441c834618830c2),(143,p 0x1964c4a0a92730839441c834518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step268446 : Forces 13 101 13 [1,5,0,4,0,8,9,2,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268447 : Forces 13 101 13 [1,5,12,4,0,8,9,2,0,0,7,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step268448 : Forces 13 101 13 [1,5,0,4,12,8,9,2,0,0,7,3] [] Required := by
  refine priced 10004 [(556,p 0x659312816938a4984a4a34618830c2),(555,p 0x195494a04a4e24418820c2)] ?_
  decide +kernel

theorem step268449 : Forces 13 101 13 [1,5,0,4,0,8,9,2,12,0,7,3] [] Required := by
  refine priced 10003 [(440,p 0xc98a48c520628e294626414834618830c2),(109,p 0x32629231482231482c418820c2),(660,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step268450 : Forces 13 101 13 [1,5,0,4,0,8,9,2,0,12,7,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step180526 : Forces 13 101 12 [1,5,0,4,0,8,9,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step268446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268447⟩, True.intro⟩, step268448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268449⟩, step268450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112875 : Forces 13 101 11 [1,5,0,4,0,8,9,2,0,0,7,3] [] Required := by
  refine advance 6 8 ?_ step180526
  decide +kernel

theorem step60281 : Forces 13 101 10 [1,5,0,4,0,8,9,2,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112875
  decide +kernel

theorem step60282 : Forces 13 101 10 [1,5,0,4,0,8,0,2,9,0,7,3] [] Required := by
  refine priced 10003 [(627,p 0x19314918a41524e622414834518828c2),(142,p 0x19314918a41324e61a31482c418820c2),(114,p 0x192d4914a41324e61a31482c418820c2),(57,p 0x192d4914a41320e61a31482c418820c2),(143,p 0x192d4914a41320e61a314824418820c2),(114,p 0x19294914a41320e61a294824418820c2)] ?_
  decide +kernel

theorem step180527 : Forces 13 101 12 [1,5,0,4,0,8,0,2,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180528 : Forces 13 101 12 [1,5,11,4,0,8,0,2,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step180529 : Forces 13 101 12 [1,5,0,4,11,8,0,2,0,9,7,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step180530 : Forces 13 101 12 [1,5,0,4,0,8,11,2,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180531 : Forces 13 101 12 [1,5,0,4,0,8,0,2,11,9,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112876 : Forces 13 101 11 [1,5,0,4,0,8,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step180527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180528⟩, True.intro⟩, step180529⟩, True.intro⟩, step180530⟩, True.intro⟩, step180531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60283 : Forces 13 101 10 [1,5,0,4,0,8,0,2,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step112876
  decide +kernel

theorem step28121 : Forces 13 101 9 [1,5,0,4,0,8,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60279⟩, True.intro⟩, step60280⟩, True.intro⟩, step60281⟩, True.intro⟩, step60282⟩, step60283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28122 : Forces 13 101 9 [1,5,0,4,0,0,8,2,0,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step28123 : Forces 13 101 9 [1,5,0,4,0,0,0,2,8,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step60284 : Forces 13 101 10 [1,5,0,4,0,0,0,2,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step60285 : Forces 13 101 10 [1,5,9,4,0,0,0,2,0,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step60286 : Forces 13 101 10 [1,5,0,4,9,0,0,2,0,8,7,3] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step180532 : Forces 13 101 12 [1,5,0,4,0,9,0,2,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180533 : Forces 13 101 12 [1,5,11,4,0,9,0,2,0,8,7,3] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step180534 : Forces 13 101 12 [1,5,0,4,11,9,0,2,0,8,7,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step268451 : Forces 13 101 13 [1,5,0,4,0,9,11,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268452 : Forces 13 101 13 [1,5,12,4,0,9,11,2,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step268453 : Forces 13 101 13 [1,5,0,4,12,9,11,2,0,8,7,3] [] Required := by
  refine priced 10004 [(870,p 0xc98940a49c4a4c34518828c2),(217,p 0x264a5024418820c2)] ?_
  decide +kernel

theorem step268454 : Forces 13 101 13 [1,5,0,4,0,9,11,2,12,8,7,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step180535 : Forces 13 101 12 [1,5,0,4,0,9,11,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268452⟩, True.intro⟩, step268453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180536 : Forces 13 101 12 [1,5,0,4,0,9,0,2,11,8,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112877 : Forces 13 101 11 [1,5,0,4,0,9,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step180532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180533⟩, True.intro⟩, step180534⟩, True.intro⟩, step180535⟩, True.intro⟩, step180536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60287 : Forces 13 101 10 [1,5,0,4,0,9,0,2,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step112877
  decide +kernel

theorem step268455 : Forces 13 101 13 [1,5,0,4,0,0,9,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268456 : Forces 13 101 13 [1,5,12,4,0,0,9,2,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step357931 : Forces 13 101 14 [1,5,0,4,12,0,9,2,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357932 : Forces 13 101 14 [1,5,13,4,12,0,9,2,0,8,7,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step408352 : Forces 13 101 15 [1,5,0,4,12,13,9,2,0,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408353 : Forces 13 101 15 [1,5,14,4,12,13,9,2,0,8,7,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step408354 : Forces 13 101 15 [1,5,0,4,12,13,9,2,14,8,7,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step357933 : Forces 13 101 14 [1,5,0,4,12,13,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step408352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357934 : Forces 13 101 14 [1,5,0,4,12,0,9,2,13,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268457 : Forces 13 101 13 [1,5,0,4,12,0,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step357931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357932⟩, True.intro⟩, True.intro⟩, step357933⟩, True.intro⟩, True.intro⟩, step357934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357935 : Forces 13 101 14 [1,5,0,4,0,12,9,2,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357936 : Forces 13 101 14 [1,5,13,4,0,12,9,2,0,8,7,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step408355 : Forces 13 101 15 [1,5,0,4,13,12,9,2,0,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408356 : Forces 13 101 15 [1,5,14,4,13,12,9,2,0,8,7,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step408357 : Forces 13 101 15 [1,5,0,4,13,12,9,2,14,8,7,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step357937 : Forces 13 101 14 [1,5,0,4,13,12,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step408355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357938 : Forces 13 101 14 [1,5,0,4,0,12,9,2,13,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268458 : Forces 13 101 13 [1,5,0,4,0,12,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step357935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357936⟩, True.intro⟩, step357937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268459 : Forces 13 101 13 [1,5,0,4,0,0,9,2,12,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step180537 : Forces 13 101 12 [1,5,0,4,0,0,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268456⟩, True.intro⟩, step268457⟩, step268458⟩, True.intro⟩, True.intro⟩, step268459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112878 : Forces 13 101 11 [1,5,0,4,0,0,9,2,0,8,7,3] [] Required := by
  refine advance 6 8 ?_ step180537
  decide +kernel

theorem step60288 : Forces 13 101 10 [1,5,0,4,0,0,9,2,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step112878
  decide +kernel

theorem step60289 : Forces 13 101 10 [1,5,0,4,0,0,0,2,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step28124 : Forces 13 101 9 [1,5,0,4,0,0,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step60284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60285⟩, True.intro⟩, step60286⟩, step60287⟩, step60288⟩, True.intro⟩, step60289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12821 : Forces 13 101 8 [1,5,0,4,0,0,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step28118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28119⟩, True.intro⟩, step28120⟩, step28121⟩, step28122⟩, True.intro⟩, step28123⟩, step28124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5875 : Forces 13 101 7 [1,5,0,4,0,0,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step12814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12815⟩, True.intro⟩, step12816⟩, step12817⟩, step12818⟩, True.intro⟩, step12819⟩, step12820⟩, step12821⟩, True.intro⟩
  decide +kernel

theorem step2247 : Forces 13 101 6 [1,5,0,4,0,0,0,2,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step5875
  decide +kernel

theorem step2248 : Forces 13 101 6 [1,0,5,4,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 10006 [(179,p 0x1965931282a9a2414820a31a3082),(357,p 0x196593128269a2394814a3162882),(893,p 0x1965529282689a294814a3122082),(535,p 0x64a528318c)] ?_
  decide +kernel

theorem step2249 : Forces 13 101 6 [1,0,0,4,5,0,0,2,0,0,0,3] [] Required := by
  refine priced 10004 [(323,p 0x1965931282e990628831079a3082),(322,p 0x1965931282a89062883105962882),(323,p 0x1965931282689062873105962882)] ?_
  decide +kernel

theorem step5876 : Forces 13 101 7 [1,0,0,4,0,5,0,2,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step5877 : Forces 13 101 7 [1,6,0,4,0,5,0,2,0,0,0,3] [] Required := by
  refine priced 10004 [(556,p 0xcb2c98941728e622414834618830c2),(555,p 0xcb2a94941320e61a314824418820c2),(556,p 0x2e5294),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step5878 : Forces 13 101 7 [1,0,6,4,0,5,0,2,0,0,0,3] [] Required := by
  refine priced 10000 [(222,p 0xcb2c98941728e622414820a31a3082),(445,p 0xcb2c98941324e622394814a3162882),(666,p 0x65954a4a0890730d14a4122082)] ?_
  decide +kernel

theorem step5879 : Forces 13 101 7 [1,0,0,4,6,5,0,2,0,0,0,3] [] Required := by
  refine priced 10002 [(161,p 0xcb2c98941930e618728b3908a24082),(592,p 0xcb2c98941320e610728839069a3082),(725,p 0x192d4a0a1082)] ?_
  decide +kernel

theorem step5880 : Forces 13 101 7 [1,0,0,4,0,5,6,2,0,0,0,3] [] Required := by
  refine priced 10002 [(358,p 0xcb2c98940c49c624c54929089e3882),(144,p 0xcb2c98940c49c5a4c4482906922082),(520,p 0xcb299294062944922082),(349,p 0x192d4a0a1082)] ?_
  decide +kernel

theorem step5881 : Forces 13 101 7 [1,0,0,4,0,5,0,2,6,0,0,3] [] Required := by
  refine priced 10003 [(57,p 0xcb2629231483261cc4c929089a3082),(503,p 0xcb2629231482e51cc4c829069a3082),(28,p 0xcb2629231482649cc3462904922082),(302,p 0xcb2629231482641cc3462904922082),(28,p 0xcb2529229482641cc3462904922082),(1019,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step5882 : Forces 13 101 7 [1,0,0,4,0,5,0,2,0,6,0,3] [] Required := by
  refine priced 10000 [(156,p 0xc98b51931283259cc4482906962882),(469,p 0xc98b51931282a49cc4482906962882),(625,p 0xc98b51529282241cc3462904922082),(625,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step12822 : Forces 13 101 8 [1,0,0,4,0,5,0,2,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step112879 : Forces 13 101 11 [1,7,0,4,0,5,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112880 : Forces 13 101 11 [1,7,10,4,0,5,0,2,0,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x65529282641cc3462902946)] ?_
  decide +kernel

theorem step112881 : Forces 13 101 11 [1,7,0,4,10,5,0,2,0,0,6,3] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step180538 : Forces 13 101 12 [1,7,0,4,0,5,10,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step180539 : Forces 13 101 12 [1,7,11,4,0,5,10,2,0,0,6,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step180540 : Forces 13 101 12 [1,7,0,4,11,5,10,2,0,0,6,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step180541 : Forces 13 101 12 [1,7,0,4,0,5,10,2,11,0,6,3] [] Required := by
  refine priced 10002 [(714,p 0x3262922d4822394834418820c2),(715,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step180542 : Forces 13 101 12 [1,7,0,4,0,5,10,2,0,11,6,3] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step112882 : Forces 13 101 11 [1,7,0,4,0,5,10,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180539⟩, True.intro⟩, step180540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180541⟩, step180542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112883 : Forces 13 101 11 [1,7,0,4,0,5,0,2,10,0,6,3] [] Required := by
  refine priced 9997 [(714,p 0x19314918a41524e622414834518828c2),(268,p 0x19314918a41324e61a314824418820c2),(89,p 0x19294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step180543 : Forces 13 101 12 [1,7,0,4,0,5,0,2,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180544 : Forces 13 101 12 [1,7,11,4,0,5,0,2,0,10,6,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step180545 : Forces 13 101 12 [1,7,0,4,11,5,0,2,0,10,6,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step180546 : Forces 13 101 12 [1,7,0,4,0,5,11,2,0,10,6,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step180547 : Forces 13 101 12 [1,7,0,4,0,5,0,2,11,10,6,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step112884 : Forces 13 101 11 [1,7,0,4,0,5,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step180543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180544⟩, True.intro⟩, step180545⟩, True.intro⟩, step180546⟩, True.intro⟩, step180547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60290 : Forces 13 101 10 [1,7,0,4,0,5,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112880⟩, True.intro⟩, step112881⟩, True.intro⟩, step112882⟩, True.intro⟩, step112883⟩, step112884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28125 : Forces 13 101 9 [1,7,0,4,0,5,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60290
  decide +kernel

theorem step12823 : Forces 13 101 8 [1,7,0,4,0,5,0,2,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step28125
  decide +kernel

theorem step12824 : Forces 13 101 8 [1,0,7,4,0,5,0,2,0,0,6,3] [] Required := by
  refine priced 10003 [(667,p 0x32c98941324e622394818a3122082),(1000,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step12825 : Forces 13 101 8 [1,0,0,4,7,5,0,2,0,0,6,3] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c98941120e61072883906962882)] ?_
  decide +kernel

theorem step12826 : Forces 13 101 8 [1,0,0,4,0,5,7,2,0,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12827 : Forces 13 101 8 [1,0,0,4,0,5,0,2,7,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step12828 : Forces 13 101 8 [1,0,0,4,0,5,0,2,0,7,6,3] [] Required := by
  refine priced 10000 [(208,p 0x1931283251cc4482906962882),(417,p 0x1931282a49cc4482906962882),(625,p 0x1529282241cc3462904922082),(625,p 0xa1082)] ?_
  decide +kernel

theorem step5883 : Forces 13 101 7 [1,0,0,4,0,5,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step12822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12823⟩, step12824⟩, True.intro⟩, step12825⟩, True.intro⟩, step12826⟩, True.intro⟩, step12827⟩, step12828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2250 : Forces 13 101 6 [1,0,0,4,0,5,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step5876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5877⟩, step5878⟩, True.intro⟩, step5879⟩, True.intro⟩, step5880⟩, True.intro⟩, step5881⟩, step5882⟩, step5883⟩, True.intro⟩
  decide +kernel

theorem step2251 : Forces 13 101 6 [1,0,0,4,0,0,5,2,0,0,0,3] [] Required := by
  refine priced 10000 [(769,p 0x1965931281693934482906962882),(385,p 0xcb299294112c52904922082),(384,p 0x32529418c60a1082),(385,p 0x316b0a1082)] ?_
  decide +kernel

theorem step2252 : Forces 13 101 6 [1,0,0,4,0,0,0,2,5,0,0,3] [] Required := by
  refine priced 9999 [(54,p 0x1964c52462906594c929089a3082),(784,p 0x1964c52462904d34472905962882),(237,p 0x1964c52462904d33462905922082),(88,p 0x62d64c83184922082)] ?_
  decide +kernel

theorem step5884 : Forces 13 101 7 [1,0,0,4,0,0,0,2,0,5,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step5885 : Forces 13 101 7 [1,6,0,4,0,0,0,2,0,5,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282e9a2414834518828c2),(1,p 0xc98b51529282289a314824418820c2),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step5886 : Forces 13 101 7 [1,0,6,4,0,0,0,2,0,5,0,3] [] Required := by
  refine priced 10002 [(388,p 0xc98b519312832aa2414820a31a3082),(292,p 0xc98b5192d282289a314818a3162882),(48,p 0xc98b51529282289a314818a3122082),(583,p 0x64c5a8a94941144b14a4122082)] ?_
  decide +kernel

theorem step5887 : Forces 13 101 7 [1,0,0,4,6,0,0,2,0,5,0,3] [] Required := by
  refine priced 28 [(1,p 0xc98b51931282a99062883106962882),(1,p 0xc98b51931282699062873105962882),(1,p 0xc98b5172d282689062873105962882)] ?_
  decide +kernel

theorem step5888 : Forces 13 101 7 [1,0,0,4,0,6,0,2,0,5,0,3] [] Required := by
  refine priced 10000 [(156,p 0xc98b51931283259cc4482906962882),(469,p 0xc98b51931282a49cc4482906962882),(625,p 0xc98b51529282241cc3462904922082),(625,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5889 : Forces 13 101 7 [1,0,0,4,0,0,6,2,0,5,0,3] [] Required := by
  refine priced 10004 [(326,p 0xc98b51931281893954482907962882),(46,p 0xc98b51931281693934482907962882),(326,p 0xc98b51931281693934482906962882),(325,p 0x64c5a8a9294112c52904922082),(47,p 0xc98b5112c529048e1882),(256,p 0xc98b50f2c529048a1082),(883,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5890 : Forces 13 101 7 [1,0,0,4,0,0,0,2,6,5,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d34472905962882),(1,p 0x64c5a862d24d13c62904922082),(1,p 0x3262d444f34529038e1882)] ?_
  decide +kernel

theorem step12829 : Forces 13 101 8 [1,0,0,4,0,0,0,2,0,5,6,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step112885 : Forces 13 101 11 [1,7,0,4,0,0,0,2,0,5,6,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step112886 : Forces 13 101 11 [1,7,10,4,0,0,0,2,0,5,6,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step112887 : Forces 13 101 11 [1,7,0,4,10,0,0,2,0,5,6,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step268460 : Forces 13 101 13 [1,7,0,4,0,10,0,2,0,5,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step268461 : Forces 13 101 13 [1,7,12,4,0,10,0,2,0,5,6,3] [] Required := by
  refine priced 10001 [(1667,p 0xb94941120e61a3148),(833,p 0x992941120e61a3148)] ?_
  decide +kernel

theorem step268462 : Forces 13 101 13 [1,7,0,4,12,10,0,2,0,5,6,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step268463 : Forces 13 101 13 [1,7,0,4,0,10,12,2,0,5,6,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268464 : Forces 13 101 13 [1,7,0,4,0,10,0,2,12,5,6,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180548 : Forces 13 101 12 [1,7,0,4,0,10,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step268460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268461⟩, True.intro⟩, step268462⟩, True.intro⟩, step268463⟩, True.intro⟩, step268464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112888 : Forces 13 101 11 [1,7,0,4,0,10,0,2,0,5,6,3] [] Required := by
  refine advance 9 11 ?_ step180548
  decide +kernel

theorem step112889 : Forces 13 101 11 [1,7,0,4,0,0,10,2,0,5,6,3] [] Required := by
  refine priced 10001 [(417,p 0xc98940c49caa2414834518828c2),(416,p 0xc98940a49c89a31482c418820c2),(2917,p 0x34529418c6)] ?_
  decide +kernel

theorem step112890 : Forces 13 101 11 [1,7,0,4,0,0,0,2,10,5,6,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step60291 : Forces 13 101 10 [1,7,0,4,0,0,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step112885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112886⟩, True.intro⟩, step112887⟩, step112888⟩, step112889⟩, True.intro⟩, step112890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28126 : Forces 13 101 9 [1,7,0,4,0,0,0,2,0,5,6,3] [] Required := by
  refine advance 10 12 ?_ step60291
  decide +kernel

theorem step12830 : Forces 13 101 8 [1,7,0,4,0,0,0,2,0,5,6,3] [] Required := by
  refine advance 0 2 ?_ step28126
  decide +kernel

theorem step12831 : Forces 13 101 8 [1,0,7,4,0,0,0,2,0,5,6,3] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step12832 : Forces 13 101 8 [1,0,0,4,7,0,0,2,0,5,6,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step28127 : Forces 13 101 9 [1,0,0,4,0,7,0,2,0,5,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step28128 : Forces 13 101 9 [1,8,0,4,0,7,0,2,0,5,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28129 : Forces 13 101 9 [1,0,8,4,0,7,0,2,0,5,6,3] [] Required := by
  refine priced 10002 [(345,p 0xc98941324e622394818a3162882),(517,p 0xc98941324e622314818a3122082),(690,p 0x4c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step28130 : Forces 13 101 9 [1,0,0,4,8,7,0,2,0,5,6,3] [] Required := by
  refine priced 10000 [(118,p 0xc98941524e610728839069a3082),(706,p 0xc98941524e61072883906962882),(117,p 0xc98941120e61072883906962882),(353,p 0x38a1082)] ?_
  decide +kernel

theorem step28131 : Forces 13 101 9 [1,0,0,4,0,7,8,2,0,5,6,3] [] Required := by
  refine priced 10004 [(455,p 0xc98940c49c5a4c44829089a3082),(227,p 0xc98940c49c524c4482906962882),(682,p 0x48a1082)] ?_
  decide +kernel

theorem step28132 : Forces 13 101 9 [1,0,0,4,0,7,0,2,8,5,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step12833 : Forces 13 101 8 [1,0,0,4,0,7,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step28127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28128⟩, step28129⟩, True.intro⟩, step28130⟩, True.intro⟩, step28131⟩, True.intro⟩, step28132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12834 : Forces 13 101 8 [1,0,0,4,0,0,7,2,0,5,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12835 : Forces 13 101 8 [1,0,0,4,0,0,0,2,7,5,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step5891 : Forces 13 101 7 [1,0,0,4,0,0,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step12829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12830⟩, step12831⟩, True.intro⟩, step12832⟩, step12833⟩, step12834⟩, True.intro⟩, step12835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2253 : Forces 13 101 6 [1,0,0,4,0,0,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step5884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5885⟩, step5886⟩, True.intro⟩, step5887⟩, step5888⟩, step5889⟩, True.intro⟩, step5890⟩, True.intro⟩, step5891⟩, True.intro⟩
  decide +kernel

end Pure13L101
