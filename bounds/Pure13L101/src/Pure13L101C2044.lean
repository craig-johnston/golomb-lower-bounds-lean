import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20681 : Forces 13 101 8 [4,1,0,0,0,3,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20682 : Forces 13 101 8 [4,1,7,0,0,3,0,0,0,6,0,2] [] Required := by
  refine priced 10001 [(417,p 0xc98b51965528e62278c41862083102),(46,p 0xc98b51965524e62278c41862083102),(231,p 0xc98b51555120e61e58841842082102),(139,p 0xc98b51555120e61a58841842082102),(232,p 0xc98b5154d120e61a58841842082102),(370,p 0xc98b5154d11ce61a2108),(602,p 0xc98b51544f1ce61a2108)] ?_
  decide +kernel

theorem step47423 : Forces 13 101 9 [4,1,0,7,0,3,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47424 : Forces 13 101 9 [4,1,8,7,0,3,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step47425 : Forces 13 101 9 [4,1,0,7,8,3,0,0,0,6,0,2] [] Required := by
  refine priced 10003 [(556,p 0x64c5a8cb2a92730839441c834618830c2),(370,p 0x64c5a8caa990730839439c82c518828c2),(185,p 0x19316a2a89e39cc),(370,p 0x64c5a8aa239ce),(186,p 0x64c5a89a239ce)] ?_
  decide +kernel

theorem step47426 : Forces 13 101 9 [4,1,0,7,0,3,8,0,0,6,0,2] [] Required := by
  refine priced 10000 [(678,p 0x64c5a8caa4a0e250622394824418820c2),(169,p 0x64c5a8ca64a0e21061e394824418820c2),(339,p 0x64c5a8ca64a0e21061e314824418820c2),(339,p 0x64c5a8aa6420e21061e314824418820c2),(170,p 0x64c5a8aa6420e21061e314824418818c2)] ?_
  decide +kernel

theorem step47427 : Forces 13 101 9 [4,1,0,7,0,3,0,8,0,6,0,2] [] Required := by
  refine priced 10000 [(435,p 0x64c5a8c98941528e622414834618828c2),(724,p 0x64c5a8c94941120e61e314824418820c2),(145,p 0x64c5a8a92941120e61e314824418820c2),(435,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step47428 : Forces 13 101 9 [4,1,0,7,0,3,0,0,8,6,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step97310 : Forces 13 101 10 [4,1,0,7,0,3,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97311 : Forces 13 101 10 [4,1,9,7,0,3,0,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97312 : Forces 13 101 10 [4,1,0,7,9,3,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step97313 : Forces 13 101 10 [4,1,0,7,0,3,9,0,0,6,8,2] [] Required := by
  refine priced 10001 [(1176,p 0xcaa4a0e21061e394824418820c2),(589,p 0xaa6420e21061e314824418818c2),(588,p 0x4210)] ?_
  decide +kernel

theorem step249790 : Forces 13 101 12 [4,1,0,7,0,3,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249791 : Forces 13 101 12 [4,1,11,7,0,3,0,9,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step249792 : Forces 13 101 12 [4,1,0,7,11,3,0,9,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step249793 : Forces 13 101 12 [4,1,0,7,0,3,11,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step249794 : Forces 13 101 12 [4,1,0,7,0,3,0,9,11,6,8,2] [] Required := by
  refine priced 5 [(1,p 0x1120e61e314824418818c2)] ?_
  decide +kernel

theorem step163162 : Forces 13 101 11 [4,1,0,7,0,3,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step249790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249791⟩, True.intro⟩, step249792⟩, True.intro⟩, step249793⟩, True.intro⟩, step249794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97314 : Forces 13 101 10 [4,1,0,7,0,3,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163162
  decide +kernel

theorem step97315 : Forces 13 101 10 [4,1,0,7,0,3,0,0,9,6,8,2] [] Required := by
  refine priced 5001 [(135,p 0x65524e62239482c418820c2),(676,p 0x55120e61e314824418820c2),(135,p 0x44f1ce61a3148)] ?_
  decide +kernel

theorem step47429 : Forces 13 101 9 [4,1,0,7,0,3,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step97310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97311⟩, True.intro⟩, step97312⟩, True.intro⟩, step97313⟩, step97314⟩, step97315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20683 : Forces 13 101 8 [4,1,0,7,0,3,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step47423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47424⟩, True.intro⟩, step47425⟩, True.intro⟩, step47426⟩, step47427⟩, step47428⟩, True.intro⟩, step47429⟩, True.intro⟩
  decide +kernel

theorem step47430 : Forces 13 101 9 [4,1,0,0,7,3,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step47431 : Forces 13 101 9 [4,1,8,0,7,3,0,0,0,6,0,2] [] Required := by
  refine priced 10004 [(698,p 0x64c5a8cb2a92730839478c41862083102),(930,p 0x3262d45513c73982108),(349,p 0x316b2689e39cc),(116,p 0x9a239ce),(349,p 0x2239ce)] ?_
  decide +kernel

theorem step47432 : Forces 13 101 9 [4,1,0,8,7,3,0,0,0,6,0,2] [] Required := by
  refine priced 10003 [(556,p 0x64c5a8cb2a92730839441c834618830c2),(370,p 0x64c5a8caa990730839439c82c518828c2),(185,p 0x19316a2a89e39cc),(370,p 0x64c5a8aa239ce),(186,p 0x64c5a89a239ce)] ?_
  decide +kernel

theorem step47433 : Forces 13 101 9 [4,1,0,0,7,3,8,0,0,6,0,2] [] Required := by
  refine priced 9998 [(256,p 0x64c5a8cb2620e2d061482913c718838c2),(257,p 0x64c5a8caa4a0e210610828f24418820c2),(256,p 0x3262d4655250710830f24418820c2),(1026,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step97316 : Forces 13 101 10 [4,1,0,0,7,3,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97317 : Forces 13 101 10 [4,1,9,0,7,3,0,8,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step97318 : Forces 13 101 10 [4,1,0,9,7,3,0,8,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97319 : Forces 13 101 10 [4,1,0,0,7,3,9,8,0,6,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97320 : Forces 13 101 10 [4,1,0,0,7,3,0,8,9,6,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step346799 : Forces 13 101 13 [4,1,0,0,7,3,0,8,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step346800 : Forces 13 101 13 [4,1,12,0,7,3,0,8,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346801 : Forces 13 101 13 [4,1,0,12,7,3,0,8,0,6,9,2] [] Required := by
  refine priced 125 [(8,p 0x64c4a0a94730939441c834618830c2),(2,p 0x64c4a0990730839439c834618830c2),(1,p 0x2a4a5044839839ca24418818c2)] ?_
  decide +kernel

theorem step346802 : Forces 13 101 13 [4,1,0,0,7,3,12,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step346803 : Forces 13 101 13 [4,1,0,0,7,3,0,8,12,6,9,2] [] Required := by
  refine priced 10002 [(513,p 0x1524e610728f34618830c2),(769,p 0x1120e60e728d1c318818c2),(513,p 0x78e730b1c318818c2)] ?_
  decide +kernel

theorem step249795 : Forces 13 101 12 [4,1,0,0,7,3,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step346799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346800⟩, step346801⟩, True.intro⟩, True.intro⟩, step346802⟩, True.intro⟩, step346803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163163 : Forces 13 101 11 [4,1,0,0,7,3,0,8,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step249795
  decide +kernel

theorem step97321 : Forces 13 101 10 [4,1,0,0,7,3,0,8,0,6,9,2] [] Required := by
  refine advance 4 6 ?_ step163163
  decide +kernel

theorem step47434 : Forces 13 101 9 [4,1,0,0,7,3,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step97316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97317⟩, step97318⟩, True.intro⟩, True.intro⟩, step97319⟩, True.intro⟩, step97320⟩, True.intro⟩, step97321⟩, True.intro⟩
  decide +kernel

theorem step47435 : Forces 13 101 9 [4,1,0,0,7,3,0,0,8,6,0,2] [] Required := by
  refine priced 10000 [(526,p 0x64c5a862d265528e612728f34618830c2),(263,p 0x64c5a862d255120e60e728d24418818c2),(264,p 0x64c5a862d254f1ce60e728d1c318818c2),(263,p 0x64c5a862d24cf1ce60e728d1c318818c2),(263,p 0x3262d44cf1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step47436 : Forces 13 101 9 [4,1,0,0,7,3,0,0,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step20684 : Forces 13 101 8 [4,1,0,0,7,3,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step47430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47431⟩, step47432⟩, True.intro⟩, True.intro⟩, step47433⟩, step47434⟩, step47435⟩, True.intro⟩, step47436⟩, True.intro⟩
  decide +kernel

theorem step20685 : Forces 13 101 8 [4,1,0,0,0,3,7,0,0,6,0,2] [] Required := by
  refine priced 10002 [(625,p 0xc98b51954941c420c44f24418820c2),(313,p 0xc98b51954941c420c3cd24418820c2),(312,p 0xc98b5194c941c420c3cd24418820c2),(313,p 0xc98b5154c841c420c3cd24418818c2),(312,p 0xc98b51544841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step47437 : Forces 13 101 9 [4,1,0,0,0,3,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47438 : Forces 13 101 9 [4,1,8,0,0,3,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(192,p 0x64c5a8c98941528e62278c41862083102),(193,p 0x64c5a8a94941120e61e58841842082102),(1153,p 0x64c5a8a94941120e61a58841842082102),(770,p 0x64c5a8a9294111ce61a2108),(1730,p 0x294a)] ?_
  decide +kernel

theorem step97322 : Forces 13 101 10 [4,1,0,8,0,3,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97323 : Forces 13 101 10 [4,1,9,8,0,3,0,7,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step97324 : Forces 13 101 10 [4,1,0,8,9,3,0,7,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97325 : Forces 13 101 10 [4,1,0,8,0,3,9,7,0,6,0,2] [] Required := by
  refine priced 9998 [(526,p 0x3262d464c4a05a4e292622414834618828c2),(351,p 0x19316a2e525025271e314824418820c2),(351,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step97326 : Forces 13 101 10 [4,1,0,8,0,3,0,7,9,6,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step163164 : Forces 13 101 11 [4,1,0,8,0,3,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163165 : Forces 13 101 11 [4,1,10,8,0,3,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163166 : Forces 13 101 11 [4,1,0,8,10,3,0,7,0,6,9,2] [] Required := by
  refine priced 10002 [(667,p 0x64c4a0a92730839441c834618830c2),(333,p 0x64a4a0890730739439c824418820c2),(333,p 0x29291e39cc)] ?_
  decide +kernel

theorem step163167 : Forces 13 101 11 [4,1,0,8,0,3,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step163168 : Forces 13 101 11 [4,1,0,8,0,3,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step97327 : Forces 13 101 10 [4,1,0,8,0,3,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step163164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163165⟩, True.intro⟩, step163166⟩, True.intro⟩, step163167⟩, True.intro⟩, step163168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47439 : Forces 13 101 9 [4,1,0,8,0,3,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step97322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97323⟩, True.intro⟩, step97324⟩, True.intro⟩, step97325⟩, True.intro⟩, step97326⟩, True.intro⟩, step97327⟩, True.intro⟩
  decide +kernel

theorem step97328 : Forces 13 101 10 [4,1,0,0,8,3,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97329 : Forces 13 101 10 [4,1,9,0,8,3,0,7,0,6,0,2] [] Required := by
  refine priced 9998 [(735,p 0x3262d464c4a0a92730839478c41862083102),(294,p 0xc5ac4a524473982108),(147,p 0x316b12948739c2108),(1471,p 0x18b5894a439ce),(147,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step97330 : Forces 13 101 10 [4,1,0,9,8,3,0,7,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97331 : Forces 13 101 10 [4,1,0,0,8,3,9,7,0,6,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97332 : Forces 13 101 10 [4,1,0,0,8,3,0,7,9,6,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step97333 : Forces 13 101 10 [4,1,0,0,8,3,0,7,0,6,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step47440 : Forces 13 101 9 [4,1,0,0,8,3,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step97328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97329⟩, step97330⟩, True.intro⟩, True.intro⟩, step97331⟩, True.intro⟩, step97332⟩, True.intro⟩, step97333⟩, True.intro⟩
  decide +kernel

theorem step47441 : Forces 13 101 9 [4,1,0,0,0,3,8,7,0,6,0,2] [] Required := by
  refine priced 9996 [(312,p 0x64c5a8c98940c49c624c4d13c718830c2),(235,p 0x64c5a8c94940949c4a4c44d24418820c2),(703,p 0x19316a2a4a503cb24418818c2),(234,p 0x19316a2a4a503491c318818c2),(547,p 0xc5ac2108)] ?_
  decide +kernel

theorem step47442 : Forces 13 101 9 [4,1,0,0,0,3,0,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97334 : Forces 13 101 10 [4,1,0,0,0,3,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97335 : Forces 13 101 10 [4,1,9,0,0,3,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step249796 : Forces 13 101 12 [4,1,0,9,0,3,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249797 : Forces 13 101 12 [4,1,11,9,0,3,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step249798 : Forces 13 101 12 [4,1,0,9,11,3,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step249799 : Forces 13 101 12 [4,1,0,9,0,3,11,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step249800 : Forces 13 101 12 [4,1,0,9,0,3,0,7,11,6,8,2] [] Required := by
  refine priced 5 [(1,p 0x1120e61e314824418818c2)] ?_
  decide +kernel

theorem step163169 : Forces 13 101 11 [4,1,0,9,0,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step249796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249797⟩, True.intro⟩, step249798⟩, True.intro⟩, step249799⟩, True.intro⟩, step249800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97336 : Forces 13 101 10 [4,1,0,9,0,3,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163169
  decide +kernel

theorem step249801 : Forces 13 101 12 [4,1,0,0,9,3,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249802 : Forces 13 101 12 [4,1,11,0,9,3,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step249803 : Forces 13 101 12 [4,1,0,11,9,3,0,7,0,6,8,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step249804 : Forces 13 101 12 [4,1,0,0,9,3,11,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step249805 : Forces 13 101 12 [4,1,0,0,9,3,0,7,11,6,8,2] [] Required := by
  refine priced 9996 [(45,p 0x172ce61272913c618830c2),(128,p 0x172ce610729134618830c2),(45,p 0x1528e610728f34618830c2),(21,p 0x1120e610728f34418820c2),(12,p 0x1120e610728d24418820c2),(907,p 0x1120e60e728d24418820c2),(21,p 0x1120e60e728d24318818c2),(317,p 0x1120e60e728d1c318818c2),(66,p 0x89073091c318818c2),(140,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step163170 : Forces 13 101 11 [4,1,0,0,9,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step249801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249802⟩, step249803⟩, True.intro⟩, True.intro⟩, step249804⟩, True.intro⟩, step249805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97337 : Forces 13 101 10 [4,1,0,0,9,3,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163170
  decide +kernel

theorem step97338 : Forces 13 101 10 [4,1,0,0,0,3,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step97339 : Forces 13 101 10 [4,1,0,0,0,3,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step47443 : Forces 13 101 9 [4,1,0,0,0,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step97334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97335⟩, step97336⟩, step97337⟩, True.intro⟩, step97338⟩, True.intro⟩, step97339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20686 : Forces 13 101 8 [4,1,0,0,0,3,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step47437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47438⟩, step47439⟩, step47440⟩, True.intro⟩, step47441⟩, True.intro⟩, step47442⟩, True.intro⟩, step47443⟩, True.intro⟩
  decide +kernel

theorem step20687 : Forces 13 101 8 [4,1,0,0,0,3,0,0,7,6,0,2] [] Required := by
  refine priced 10000 [(93,p 0xc98b50c5a4cb261cc54f34618830c2),(233,p 0xc98b50c5a4caa51cc4cf34618828c2),(497,p 0xc98b50c5a4aa641cc3cd24418820c2),(295,p 0xc98b50c5a4aa239cc3cd24418818c2),(155,p 0xc98b50c5a49a239cc3cd24418818c2),(171,p 0xc98b50c5a49a239cc3cb24418818c2),(78,p 0x64c5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step47444 : Forces 13 101 9 [4,1,0,0,0,3,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47445 : Forces 13 101 9 [4,1,8,0,0,3,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47446 : Forces 13 101 9 [4,1,0,8,0,3,0,0,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(833,p 0x113c7398314a),(833,p 0x4210)] ?_
  decide +kernel

theorem step47447 : Forces 13 101 9 [4,1,0,0,8,3,0,0,0,6,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x1955120e60e728d24418818c2),(1428,p 0x4d13c739858e18c4)] ?_
  decide +kernel

theorem step47448 : Forces 13 101 9 [4,1,0,0,0,3,8,0,0,6,7,2] [] Required := by
  refine priced 9999 [(1304,p 0x1954841c420c3cd24418820c2),(435,p 0x1544841c420c3491c318818c2),(435,p 0x4d121071a48e18c4),(869,p 0x1321081a2108),(435,p 0x84202108)] ?_
  decide +kernel

theorem step163171 : Forces 13 101 11 [4,1,0,0,0,3,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step163172 : Forces 13 101 11 [4,1,10,0,0,3,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step249806 : Forces 13 101 12 [4,1,0,10,0,3,0,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249807 : Forces 13 101 12 [4,1,11,10,0,3,0,8,0,6,7,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step346804 : Forces 13 101 13 [4,1,0,10,11,3,0,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step346805 : Forces 13 101 13 [4,1,12,10,11,3,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step346806 : Forces 13 101 13 [4,1,0,10,11,3,12,8,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step346807 : Forces 13 101 13 [4,1,0,10,11,3,0,8,12,6,7,2] [] Required := by
  refine priced 9996 [(45,p 0xb96730939441c83c618830c2),(128,p 0xb96730839441c834618830c2),(45,p 0xa94730839439c834618830c2),(21,p 0x890730839439c834418820c2),(12,p 0x44839841ca24418820c2),(907,p 0x44839839ca24418820c2),(21,p 0x44839839ca24318818c2),(317,p 0x44839839ca1c318818c2),(66,p 0x2241cc1c318818c2),(140,p 0x1e39cc1c318818c2)] ?_
  decide +kernel

theorem step249808 : Forces 13 101 12 [4,1,0,10,11,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step346804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346806⟩, True.intro⟩, step346807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346808 : Forces 13 101 13 [4,1,0,10,0,3,11,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346809 : Forces 13 101 13 [4,1,12,10,0,3,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step346810 : Forces 13 101 13 [4,1,0,10,12,3,11,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step346811 : Forces 13 101 13 [4,1,0,10,0,3,11,8,12,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step249809 : Forces 13 101 12 [4,1,0,10,0,3,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step346808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346809⟩, True.intro⟩, step346810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249810 : Forces 13 101 12 [4,1,0,10,0,3,0,8,11,6,7,2] [] Required := by
  refine priced 5 [(1,p 0x1120e61e314824418818c2)] ?_
  decide +kernel

theorem step163173 : Forces 13 101 11 [4,1,0,10,0,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step249806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249807⟩, True.intro⟩, step249808⟩, True.intro⟩, step249809⟩, True.intro⟩, step249810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163174 : Forces 13 101 11 [4,1,0,0,10,3,0,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step163175 : Forces 13 101 11 [4,1,0,0,0,3,10,8,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step163176 : Forces 13 101 11 [4,1,0,0,0,3,0,8,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97340 : Forces 13 101 10 [4,1,0,0,0,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step163171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163172⟩, step163173⟩, step163174⟩, True.intro⟩, step163175⟩, True.intro⟩, step163176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47449 : Forces 13 101 9 [4,1,0,0,0,3,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step97340
  decide +kernel

theorem step47450 : Forces 13 101 9 [4,1,0,0,0,3,0,0,8,6,7,2] [] Required := by
  refine priced 9 [(1,p 0xaa641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20688 : Forces 13 101 8 [4,1,0,0,0,3,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step47444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47445⟩, step47446⟩, step47447⟩, True.intro⟩, step47448⟩, step47449⟩, step47450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9245 : Forces 13 101 7 [4,1,0,0,0,3,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step20681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20682⟩, step20683⟩, step20684⟩, True.intro⟩, step20685⟩, step20686⟩, step20687⟩, True.intro⟩, step20688⟩, True.intro⟩
  decide +kernel

theorem step20689 : Forces 13 101 8 [4,1,0,0,0,3,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20690 : Forces 13 101 8 [4,1,7,0,0,3,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

end Pure13L101
