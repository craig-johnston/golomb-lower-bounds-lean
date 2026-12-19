import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10509 : Forces 13 101 8 [1,2,0,0,0,6,0,0,0,4,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10510 : Forces 13 101 8 [1,2,7,0,0,6,0,0,0,4,0,5] [] Required := by
  refine priced 10002 [(417,p 0xc98b51965528e62278c41862083102),(416,p 0xc98b51955120e61e68841842082102),(278,p 0x64c5a8aa6890730f24420c2104),(139,p 0x3262d45534483987922106),(486,p 0x3262d45513c73986922106),(139,p 0x3262d45513c7398314a),(625,p 0x4210)] ?_
  decide +kernel

theorem step22410 : Forces 13 101 9 [1,2,0,7,0,6,0,0,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step22411 : Forces 13 101 9 [1,2,8,7,0,6,0,0,0,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step22412 : Forces 13 101 9 [1,2,0,7,8,6,0,0,0,4,0,5] [] Required := by
  refine priced 10002 [(526,p 0x64c5a8cb2b94730839441c834618830c2),(176,p 0x64c5a8caa890730739439c82c518828c2),(351,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step22413 : Forces 13 101 9 [1,2,0,7,0,6,8,0,0,4,0,5] [] Required := by
  refine priced 9997 [(333,p 0x64c5a8cb25a0e290622414834618830c2),(334,p 0x64c5a8caa4a0e21061e394824418820c2),(666,p 0x64c5a8baa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step22414 : Forces 13 101 9 [1,2,0,7,0,6,0,8,0,4,0,5] [] Required := by
  refine priced 10003 [(439,p 0x64c5a8c98941728e622414834618830c2),(87,p 0x64c5a8c96941320e61e314824418820c2),(351,p 0x64c5a8b94941320e61e314824418820c2),(88,p 0x64c5a8b94941120e61e314824418820c2),(175,p 0x64c5a8a94941120e61e314824418820c2),(88,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step22415 : Forces 13 101 9 [1,2,0,7,0,6,0,0,8,4,0,5] [] Required := by
  refine priced 4998 [(111,p 0x64c5a862d26592ce62a414834618830c2),(111,p 0x64c5a862d25d524e61e394824418820c2),(500,p 0x64c5a862d25511ce61e314824418820c2)] ?_
  decide +kernel

theorem step50393 : Forces 13 101 10 [1,2,0,7,0,6,0,0,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50394 : Forces 13 101 10 [1,2,9,7,0,6,0,0,0,4,8,5] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50395 : Forces 13 101 10 [1,2,0,7,9,6,0,0,0,4,8,5] [] Required := by
  refine priced 10003 [(556,p 0xcb2a94730839441c834618830c2),(555,p 0xcaa890730739439c824418820c2)] ?_
  decide +kernel

theorem step101045 : Forces 13 101 11 [1,2,0,7,0,6,9,0,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step101046 : Forces 13 101 11 [1,2,10,7,0,6,9,0,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101047 : Forces 13 101 11 [1,2,0,7,10,6,9,0,0,4,8,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step165943 : Forces 13 101 12 [1,2,0,7,0,6,9,10,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165944 : Forces 13 101 12 [1,2,11,7,0,6,9,10,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165945 : Forces 13 101 12 [1,2,0,7,11,6,9,10,0,4,8,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step165946 : Forces 13 101 12 [1,2,0,7,0,6,9,10,11,4,8,5] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step101048 : Forces 13 101 11 [1,2,0,7,0,6,9,10,0,4,8,5] [] Required := by
  refine splitGap ?_ step165943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165944⟩, True.intro⟩, step165945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101049 : Forces 13 101 11 [1,2,0,7,0,6,9,0,10,4,8,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step50396 : Forces 13 101 10 [1,2,0,7,0,6,9,0,0,4,8,5] [] Required := by
  refine splitGap ?_ step101045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101046⟩, True.intro⟩, step101047⟩, True.intro⟩, True.intro⟩, step101048⟩, step101049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101050 : Forces 13 101 11 [1,2,0,7,0,6,0,9,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101051 : Forces 13 101 11 [1,2,10,7,0,6,0,9,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101052 : Forces 13 101 11 [1,2,0,7,10,6,0,9,0,4,8,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step165947 : Forces 13 101 12 [1,2,0,7,0,6,10,9,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165948 : Forces 13 101 12 [1,2,11,7,0,6,10,9,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165949 : Forces 13 101 12 [1,2,0,7,11,6,10,9,0,4,8,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step165950 : Forces 13 101 12 [1,2,0,7,0,6,10,9,11,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step101053 : Forces 13 101 11 [1,2,0,7,0,6,10,9,0,4,8,5] [] Required := by
  refine splitGap ?_ step165947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165948⟩, True.intro⟩, step165949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101054 : Forces 13 101 11 [1,2,0,7,0,6,0,9,10,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50397 : Forces 13 101 10 [1,2,0,7,0,6,0,9,0,4,8,5] [] Required := by
  refine splitGap ?_ step101050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101051⟩, True.intro⟩, step101052⟩, True.intro⟩, step101053⟩, True.intro⟩, step101054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50398 : Forces 13 101 10 [1,2,0,7,0,6,0,0,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22416 : Forces 13 101 9 [1,2,0,7,0,6,0,0,0,4,8,5] [] Required := by
  refine splitGap ?_ step50393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50394⟩, True.intro⟩, step50395⟩, True.intro⟩, step50396⟩, step50397⟩, step50398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10511 : Forces 13 101 8 [1,2,0,7,0,6,0,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step22410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22411⟩, True.intro⟩, step22412⟩, True.intro⟩, step22413⟩, step22414⟩, step22415⟩, True.intro⟩, step22416⟩, True.intro⟩
  decide +kernel

theorem step22417 : Forces 13 101 9 [1,2,0,0,7,6,0,0,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step22418 : Forces 13 101 9 [1,2,8,0,7,6,0,0,0,4,0,5] [] Required := by
  refine priced 9999 [(769,p 0x64c5a8caea92730839478c41862083102),(1154,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step22419 : Forces 13 101 9 [1,2,0,8,7,6,0,0,0,4,0,5] [] Required := by
  refine priced 10002 [(526,p 0x64c5a8cb2b94730839441c834618830c2),(176,p 0x64c5a8caa890730739439c82c518828c2),(351,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step22420 : Forces 13 101 9 [1,2,0,0,7,6,8,0,0,4,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step50399 : Forces 13 101 10 [1,2,0,0,7,6,0,8,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50400 : Forces 13 101 10 [1,2,9,0,7,6,0,8,0,4,0,5] [] Required := by
  refine priced 10004 [(667,p 0x3262d464c4a0a92730839478c41862083102),(666,p 0x19316a2a4a504473982108),(667,p 0x192d6a12948839c2108)] ?_
  decide +kernel

theorem step50401 : Forces 13 101 10 [1,2,0,9,7,6,0,8,0,4,0,5] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step50402 : Forces 13 101 10 [1,2,0,0,7,6,9,8,0,4,0,5] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a05a4e292612929134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step50403 : Forces 13 101 10 [1,2,0,0,7,6,0,8,9,4,0,5] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step50404 : Forces 13 101 10 [1,2,0,0,7,6,0,8,0,4,9,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step22421 : Forces 13 101 9 [1,2,0,0,7,6,0,8,0,4,0,5] [] Required := by
  refine splitGap ?_ step50399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50400⟩, step50401⟩, True.intro⟩, True.intro⟩, step50402⟩, True.intro⟩, step50403⟩, True.intro⟩, step50404⟩, True.intro⟩
  decide +kernel

theorem step22422 : Forces 13 101 9 [1,2,0,0,7,6,0,0,8,4,0,5] [] Required := by
  refine priced 40 [(2,p 0x64c5a862d265528e612728f34618830c2),(1,p 0x64c5a862d25511ce60e728d24318818c2),(2,p 0x64c5a85ad24d11ce60e728d1c318818c2),(2,p 0x19316a2678e730b1c318818c2)] ?_
  decide +kernel

theorem step22423 : Forces 13 101 9 [1,2,0,0,7,6,0,0,0,4,8,5] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step10512 : Forces 13 101 8 [1,2,0,0,7,6,0,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step22417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22418⟩, step22419⟩, True.intro⟩, True.intro⟩, step22420⟩, step22421⟩, step22422⟩, True.intro⟩, step22423⟩, True.intro⟩
  decide +kernel

theorem step22424 : Forces 13 101 9 [1,2,0,0,0,6,7,0,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step22425 : Forces 13 101 9 [1,2,8,0,0,6,7,0,0,4,0,5] [] Required := by
  refine priced 10001 [(275,p 0x64c5a8cae520e29062278e41862083102),(92,p 0x64c5a8caa4a0e21061e68841842082102),(321,p 0x64c5a8caa4a0e21061e58841842082102),(92,p 0x64c5a8ca64a0e21061e58841842082102),(504,p 0x64c5a8aa6420e21061e58841842082102),(1010,p 0x325ad455121071a2108)] ?_
  decide +kernel

theorem step22426 : Forces 13 101 9 [1,2,0,8,0,6,7,0,0,4,0,5] [] Required := by
  refine priced 9997 [(333,p 0x64c5a8cb25a0e290622414834618830c2),(334,p 0x64c5a8caa4a0e21061e394824418820c2),(666,p 0x64c5a8baa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step22427 : Forces 13 101 9 [1,2,0,0,8,6,7,0,0,4,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step50405 : Forces 13 101 10 [1,2,0,0,0,6,7,8,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step50406 : Forces 13 101 10 [1,2,9,0,0,6,7,8,0,4,0,5] [] Required := by
  refine priced 9997 [(197,p 0x3262d464c4a0624e2d262a88e41872083902),(66,p 0x3262d464b4a0524e29262258841842082102),(1119,p 0xc98b51529281e58841842082102),(723,p 0x3262d429291a2108)] ?_
  decide +kernel

theorem step50407 : Forces 13 101 10 [1,2,0,9,0,6,7,8,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50408 : Forces 13 101 10 [1,2,0,0,9,6,7,8,0,4,0,5] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step50409 : Forces 13 101 10 [1,2,0,0,0,6,7,8,9,4,0,5] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step50410 : Forces 13 101 10 [1,2,0,0,0,6,7,8,0,4,9,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step22428 : Forces 13 101 9 [1,2,0,0,0,6,7,8,0,4,0,5] [] Required := by
  refine splitGap ?_ step50405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50406⟩, step50407⟩, step50408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50409⟩, True.intro⟩, step50410⟩, True.intro⟩
  decide +kernel

theorem step22429 : Forces 13 101 9 [1,2,0,0,0,6,7,0,8,4,0,5] [] Required := by
  refine priced 10004 [(167,p 0x64c5a862d264c41c5a0c5513c718838c2),(1000,p 0x64c5a862d254941c420c3cd24418820c2),(166,p 0x64c5a862d24c941c420c3cd24418820c2),(167,p 0x64c5a842103c91c318818c2),(500,p 0xb5ac294a)] ?_
  decide +kernel

theorem step22430 : Forces 13 101 9 [1,2,0,0,0,6,7,0,0,4,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step10513 : Forces 13 101 8 [1,2,0,0,0,6,7,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step22424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22425⟩, step22426⟩, step22427⟩, True.intro⟩, True.intro⟩, step22428⟩, step22429⟩, True.intro⟩, step22430⟩, True.intro⟩
  decide +kernel

theorem step22431 : Forces 13 101 9 [1,2,0,0,0,6,0,7,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22432 : Forces 13 101 9 [1,2,8,0,0,6,0,7,0,4,0,5] [] Required := by
  refine priced 10002 [(556,p 0x64c5a8c98941524e62268c41862083102),(277,p 0x64c5a8a94941120e61e58841842082102),(278,p 0x64c5a8a94941120e61a48841842082102),(833,p 0x64c5a899294111ce61a2108)] ?_
  decide +kernel

theorem step22433 : Forces 13 101 9 [1,2,0,8,0,6,0,7,0,4,0,5] [] Required := by
  refine priced 10003 [(439,p 0x64c5a8c98941728e622414834618830c2),(87,p 0x64c5a8c96941320e61e314824418820c2),(351,p 0x64c5a8b94941320e61e314824418820c2),(88,p 0x64c5a8b94941120e61e314824418820c2),(175,p 0x64c5a8a94941120e61e314824418820c2),(88,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step50411 : Forces 13 101 10 [1,2,0,0,8,6,0,7,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50412 : Forces 13 101 10 [1,2,9,0,8,6,0,7,0,4,0,5] [] Required := by
  refine priced 10004 [(667,p 0x3262d464c4a0a92730839478c41862083102),(666,p 0x19316a2a4a504473982108),(667,p 0x192d6a12948839c2108)] ?_
  decide +kernel

theorem step50413 : Forces 13 101 10 [1,2,0,9,8,6,0,7,0,4,0,5] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step50414 : Forces 13 101 10 [1,2,0,0,8,6,9,7,0,4,0,5] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a05a4e292612929134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step50415 : Forces 13 101 10 [1,2,0,0,8,6,0,7,9,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step50416 : Forces 13 101 10 [1,2,0,0,8,6,0,7,0,4,9,5] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step22434 : Forces 13 101 9 [1,2,0,0,8,6,0,7,0,4,0,5] [] Required := by
  refine splitGap ?_ step50411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50412⟩, step50413⟩, True.intro⟩, True.intro⟩, step50414⟩, True.intro⟩, step50415⟩, True.intro⟩, step50416⟩, True.intro⟩
  decide +kernel

theorem step50417 : Forces 13 101 10 [1,2,0,0,0,6,8,7,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step50418 : Forces 13 101 10 [1,2,9,0,0,6,8,7,0,4,0,5] [] Required := by
  refine priced 9997 [(197,p 0x3262d464c4a0624e2d262a88e41872083902),(66,p 0x3262d464b4a0524e29262258841842082102),(1119,p 0xc98b51529281e58841842082102),(723,p 0x3262d429291a2108)] ?_
  decide +kernel

theorem step50419 : Forces 13 101 10 [1,2,0,9,0,6,8,7,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50420 : Forces 13 101 10 [1,2,0,0,9,6,8,7,0,4,0,5] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step50421 : Forces 13 101 10 [1,2,0,0,0,6,8,7,9,4,0,5] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step50422 : Forces 13 101 10 [1,2,0,0,0,6,8,7,0,4,9,5] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step22435 : Forces 13 101 9 [1,2,0,0,0,6,8,7,0,4,0,5] [] Required := by
  refine splitGap ?_ step50417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50418⟩, step50419⟩, step50420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50421⟩, True.intro⟩, step50422⟩, True.intro⟩
  decide +kernel

theorem step22436 : Forces 13 101 9 [1,2,0,0,0,6,0,7,8,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50423 : Forces 13 101 10 [1,2,0,0,0,6,0,7,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50424 : Forces 13 101 10 [1,2,9,0,0,6,0,7,0,4,8,5] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step101055 : Forces 13 101 11 [1,2,0,9,0,6,0,7,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101056 : Forces 13 101 11 [1,2,10,9,0,6,0,7,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step165951 : Forces 13 101 12 [1,2,0,9,10,6,0,7,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step165952 : Forces 13 101 12 [1,2,11,9,10,6,0,7,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165953 : Forces 13 101 12 [1,2,0,9,10,6,11,7,0,4,8,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step165954 : Forces 13 101 12 [1,2,0,9,10,6,0,7,11,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step101057 : Forces 13 101 11 [1,2,0,9,10,6,0,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step165951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165953⟩, True.intro⟩, step165954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101058 : Forces 13 101 11 [1,2,0,9,0,6,10,7,0,4,8,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step101059 : Forces 13 101 11 [1,2,0,9,0,6,0,7,10,4,8,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step50425 : Forces 13 101 10 [1,2,0,9,0,6,0,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step101055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101056⟩, True.intro⟩, step101057⟩, True.intro⟩, step101058⟩, True.intro⟩, step101059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101060 : Forces 13 101 11 [1,2,0,0,9,6,0,7,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101061 : Forces 13 101 11 [1,2,10,0,9,6,0,7,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step165955 : Forces 13 101 12 [1,2,0,10,9,6,0,7,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step165956 : Forces 13 101 12 [1,2,11,10,9,6,0,7,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165957 : Forces 13 101 12 [1,2,0,10,9,6,11,7,0,4,8,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step165958 : Forces 13 101 12 [1,2,0,10,9,6,0,7,11,4,8,5] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step101062 : Forces 13 101 11 [1,2,0,10,9,6,0,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step165955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165957⟩, True.intro⟩, step165958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101063 : Forces 13 101 11 [1,2,0,0,9,6,10,7,0,4,8,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step101064 : Forces 13 101 11 [1,2,0,0,9,6,0,7,10,4,8,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step50426 : Forces 13 101 10 [1,2,0,0,9,6,0,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step101060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101061⟩, step101062⟩, True.intro⟩, True.intro⟩, step101063⟩, True.intro⟩, step101064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101065 : Forces 13 101 11 [1,2,0,0,0,6,9,7,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step101066 : Forces 13 101 11 [1,2,10,0,0,6,9,7,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step165959 : Forces 13 101 12 [1,2,0,10,0,6,9,7,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165960 : Forces 13 101 12 [1,2,11,10,0,6,9,7,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165961 : Forces 13 101 12 [1,2,0,10,11,6,9,7,0,4,8,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step165962 : Forces 13 101 12 [1,2,0,10,0,6,9,7,11,4,8,5] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step101067 : Forces 13 101 11 [1,2,0,10,0,6,9,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step165959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165960⟩, True.intro⟩, step165961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101068 : Forces 13 101 11 [1,2,0,0,10,6,9,7,0,4,8,5] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step101069 : Forces 13 101 11 [1,2,0,0,0,6,9,7,10,4,8,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step50427 : Forces 13 101 10 [1,2,0,0,0,6,9,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step101065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101066⟩, step101067⟩, step101068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50428 : Forces 13 101 10 [1,2,0,0,0,6,0,7,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22437 : Forces 13 101 9 [1,2,0,0,0,6,0,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step50423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50424⟩, step50425⟩, step50426⟩, True.intro⟩, step50427⟩, True.intro⟩, step50428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10514 : Forces 13 101 8 [1,2,0,0,0,6,0,7,0,4,0,5] [] Required := by
  refine splitGap ?_ step22431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22432⟩, step22433⟩, step22434⟩, True.intro⟩, step22435⟩, True.intro⟩, step22436⟩, True.intro⟩, step22437⟩, True.intro⟩
  decide +kernel

theorem step10515 : Forces 13 101 8 [1,2,0,0,0,6,0,0,7,4,0,5] [] Required := by
  refine priced 9999 [(238,p 0xc98b50c5a4caa51cc4cf34618830c2),(79,p 0xc98b50c5a4caa51cc4cf34418820c2),(900,p 0xc98b50c5a4aa241cc3cd24418820c2),(212,p 0xc98b50c5a4aa241cc3cd1c318818c2),(158,p 0xc98b50b5a499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step22438 : Forces 13 101 9 [1,2,0,0,0,6,0,0,0,4,7,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22439 : Forces 13 101 9 [1,2,8,0,0,6,0,0,0,4,7,5] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step22440 : Forces 13 101 9 [1,2,0,8,0,6,0,0,0,4,7,5] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step50429 : Forces 13 101 10 [1,2,0,0,8,6,0,0,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step50430 : Forces 13 101 10 [1,2,9,0,8,6,0,0,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step101070 : Forces 13 101 11 [1,2,0,9,8,6,0,0,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step101071 : Forces 13 101 11 [1,2,10,9,8,6,0,0,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101072 : Forces 13 101 11 [1,2,0,9,8,6,10,0,0,4,7,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step349173 : Forces 13 101 14 [1,2,0,9,8,6,0,10,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349174 : Forces 13 101 14 [1,2,13,9,8,6,0,10,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349175 : Forces 13 101 14 [1,2,0,9,8,6,13,10,0,4,7,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step349176 : Forces 13 101 14 [1,2,0,9,8,6,0,10,13,4,7,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step253306 : Forces 13 101 13 [1,2,0,9,8,6,0,10,0,4,7,5] [] Required := by
  refine splitGap ?_ step349173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349175⟩, True.intro⟩, step349176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165963 : Forces 13 101 12 [1,2,0,9,8,6,0,10,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253306
  decide +kernel

theorem step101073 : Forces 13 101 11 [1,2,0,9,8,6,0,10,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165963
  decide +kernel

theorem step101074 : Forces 13 101 11 [1,2,0,9,8,6,0,0,10,4,7,5] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step50431 : Forces 13 101 10 [1,2,0,9,8,6,0,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step101070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101072⟩, step101073⟩, step101074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50432 : Forces 13 101 10 [1,2,0,0,8,6,9,0,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step101075 : Forces 13 101 11 [1,2,0,0,8,6,0,9,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101076 : Forces 13 101 11 [1,2,10,0,8,6,0,9,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349177 : Forces 13 101 14 [1,2,0,10,8,6,0,9,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349178 : Forces 13 101 14 [1,2,13,10,8,6,0,9,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432241 : Forces 13 101 16 [1,2,0,10,8,6,13,9,0,4,7,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432242 : Forces 13 101 16 [1,2,15,10,8,6,13,9,0,4,7,5] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step432243 : Forces 13 101 16 [1,2,0,10,8,6,13,9,15,4,7,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step404044 : Forces 13 101 15 [1,2,0,10,8,6,13,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step432241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349179 : Forces 13 101 14 [1,2,0,10,8,6,13,9,0,4,7,5] [] Required := by
  refine advance 4 6 ?_ step404044
  decide +kernel

theorem step349180 : Forces 13 101 14 [1,2,0,10,8,6,0,9,13,4,7,5] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step253307 : Forces 13 101 13 [1,2,0,10,8,6,0,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step349177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349179⟩, True.intro⟩, step349180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165964 : Forces 13 101 12 [1,2,0,10,8,6,0,9,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253307
  decide +kernel

theorem step101077 : Forces 13 101 11 [1,2,0,10,8,6,0,9,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165964
  decide +kernel

theorem step101078 : Forces 13 101 11 [1,2,0,0,8,6,10,9,0,4,7,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101079 : Forces 13 101 11 [1,2,0,0,8,6,0,9,10,4,7,5] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step50433 : Forces 13 101 10 [1,2,0,0,8,6,0,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step101075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101076⟩, step101077⟩, True.intro⟩, True.intro⟩, step101078⟩, True.intro⟩, step101079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50434 : Forces 13 101 10 [1,2,0,0,8,6,0,0,9,4,7,5] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step22441 : Forces 13 101 9 [1,2,0,0,8,6,0,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step50429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50430⟩, step50431⟩, True.intro⟩, True.intro⟩, step50432⟩, step50433⟩, step50434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50435 : Forces 13 101 10 [1,2,0,0,0,6,8,0,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step50436 : Forces 13 101 10 [1,2,9,0,0,6,8,0,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step101080 : Forces 13 101 11 [1,2,0,9,0,6,8,0,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step101081 : Forces 13 101 11 [1,2,10,9,0,6,8,0,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101082 : Forces 13 101 11 [1,2,0,9,10,6,8,0,0,4,7,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step349181 : Forces 13 101 14 [1,2,0,9,0,6,8,10,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349182 : Forces 13 101 14 [1,2,13,9,0,6,8,10,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432244 : Forces 13 101 16 [1,2,0,9,13,6,8,10,0,4,7,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432245 : Forces 13 101 16 [1,2,15,9,13,6,8,10,0,4,7,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step432246 : Forces 13 101 16 [1,2,0,9,13,6,8,10,15,4,7,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step404045 : Forces 13 101 15 [1,2,0,9,13,6,8,10,0,4,7,5] [] Required := by
  refine splitGap ?_ step432244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349183 : Forces 13 101 14 [1,2,0,9,13,6,8,10,0,4,7,5] [] Required := by
  refine advance 5 7 ?_ step404045
  decide +kernel

theorem step349184 : Forces 13 101 14 [1,2,0,9,0,6,8,10,13,4,7,5] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step253308 : Forces 13 101 13 [1,2,0,9,0,6,8,10,0,4,7,5] [] Required := by
  refine splitGap ?_ step349181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349182⟩, True.intro⟩, step349183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165965 : Forces 13 101 12 [1,2,0,9,0,6,8,10,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253308
  decide +kernel

theorem step101083 : Forces 13 101 11 [1,2,0,9,0,6,8,10,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165965
  decide +kernel

theorem step101084 : Forces 13 101 11 [1,2,0,9,0,6,8,0,10,4,7,5] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step50437 : Forces 13 101 10 [1,2,0,9,0,6,8,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step101080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101081⟩, True.intro⟩, step101082⟩, True.intro⟩, True.intro⟩, step101083⟩, step101084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50438 : Forces 13 101 10 [1,2,0,0,9,6,8,0,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step101085 : Forces 13 101 11 [1,2,0,0,0,6,8,9,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step101086 : Forces 13 101 11 [1,2,10,0,0,6,8,9,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349185 : Forces 13 101 14 [1,2,0,10,0,6,8,9,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349186 : Forces 13 101 14 [1,2,13,10,0,6,8,9,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349187 : Forces 13 101 14 [1,2,0,10,13,6,8,9,0,4,7,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step349188 : Forces 13 101 14 [1,2,0,10,0,6,8,9,13,4,7,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step253309 : Forces 13 101 13 [1,2,0,10,0,6,8,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step349185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349186⟩, True.intro⟩, step349187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165966 : Forces 13 101 12 [1,2,0,10,0,6,8,9,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253309
  decide +kernel

theorem step101087 : Forces 13 101 11 [1,2,0,10,0,6,8,9,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165966
  decide +kernel

theorem step101088 : Forces 13 101 11 [1,2,0,0,10,6,8,9,0,4,7,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step101089 : Forces 13 101 11 [1,2,0,0,0,6,8,9,10,4,7,5] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step50439 : Forces 13 101 10 [1,2,0,0,0,6,8,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step101085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101086⟩, step101087⟩, step101088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50440 : Forces 13 101 10 [1,2,0,0,0,6,8,0,9,4,7,5] [] Required := by
  refine priced 10002 [(476,p 0x54941c420c3cd24418820c2),(953,p 0x4c941c420c3cd24418820c2),(476,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step22442 : Forces 13 101 9 [1,2,0,0,0,6,8,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step50435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50436⟩, step50437⟩, step50438⟩, True.intro⟩, True.intro⟩, step50439⟩, step50440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50441 : Forces 13 101 10 [1,2,0,0,0,6,0,8,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50442 : Forces 13 101 10 [1,2,9,0,0,6,0,8,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step101090 : Forces 13 101 11 [1,2,0,9,0,6,0,8,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101091 : Forces 13 101 11 [1,2,10,9,0,6,0,8,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101092 : Forces 13 101 11 [1,2,0,9,10,6,0,8,0,4,7,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step101093 : Forces 13 101 11 [1,2,0,9,0,6,10,8,0,4,7,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101094 : Forces 13 101 11 [1,2,0,9,0,6,0,8,10,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50443 : Forces 13 101 10 [1,2,0,9,0,6,0,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step101090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101091⟩, True.intro⟩, step101092⟩, True.intro⟩, step101093⟩, True.intro⟩, step101094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101095 : Forces 13 101 11 [1,2,0,0,9,6,0,8,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101096 : Forces 13 101 11 [1,2,10,0,9,6,0,8,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349189 : Forces 13 101 14 [1,2,0,10,9,6,0,8,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349190 : Forces 13 101 14 [1,2,13,10,9,6,0,8,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349191 : Forces 13 101 14 [1,2,0,10,9,6,13,8,0,4,7,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step349192 : Forces 13 101 14 [1,2,0,10,9,6,0,8,13,4,7,5] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step253310 : Forces 13 101 13 [1,2,0,10,9,6,0,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step349189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349191⟩, True.intro⟩, step349192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165967 : Forces 13 101 12 [1,2,0,10,9,6,0,8,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253310
  decide +kernel

theorem step101097 : Forces 13 101 11 [1,2,0,10,9,6,0,8,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165967
  decide +kernel

theorem step101098 : Forces 13 101 11 [1,2,0,0,9,6,10,8,0,4,7,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101099 : Forces 13 101 11 [1,2,0,0,9,6,0,8,10,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step50444 : Forces 13 101 10 [1,2,0,0,9,6,0,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step101095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101096⟩, step101097⟩, True.intro⟩, True.intro⟩, step101098⟩, True.intro⟩, step101099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101100 : Forces 13 101 11 [1,2,0,0,0,6,9,8,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step101101 : Forces 13 101 11 [1,2,10,0,0,6,9,8,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349193 : Forces 13 101 14 [1,2,0,10,0,6,9,8,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349194 : Forces 13 101 14 [1,2,13,10,0,6,9,8,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349195 : Forces 13 101 14 [1,2,0,10,13,6,9,8,0,4,7,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step349196 : Forces 13 101 14 [1,2,0,10,0,6,9,8,13,4,7,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step253311 : Forces 13 101 13 [1,2,0,10,0,6,9,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step349193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349194⟩, True.intro⟩, step349195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165968 : Forces 13 101 12 [1,2,0,10,0,6,9,8,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253311
  decide +kernel

theorem step101102 : Forces 13 101 11 [1,2,0,10,0,6,9,8,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165968
  decide +kernel

theorem step101103 : Forces 13 101 11 [1,2,0,0,10,6,9,8,0,4,7,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step101104 : Forces 13 101 11 [1,2,0,0,0,6,9,8,10,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step50445 : Forces 13 101 10 [1,2,0,0,0,6,9,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step101100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101101⟩, step101102⟩, step101103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50446 : Forces 13 101 10 [1,2,0,0,0,6,0,8,9,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22443 : Forces 13 101 9 [1,2,0,0,0,6,0,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step50441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50442⟩, step50443⟩, step50444⟩, True.intro⟩, step50445⟩, True.intro⟩, step50446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22444 : Forces 13 101 9 [1,2,0,0,0,6,0,0,8,4,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step10516 : Forces 13 101 8 [1,2,0,0,0,6,0,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step22438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22439⟩, step22440⟩, step22441⟩, True.intro⟩, step22442⟩, step22443⟩, step22444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4216 : Forces 13 101 7 [1,2,0,0,0,6,0,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step10509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10510⟩, step10511⟩, step10512⟩, True.intro⟩, step10513⟩, step10514⟩, step10515⟩, True.intro⟩, step10516⟩, True.intro⟩
  decide +kernel

theorem step10517 : Forces 13 101 8 [1,2,0,0,0,0,6,0,0,4,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10518 : Forces 13 101 8 [1,2,7,0,0,0,6,0,0,4,0,5] [] Required := by
  refine priced 10001 [(741,p 0xc98b51954a41c8a268a41852082902),(370,p 0xc98b51754941c89e58841842082102),(926,p 0xc98b51544841c79a2108)] ?_
  decide +kernel

end Pure13L101
