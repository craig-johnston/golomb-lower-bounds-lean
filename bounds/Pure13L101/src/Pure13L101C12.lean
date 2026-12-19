import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10261 : Forces 13 101 8 [1,2,0,0,0,4,0,0,0,6,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10262 : Forces 13 101 8 [1,2,7,0,0,4,0,0,0,6,0,5] [] Required := by
  refine priced 10002 [(417,p 0xc98b51965528e62278c41862083102),(416,p 0xc98b51955120e61e68841842082102),(278,p 0x64c5a8aa6890730f24420c2104),(139,p 0x3262d45534483987922106),(486,p 0x3262d45513c73986922106),(139,p 0x3262d45513c7398314a),(625,p 0x4210)] ?_
  decide +kernel

theorem step10263 : Forces 13 101 8 [1,2,0,7,0,4,0,0,0,6,0,5] [] Required := by
  refine priced 9997 [(333,p 0xc98b51965728e622414834618830c2),(334,p 0xc98b51955320e61e394824418820c2),(666,p 0xc98b51755120e61e314824418820c2)] ?_
  decide +kernel

theorem step21822 : Forces 13 101 9 [1,2,0,0,7,4,0,0,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step21823 : Forces 13 101 9 [1,2,8,0,7,4,0,0,0,6,0,5] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step21824 : Forces 13 101 9 [1,2,0,8,7,4,0,0,0,6,0,5] [] Required := by
  refine priced 10003 [(417,p 0x64c5a8cb2a94730839441c834618830c2),(833,p 0x3262d465544839839ca24418820c2),(417,p 0xc5ac89e39cc)] ?_
  decide +kernel

theorem step21825 : Forces 13 101 9 [1,2,0,0,7,4,8,0,0,6,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step21826 : Forces 13 101 9 [1,2,0,0,7,4,0,8,0,6,0,5] [] Required := by
  refine priced 9997 [(42,p 0x64c5a8c98941528e612729134618830c2),(633,p 0x64c5a8c98941528e612728f34618830c2),(42,p 0x64c5a8c96941524e610728f34618830c2),(169,p 0x64c5a8a92941120e60e728b1c318818c2),(295,p 0xc96b5094a478e73091c318818c2)] ?_
  decide +kernel

theorem step21827 : Forces 13 101 9 [1,2,0,0,7,4,0,0,8,6,0,5] [] Required := by
  refine priced 40 [(2,p 0x64c5a862d265528e612728f34618830c2),(1,p 0x64c5a862d25511ce60e728d24318818c2),(2,p 0x64c5a85ad24d11ce60e728d1c318818c2),(2,p 0x19316a2678e730b1c318818c2)] ?_
  decide +kernel

theorem step49415 : Forces 13 101 10 [1,2,0,0,7,4,0,0,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step49416 : Forces 13 101 10 [1,2,9,0,7,4,0,0,0,6,8,5] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step49417 : Forces 13 101 10 [1,2,0,9,7,4,0,0,0,6,8,5] [] Required := by
  refine priced 10002 [(556,p 0xcb2a92730839441c834618830c2),(555,p 0xcaa990730739439c824418820c2)] ?_
  decide +kernel

theorem step49418 : Forces 13 101 10 [1,2,0,0,7,4,9,0,0,6,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step100054 : Forces 13 101 11 [1,2,0,0,7,4,0,9,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100055 : Forces 13 101 11 [1,2,10,0,7,4,0,9,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100056 : Forces 13 101 11 [1,2,0,10,7,4,0,9,0,6,8,5] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b94730839441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step100057 : Forces 13 101 11 [1,2,0,0,7,4,10,9,0,6,8,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step100058 : Forces 13 101 11 [1,2,0,0,7,4,0,9,10,6,8,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step49419 : Forces 13 101 10 [1,2,0,0,7,4,0,9,0,6,8,5] [] Required := by
  refine splitGap ?_ step100054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100055⟩, step100056⟩, True.intro⟩, True.intro⟩, step100057⟩, True.intro⟩, step100058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49420 : Forces 13 101 10 [1,2,0,0,7,4,0,0,9,6,8,5] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step21828 : Forces 13 101 9 [1,2,0,0,7,4,0,0,0,6,8,5] [] Required := by
  refine splitGap ?_ step49415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49416⟩, step49417⟩, True.intro⟩, True.intro⟩, step49418⟩, step49419⟩, step49420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10264 : Forces 13 101 8 [1,2,0,0,7,4,0,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step21822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21823⟩, step21824⟩, True.intro⟩, True.intro⟩, step21825⟩, step21826⟩, step21827⟩, True.intro⟩, step21828⟩, True.intro⟩
  decide +kernel

theorem step21829 : Forces 13 101 9 [1,2,0,0,0,4,7,0,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step21830 : Forces 13 101 9 [1,2,8,0,0,4,7,0,0,6,0,5] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step21831 : Forces 13 101 9 [1,2,0,8,0,4,7,0,0,6,0,5] [] Required := by
  refine priced 10002 [(1250,p 0x64c5a8caa4a0e21061e394824418820c2),(417,p 0x64c5a8aa6420e21061e394824418820c2),(833,p 0xb5ac4210)] ?_
  decide +kernel

theorem step21832 : Forces 13 101 9 [1,2,0,0,8,4,7,0,0,6,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step21833 : Forces 13 101 9 [1,2,0,0,0,4,7,8,0,6,0,5] [] Required := by
  refine priced 10002 [(139,p 0x64c5a8c98940c49c624c5513c718838c2),(833,p 0x64c5a8b94940949c4a4c44d24418820c2),(417,p 0x19316a2a4a503cd24418820c2),(139,p 0x19316a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21834 : Forces 13 101 9 [1,2,0,0,0,4,7,0,8,6,0,5] [] Required := by
  refine priced 10004 [(167,p 0x64c5a862d264c41c5a0c5513c718838c2),(1000,p 0x64c5a862d254941c420c3cd24418820c2),(166,p 0x64c5a862d24c941c420c3cd24418820c2),(167,p 0x64c5a842103c91c318818c2),(500,p 0xb5ac294a)] ?_
  decide +kernel

theorem step49421 : Forces 13 101 10 [1,2,0,0,0,4,7,0,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step49422 : Forces 13 101 10 [1,2,9,0,0,4,7,0,0,6,8,5] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step49423 : Forces 13 101 10 [1,2,0,9,0,4,7,0,0,6,8,5] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e250622394824418820c2),(834,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step49424 : Forces 13 101 10 [1,2,0,0,9,4,7,0,0,6,8,5] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step100059 : Forces 13 101 11 [1,2,0,0,0,4,7,9,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step100060 : Forces 13 101 11 [1,2,10,0,0,4,7,9,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step253116 : Forces 13 101 13 [1,2,0,10,0,4,7,9,0,6,8,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253117 : Forces 13 101 13 [1,2,12,10,0,4,7,9,0,6,8,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253118 : Forces 13 101 13 [1,2,0,10,12,4,7,9,0,6,8,5] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step253119 : Forces 13 101 13 [1,2,0,10,0,4,7,9,12,6,8,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step165739 : Forces 13 101 12 [1,2,0,10,0,4,7,9,0,6,8,5] [] Required := by
  refine splitGap ?_ step253116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253117⟩, True.intro⟩, step253118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100061 : Forces 13 101 11 [1,2,0,10,0,4,7,9,0,6,8,5] [] Required := by
  refine advance 5 7 ?_ step165739
  decide +kernel

theorem step100062 : Forces 13 101 11 [1,2,0,0,10,4,7,9,0,6,8,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step100063 : Forces 13 101 11 [1,2,0,0,0,4,7,9,10,6,8,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step49425 : Forces 13 101 10 [1,2,0,0,0,4,7,9,0,6,8,5] [] Required := by
  refine splitGap ?_ step100059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100060⟩, step100061⟩, step100062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49426 : Forces 13 101 10 [1,2,0,0,0,4,7,0,9,6,8,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step21835 : Forces 13 101 9 [1,2,0,0,0,4,7,0,0,6,8,5] [] Required := by
  refine splitGap ?_ step49421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49422⟩, step49423⟩, step49424⟩, True.intro⟩, True.intro⟩, step49425⟩, step49426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10265 : Forces 13 101 8 [1,2,0,0,0,4,7,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step21829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21830⟩, step21831⟩, step21832⟩, True.intro⟩, True.intro⟩, step21833⟩, step21834⟩, True.intro⟩, step21835⟩, True.intro⟩
  decide +kernel

theorem step21836 : Forces 13 101 9 [1,2,0,0,0,4,0,7,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21837 : Forces 13 101 9 [1,2,8,0,0,4,0,7,0,6,0,5] [] Required := by
  refine priced 73 [(2,p 0x64c5a8c98941528e62278c41862083102),(2,p 0x64c5a8c94941120e61e68841842082102),(5,p 0x64c5a8b94941120e61e68841842082102),(2,p 0x64c5a8a92941120e61e2108),(3,p 0x19316a14948f1ce61a2108)] ?_
  decide +kernel

theorem step21838 : Forces 13 101 9 [1,2,0,8,0,4,0,7,0,6,0,5] [] Required := by
  refine priced 10003 [(439,p 0x64c5a8c98941728e622414834618830c2),(87,p 0x64c5a8c96941320e61e314824418820c2),(351,p 0x64c5a8b94941320e61e314824418820c2),(88,p 0x64c5a8b94941120e61e314824418820c2),(175,p 0x64c5a8a94941120e61e314824418820c2),(88,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step21839 : Forces 13 101 9 [1,2,0,0,8,4,0,7,0,6,0,5] [] Required := by
  refine priced 10003 [(702,p 0x64c5a8c98941528e610728f34618830c2),(351,p 0x64c5a8a92941120e60e728b1c318818c2),(175,p 0x3262d45494a088e73091c318818c2)] ?_
  decide +kernel

theorem step21840 : Forces 13 101 9 [1,2,0,0,0,4,8,7,0,6,0,5] [] Required := by
  refine priced 10002 [(139,p 0x64c5a8c98940c49c624c5513c718838c2),(833,p 0x64c5a8b94940949c4a4c44d24418820c2),(417,p 0x19316a2a4a503cd24418820c2),(139,p 0x19316a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21841 : Forces 13 101 9 [1,2,0,0,0,4,0,7,8,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49427 : Forces 13 101 10 [1,2,0,0,0,4,0,7,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49428 : Forces 13 101 10 [1,2,9,0,0,4,0,7,0,6,8,5] [] Required := by
  refine priced 10002 [(1429,p 0xa94941120e61a58841842082102),(714,p 0xa9294111ce61a2108),(2143,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step100064 : Forces 13 101 11 [1,2,0,9,0,4,0,7,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100065 : Forces 13 101 11 [1,2,10,9,0,4,0,7,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100066 : Forces 13 101 11 [1,2,0,9,10,4,0,7,0,6,8,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100067 : Forces 13 101 11 [1,2,0,9,0,4,10,7,0,6,8,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step100068 : Forces 13 101 11 [1,2,0,9,0,4,0,7,10,6,8,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49429 : Forces 13 101 10 [1,2,0,9,0,4,0,7,0,6,8,5] [] Required := by
  refine splitGap ?_ step100064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100065⟩, True.intro⟩, step100066⟩, True.intro⟩, step100067⟩, True.intro⟩, step100068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49430 : Forces 13 101 10 [1,2,0,0,9,4,0,7,0,6,8,5] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step49431 : Forces 13 101 10 [1,2,0,0,0,4,9,7,0,6,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step49432 : Forces 13 101 10 [1,2,0,0,0,4,0,7,9,6,8,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21842 : Forces 13 101 9 [1,2,0,0,0,4,0,7,0,6,8,5] [] Required := by
  refine splitGap ?_ step49427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49428⟩, step49429⟩, step49430⟩, True.intro⟩, step49431⟩, True.intro⟩, step49432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10266 : Forces 13 101 8 [1,2,0,0,0,4,0,7,0,6,0,5] [] Required := by
  refine splitGap ?_ step21836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21837⟩, step21838⟩, step21839⟩, True.intro⟩, step21840⟩, True.intro⟩, step21841⟩, True.intro⟩, step21842⟩, True.intro⟩
  decide +kernel

theorem step10267 : Forces 13 101 8 [1,2,0,0,0,4,0,0,7,6,0,5] [] Required := by
  refine priced 9999 [(238,p 0xc98b50c5a4caa51cc4cf34618830c2),(79,p 0xc98b50c5a4caa51cc4cf34418820c2),(900,p 0xc98b50c5a4aa241cc3cd24418820c2),(212,p 0xc98b50c5a4aa241cc3cd1c318818c2),(158,p 0xc98b50b5a499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step21843 : Forces 13 101 9 [1,2,0,0,0,4,0,0,0,6,7,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21844 : Forces 13 101 9 [1,2,8,0,0,4,0,0,0,6,7,5] [] Required := by
  refine priced 10002 [(1429,p 0x1955120e61e68841842082102),(1428,p 0x1344f1ce61a2108),(1429,p 0x4210)] ?_
  decide +kernel

theorem step49433 : Forces 13 101 10 [1,2,0,8,0,4,0,0,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49434 : Forces 13 101 10 [1,2,9,8,0,4,0,0,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49435 : Forces 13 101 10 [1,2,0,8,9,4,0,0,0,6,7,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step49436 : Forces 13 101 10 [1,2,0,8,0,4,9,0,0,6,7,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step100069 : Forces 13 101 11 [1,2,0,8,0,4,0,9,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100070 : Forces 13 101 11 [1,2,10,8,0,4,0,9,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100071 : Forces 13 101 11 [1,2,0,8,10,4,0,9,0,6,7,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step165740 : Forces 13 101 12 [1,2,0,8,0,4,10,9,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165741 : Forces 13 101 12 [1,2,11,8,0,4,10,9,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step165742 : Forces 13 101 12 [1,2,0,8,11,4,10,9,0,6,7,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step165743 : Forces 13 101 12 [1,2,0,8,0,4,10,9,11,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step100072 : Forces 13 101 11 [1,2,0,8,0,4,10,9,0,6,7,5] [] Required := by
  refine splitGap ?_ step165740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165741⟩, True.intro⟩, step165742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100073 : Forces 13 101 11 [1,2,0,8,0,4,0,9,10,6,7,5] [] Required := by
  refine priced 10002 [(278,p 0x1324e622394824418820c2),(1389,p 0x1120e61e314824418820c2),(277,p 0xf1ce61a3148)] ?_
  decide +kernel

theorem step49437 : Forces 13 101 10 [1,2,0,8,0,4,0,9,0,6,7,5] [] Required := by
  refine splitGap ?_ step100069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100070⟩, True.intro⟩, step100071⟩, True.intro⟩, step100072⟩, True.intro⟩, step100073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49438 : Forces 13 101 10 [1,2,0,8,0,4,0,0,9,6,7,5] [] Required := by
  refine priced 10000 [(1333,p 0x55120e61e314824418820c2),(667,p 0x55120e61e31481c318818c2)] ?_
  decide +kernel

theorem step21845 : Forces 13 101 9 [1,2,0,8,0,4,0,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step49433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49434⟩, True.intro⟩, step49435⟩, True.intro⟩, step49436⟩, step49437⟩, step49438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21846 : Forces 13 101 9 [1,2,0,0,8,4,0,0,0,6,7,5] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step21847 : Forces 13 101 9 [1,2,0,0,0,4,8,0,0,6,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step49439 : Forces 13 101 10 [1,2,0,0,0,4,0,8,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49440 : Forces 13 101 10 [1,2,9,0,0,4,0,8,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step100074 : Forces 13 101 11 [1,2,0,9,0,4,0,8,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100075 : Forces 13 101 11 [1,2,10,9,0,4,0,8,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100076 : Forces 13 101 11 [1,2,0,9,10,4,0,8,0,6,7,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step100077 : Forces 13 101 11 [1,2,0,9,0,4,10,8,0,6,7,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step100078 : Forces 13 101 11 [1,2,0,9,0,4,0,8,10,6,7,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step49441 : Forces 13 101 10 [1,2,0,9,0,4,0,8,0,6,7,5] [] Required := by
  refine splitGap ?_ step100074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100075⟩, True.intro⟩, step100076⟩, True.intro⟩, step100077⟩, True.intro⟩, step100078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49442 : Forces 13 101 10 [1,2,0,0,9,4,0,8,0,6,7,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step49443 : Forces 13 101 10 [1,2,0,0,0,4,9,8,0,6,7,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step49444 : Forces 13 101 10 [1,2,0,0,0,4,0,8,9,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21848 : Forces 13 101 9 [1,2,0,0,0,4,0,8,0,6,7,5] [] Required := by
  refine splitGap ?_ step49439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49440⟩, step49441⟩, step49442⟩, True.intro⟩, step49443⟩, True.intro⟩, step49444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21849 : Forces 13 101 9 [1,2,0,0,0,4,0,0,8,6,7,5] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10268 : Forces 13 101 8 [1,2,0,0,0,4,0,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step21843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21844⟩, step21845⟩, step21846⟩, True.intro⟩, step21847⟩, step21848⟩, step21849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4102 : Forces 13 101 7 [1,2,0,0,0,4,0,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step10261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10262⟩, step10263⟩, step10264⟩, True.intro⟩, step10265⟩, step10266⟩, step10267⟩, True.intro⟩, step10268⟩, True.intro⟩
  decide +kernel

theorem step10269 : Forces 13 101 8 [1,2,0,0,0,4,0,0,0,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10270 : Forces 13 101 8 [1,2,7,0,0,4,0,0,0,0,6,5] [] Required := by
  refine priced 10000 [(1111,p 0x6574d120e61e68841842082102),(1111,p 0x194d33c73986922106),(1111,p 0x55344f1ce61a2108),(2223,p 0x264210)] ?_
  decide +kernel

theorem step21850 : Forces 13 101 9 [1,2,0,7,0,4,0,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step21851 : Forces 13 101 9 [1,2,8,7,0,4,0,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21852 : Forces 13 101 9 [1,2,0,7,8,4,0,0,0,0,6,5] [] Required := by
  refine priced 9999 [(526,p 0x32cb2a92730839441c834618830c2),(176,p 0x32cae992730839441c834618830c2),(175,p 0x32cae990730739439c82c518828c2),(702,p 0x2e9a239ce),(526,p 0x5494a439ce)] ?_
  decide +kernel

theorem step49445 : Forces 13 101 10 [1,2,0,7,0,4,8,0,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step49446 : Forces 13 101 10 [1,2,9,7,0,4,8,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49447 : Forces 13 101 10 [1,2,0,7,9,4,8,0,0,0,6,5] [] Required := by
  refine priced 9998 [(476,p 0x19659290714830941442083c718838c2),(476,p 0x6594c941c420c24418820c2),(953,p 0xba64210)] ?_
  decide +kernel

theorem step100079 : Forces 13 101 11 [1,2,0,7,0,4,8,9,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100080 : Forces 13 101 11 [1,2,10,7,0,4,8,9,0,0,6,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step100081 : Forces 13 101 11 [1,2,0,7,10,4,8,9,0,0,6,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step100082 : Forces 13 101 11 [1,2,0,7,0,4,8,9,10,0,6,5] [] Required := by
  refine priced 10002 [(476,p 0x64c5245a9029472239482c518828c2),(476,p 0x32629229481e394824418820c2),(477,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step100083 : Forces 13 101 11 [1,2,0,7,0,4,8,9,0,10,6,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step49448 : Forces 13 101 10 [1,2,0,7,0,4,8,9,0,0,6,5] [] Required := by
  refine splitGap ?_ step100079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100080⟩, True.intro⟩, step100081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100082⟩, step100083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49449 : Forces 13 101 10 [1,2,0,7,0,4,8,0,9,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100084 : Forces 13 101 11 [1,2,0,7,0,4,8,0,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100085 : Forces 13 101 11 [1,2,10,7,0,4,8,0,0,9,6,5] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step100086 : Forces 13 101 11 [1,2,0,7,10,4,8,0,0,9,6,5] [] Required := by
  refine priced 10002 [(1667,p 0x194c841c420c24418820c2),(1666,p 0x264210),(1667,p 0x4210)] ?_
  decide +kernel

theorem step349046 : Forces 13 101 14 [1,2,0,7,0,4,8,10,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349047 : Forces 13 101 14 [1,2,13,7,0,4,8,10,0,9,6,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349048 : Forces 13 101 14 [1,2,0,7,13,4,8,10,0,9,6,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step349049 : Forces 13 101 14 [1,2,0,7,0,4,8,10,13,9,6,5] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step253120 : Forces 13 101 13 [1,2,0,7,0,4,8,10,0,9,6,5] [] Required := by
  refine splitGap ?_ step349046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349047⟩, True.intro⟩, step349048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165744 : Forces 13 101 12 [1,2,0,7,0,4,8,10,0,9,6,5] [] Required := by
  refine advance 5 7 ?_ step253120
  decide +kernel

theorem step100087 : Forces 13 101 11 [1,2,0,7,0,4,8,10,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165744
  decide +kernel

theorem step100088 : Forces 13 101 11 [1,2,0,7,0,4,8,0,10,9,6,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49450 : Forces 13 101 10 [1,2,0,7,0,4,8,0,0,9,6,5] [] Required := by
  refine splitGap ?_ step100084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100085⟩, True.intro⟩, step100086⟩, True.intro⟩, True.intro⟩, step100087⟩, step100088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21853 : Forces 13 101 9 [1,2,0,7,0,4,8,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step49445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49446⟩, True.intro⟩, step49447⟩, True.intro⟩, True.intro⟩, step49448⟩, step49449⟩, step49450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49451 : Forces 13 101 10 [1,2,0,7,0,4,0,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49452 : Forces 13 101 10 [1,2,9,7,0,4,0,8,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49453 : Forces 13 101 10 [1,2,0,7,9,4,0,8,0,0,6,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step100089 : Forces 13 101 11 [1,2,0,7,0,4,9,8,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100090 : Forces 13 101 11 [1,2,10,7,0,4,9,8,0,0,6,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step100091 : Forces 13 101 11 [1,2,0,7,10,4,9,8,0,0,6,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step100092 : Forces 13 101 11 [1,2,0,7,0,4,9,8,10,0,6,5] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c5205a8e294626414834618830c2),(625,p 0x32629229481e394824418820c2),(625,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step100093 : Forces 13 101 11 [1,2,0,7,0,4,9,8,0,10,6,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step49454 : Forces 13 101 10 [1,2,0,7,0,4,9,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step100089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100090⟩, True.intro⟩, step100091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100092⟩, step100093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100094 : Forces 13 101 11 [1,2,0,7,0,4,0,8,9,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100095 : Forces 13 101 11 [1,2,10,7,0,4,0,8,9,0,6,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step100096 : Forces 13 101 11 [1,2,0,7,10,4,0,8,9,0,6,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step100097 : Forces 13 101 11 [1,2,0,7,0,4,10,8,9,0,6,5] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c5205a8e294626414834618830c2),(625,p 0x32629229481e394824418820c2),(625,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step100098 : Forces 13 101 11 [1,2,0,7,0,4,0,8,9,10,6,5] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step49455 : Forces 13 101 10 [1,2,0,7,0,4,0,8,9,0,6,5] [] Required := by
  refine splitGap ?_ step100094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100095⟩, True.intro⟩, step100096⟩, True.intro⟩, step100097⟩, True.intro⟩, True.intro⟩, step100098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100099 : Forces 13 101 11 [1,2,0,7,0,4,0,8,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100100 : Forces 13 101 11 [1,2,10,7,0,4,0,8,0,9,6,5] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step100101 : Forces 13 101 11 [1,2,0,7,10,4,0,8,0,9,6,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step253121 : Forces 13 101 13 [1,2,0,7,0,4,10,8,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253122 : Forces 13 101 13 [1,2,12,7,0,4,10,8,0,9,6,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step349050 : Forces 13 101 14 [1,2,0,7,12,4,10,8,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349051 : Forces 13 101 14 [1,2,13,7,12,4,10,8,0,9,6,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349052 : Forces 13 101 14 [1,2,0,7,12,4,10,8,13,9,6,5] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step253123 : Forces 13 101 13 [1,2,0,7,12,4,10,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step349050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253124 : Forces 13 101 13 [1,2,0,7,0,4,10,8,12,9,6,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step165745 : Forces 13 101 12 [1,2,0,7,0,4,10,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step253121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253122⟩, True.intro⟩, step253123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100102 : Forces 13 101 11 [1,2,0,7,0,4,10,8,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165745
  decide +kernel

theorem step100103 : Forces 13 101 11 [1,2,0,7,0,4,0,8,10,9,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49456 : Forces 13 101 10 [1,2,0,7,0,4,0,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step100099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100100⟩, True.intro⟩, step100101⟩, True.intro⟩, step100102⟩, True.intro⟩, step100103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21854 : Forces 13 101 9 [1,2,0,7,0,4,0,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step49451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49452⟩, True.intro⟩, step49453⟩, True.intro⟩, step49454⟩, True.intro⟩, step49455⟩, step49456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49457 : Forces 13 101 10 [1,2,0,7,0,4,0,0,8,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49458 : Forces 13 101 10 [1,2,9,7,0,4,0,0,8,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49459 : Forces 13 101 10 [1,2,0,7,9,4,0,0,8,0,6,5] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step49460 : Forces 13 101 10 [1,2,0,7,0,4,9,0,8,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100104 : Forces 13 101 11 [1,2,0,7,0,4,0,9,8,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100105 : Forces 13 101 11 [1,2,10,7,0,4,0,9,8,0,6,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step100106 : Forces 13 101 11 [1,2,0,7,10,4,0,9,8,0,6,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step100107 : Forces 13 101 11 [1,2,0,7,0,4,10,9,8,0,6,5] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c5205a8e294626414834618830c2),(625,p 0x32629229481e394824418820c2),(625,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step100108 : Forces 13 101 11 [1,2,0,7,0,4,0,9,8,10,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49461 : Forces 13 101 10 [1,2,0,7,0,4,0,9,8,0,6,5] [] Required := by
  refine splitGap ?_ step100104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100105⟩, True.intro⟩, step100106⟩, True.intro⟩, step100107⟩, True.intro⟩, True.intro⟩, step100108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49462 : Forces 13 101 10 [1,2,0,7,0,4,0,0,8,9,6,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step21855 : Forces 13 101 9 [1,2,0,7,0,4,0,0,8,0,6,5] [] Required := by
  refine splitGap ?_ step49457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49458⟩, True.intro⟩, step49459⟩, True.intro⟩, step49460⟩, step49461⟩, True.intro⟩, step49462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49463 : Forces 13 101 10 [1,2,0,7,0,4,0,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49464 : Forces 13 101 10 [1,2,9,7,0,4,0,0,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49465 : Forces 13 101 10 [1,2,0,7,9,4,0,0,0,8,6,5] [] Required := by
  refine priced 10002 [(667,p 0xcb2a92730839441c834618830c2),(333,p 0xcaa890730739439c824418820c2),(333,p 0x2689e39cc)] ?_
  decide +kernel

theorem step100109 : Forces 13 101 11 [1,2,0,7,0,4,9,0,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100110 : Forces 13 101 11 [1,2,10,7,0,4,9,0,0,8,6,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step100111 : Forces 13 101 11 [1,2,0,7,10,4,9,0,0,8,6,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step100112 : Forces 13 101 11 [1,2,0,7,0,4,9,10,0,8,6,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step100113 : Forces 13 101 11 [1,2,0,7,0,4,9,0,10,8,6,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49466 : Forces 13 101 10 [1,2,0,7,0,4,9,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step100109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100110⟩, True.intro⟩, step100111⟩, True.intro⟩, True.intro⟩, step100112⟩, step100113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100114 : Forces 13 101 11 [1,2,0,7,0,4,0,9,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100115 : Forces 13 101 11 [1,2,10,7,0,4,0,9,0,8,6,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step100116 : Forces 13 101 11 [1,2,0,7,10,4,0,9,0,8,6,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step100117 : Forces 13 101 11 [1,2,0,7,0,4,10,9,0,8,6,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step100118 : Forces 13 101 11 [1,2,0,7,0,4,0,9,10,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step49467 : Forces 13 101 10 [1,2,0,7,0,4,0,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step100114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100115⟩, True.intro⟩, step100116⟩, True.intro⟩, step100117⟩, True.intro⟩, step100118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49468 : Forces 13 101 10 [1,2,0,7,0,4,0,0,9,8,6,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step21856 : Forces 13 101 9 [1,2,0,7,0,4,0,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step49463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49464⟩, True.intro⟩, step49465⟩, True.intro⟩, step49466⟩, step49467⟩, step49468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10271 : Forces 13 101 8 [1,2,0,7,0,4,0,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step21850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21851⟩, True.intro⟩, step21852⟩, True.intro⟩, step21853⟩, step21854⟩, step21855⟩, step21856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10272 : Forces 13 101 8 [1,2,0,0,7,4,0,0,0,0,6,5] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step10273 : Forces 13 101 8 [1,2,0,0,0,4,7,0,0,0,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

end Pure13L101
