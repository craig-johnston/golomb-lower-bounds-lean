import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7076 : Forces 13 101 7 [1,0,3,0,0,5,0,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f1483162882),(1,p 0x19316a329a641cc3cd1083122082),(1,p 0x64c5a89a688e730d14840e1882)] ?_
  decide +kernel

theorem step7077 : Forces 13 101 7 [1,6,3,0,0,5,0,0,0,4,0,2] [] Required := by
  refine priced 10001 [(312,p 0xc98b51965528e62278e41862083102),(209,p 0xc98b51965524e62278c41862083102),(1250,p 0x3262d45534473986922106),(208,p 0x3262d44d13c73986922106)] ?_
  decide +kernel

theorem step7078 : Forces 13 101 7 [1,0,3,6,0,5,0,0,0,4,0,2] [] Required := by
  refine priced 10002 [(27,p 0xc98b51965930e622414820a31a3082),(245,p 0xc98b51965528e62241481ca31a3082),(27,p 0xc98b51965528e62241481ca3162882),(924,p 0xc98b51955120e61a314818a3122082),(380,p 0xc98b51545120e60e1882),(218,p 0xc5ac89e39cc)] ?_
  decide +kernel

theorem step15354 : Forces 13 101 8 [1,0,3,0,6,5,0,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step15355 : Forces 13 101 8 [1,7,3,0,6,5,0,0,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step15356 : Forces 13 101 8 [1,0,3,7,6,5,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step15357 : Forces 13 101 8 [1,0,3,0,6,5,7,0,0,4,0,2] [] Required := by
  refine priced 10003 [(50,p 0x64c5a8cb25a0e290610828f1c831a3082),(273,p 0x64c5a8cb2520e290610828f1c831a3082),(50,p 0x64c5a8cb2520e250610828d1883162882),(249,p 0x64c5a8cb2520e250610828d1883122082),(50,p 0x3262d4659290710830b1483122082),(149,p 0x19316a2a990838b14830e1882),(149,p 0x19316a2a890838b14830e1882),(149,p 0x19316a2a890838b10830e1882),(448,p 0x19316a2a890838910830e1882),(100,p 0x64c5a8aa2420e10840e1882),(49,p 0x64c5a89a2420e10840e1882),(100,p 0xc98b51321080e1882)] ?_
  decide +kernel

theorem step34403 : Forces 13 101 9 [1,0,3,0,6,5,0,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step34404 : Forces 13 101 9 [1,8,3,0,6,5,0,7,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step34405 : Forces 13 101 9 [1,0,3,8,6,5,0,7,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step34406 : Forces 13 101 9 [1,0,3,0,6,5,8,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34407 : Forces 13 101 9 [1,0,3,0,6,5,0,7,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step73525 : Forces 13 101 10 [1,0,3,0,6,5,0,7,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step73526 : Forces 13 101 10 [1,9,3,0,6,5,0,7,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73527 : Forces 13 101 10 [1,0,3,9,6,5,0,7,0,4,8,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step73528 : Forces 13 101 10 [1,0,3,0,6,5,9,7,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step73529 : Forces 13 101 10 [1,0,3,0,6,5,0,7,9,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step34408 : Forces 13 101 9 [1,0,3,0,6,5,0,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step73525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73526⟩, True.intro⟩, step73527⟩, True.intro⟩, True.intro⟩, step73528⟩, True.intro⟩, step73529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15358 : Forces 13 101 8 [1,0,3,0,6,5,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step34403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34404⟩, True.intro⟩, step34405⟩, True.intro⟩, True.intro⟩, step34406⟩, True.intro⟩, step34407⟩, True.intro⟩, step34408⟩, True.intro⟩
  decide +kernel

theorem step15359 : Forces 13 101 8 [1,0,3,0,6,5,0,0,7,4,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step15360 : Forces 13 101 8 [1,0,3,0,6,5,0,0,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step7079 : Forces 13 101 7 [1,0,3,0,6,5,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step15354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15355⟩, True.intro⟩, step15356⟩, True.intro⟩, True.intro⟩, step15357⟩, step15358⟩, step15359⟩, True.intro⟩, step15360⟩, True.intro⟩
  decide +kernel

theorem step7080 : Forces 13 101 7 [1,0,3,0,0,5,6,0,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step15361 : Forces 13 101 8 [1,0,3,0,0,5,0,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step15362 : Forces 13 101 8 [1,7,3,0,0,5,0,6,0,4,0,2] [] Required := by
  refine priced 10000 [(441,p 0x64c5a8c98941524e62268c41862083102),(294,p 0x64c5a8a94941120e61e68a41842082102),(589,p 0x19316a2a4a504483986922106),(735,p 0x19316a2a4a504473986922106),(294,p 0x294a)] ?_
  decide +kernel

theorem step15363 : Forces 13 101 8 [1,0,3,7,0,5,0,6,0,4,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step34409 : Forces 13 101 9 [1,0,3,0,7,5,0,6,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step34410 : Forces 13 101 9 [1,8,3,0,7,5,0,6,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step34411 : Forces 13 101 9 [1,0,3,8,7,5,0,6,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step34412 : Forces 13 101 9 [1,0,3,0,7,5,8,6,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34413 : Forces 13 101 9 [1,0,3,0,7,5,0,6,8,4,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step34414 : Forces 13 101 9 [1,0,3,0,7,5,0,6,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step15364 : Forces 13 101 8 [1,0,3,0,7,5,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step34409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34410⟩, True.intro⟩, step34411⟩, True.intro⟩, True.intro⟩, step34412⟩, True.intro⟩, step34413⟩, True.intro⟩, step34414⟩, True.intro⟩
  decide +kernel

theorem step15365 : Forces 13 101 8 [1,0,3,0,0,5,7,6,0,4,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step15366 : Forces 13 101 8 [1,0,3,0,0,5,0,6,7,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step15367 : Forces 13 101 8 [1,0,3,0,0,5,0,6,0,4,7,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step7081 : Forces 13 101 7 [1,0,3,0,0,5,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step15361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15362⟩, True.intro⟩, step15363⟩, step15364⟩, True.intro⟩, step15365⟩, True.intro⟩, step15366⟩, True.intro⟩, step15367⟩, True.intro⟩
  decide +kernel

theorem step7082 : Forces 13 101 7 [1,0,3,0,0,5,0,0,6,4,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step7083 : Forces 13 101 7 [1,0,3,0,0,5,0,0,0,4,6,2] [] Required := by
  refine priced 20 [(1,p 0x32ca641cc44d1883122082),(1,p 0x32aa641cc44d1883122082),(2,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step2846 : Forces 13 101 6 [1,0,3,0,0,5,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7077⟩, True.intro⟩, step7078⟩, step7079⟩, True.intro⟩, step7080⟩, step7081⟩, step7082⟩, True.intro⟩, step7083⟩, True.intro⟩
  decide +kernel

theorem step7084 : Forces 13 101 7 [1,0,3,0,0,0,5,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f1483162882),(1,p 0x19316a3299283913cd1083122082),(1,p 0x64c5a89a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step7085 : Forces 13 101 7 [1,6,3,0,0,0,5,0,0,4,0,2] [] Required := by
  refine priced 10001 [(270,p 0xc98b51954a41c8a268a41852082902),(406,p 0xc98b51954a41c8a258a41852082902),(270,p 0xc98b51954a41c89e58a41842082102),(270,p 0xc98b5154c841c89e48841842082102),(541,p 0x3262d455121071e7922106),(270,p 0x3262d455121071e6922106)] ?_
  decide +kernel

theorem step7086 : Forces 13 101 7 [1,0,3,6,0,0,5,0,0,4,0,2] [] Required := by
  refine priced 4999 [(104,p 0xc98b51964c41caa2414820a31e3882),(417,p 0xc98b51954941c89e314814a3122082),(208,p 0xc98b5154c841c896294814a3122082)] ?_
  decide +kernel

theorem step15368 : Forces 13 101 8 [1,0,3,0,6,0,5,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step15369 : Forces 13 101 8 [1,7,3,0,6,0,5,0,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8caa520e44831458a41852082902),(1429,p 0x19316a2a990838f1cc5162106)] ?_
  decide +kernel

theorem step15370 : Forces 13 101 8 [1,0,3,7,6,0,5,0,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step15371 : Forces 13 101 8 [1,0,3,0,6,7,5,0,0,4,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step34415 : Forces 13 101 9 [1,0,3,0,6,0,5,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34416 : Forces 13 101 9 [1,8,3,0,6,0,5,7,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step34417 : Forces 13 101 9 [1,0,3,8,6,0,5,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step34418 : Forces 13 101 9 [1,0,3,0,6,8,5,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34419 : Forces 13 101 9 [1,0,3,0,6,0,5,7,8,4,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step34420 : Forces 13 101 9 [1,0,3,0,6,0,5,7,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step15372 : Forces 13 101 8 [1,0,3,0,6,0,5,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step34415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34416⟩, True.intro⟩, step34417⟩, True.intro⟩, step34418⟩, True.intro⟩, True.intro⟩, step34419⟩, True.intro⟩, step34420⟩, True.intro⟩
  decide +kernel

theorem step15373 : Forces 13 101 8 [1,0,3,0,6,0,5,0,7,4,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step34421 : Forces 13 101 9 [1,0,3,0,6,0,5,0,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step34422 : Forces 13 101 9 [1,8,3,0,6,0,5,0,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34423 : Forces 13 101 9 [1,0,3,8,6,0,5,0,0,4,7,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step34424 : Forces 13 101 9 [1,0,3,0,6,8,5,0,0,4,7,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step34425 : Forces 13 101 9 [1,0,3,0,6,0,5,8,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step34426 : Forces 13 101 9 [1,0,3,0,6,0,5,0,8,4,7,2] [] Required := by
  refine priced 10000 [(208,p 0x64a41c78e628d1883162882),(417,p 0x54941c78e628d14830e1882),(833,p 0x54941c78e628b14830e1882),(417,p 0x4c841c78e628b14830e1882),(417,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step15374 : Forces 13 101 8 [1,0,3,0,6,0,5,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step34421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34422⟩, True.intro⟩, step34423⟩, True.intro⟩, step34424⟩, True.intro⟩, step34425⟩, step34426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7087 : Forces 13 101 7 [1,0,3,0,6,0,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step15368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15369⟩, True.intro⟩, step15370⟩, True.intro⟩, step15371⟩, True.intro⟩, step15372⟩, step15373⟩, True.intro⟩, step15374⟩, True.intro⟩
  decide +kernel

theorem step7088 : Forces 13 101 7 [1,0,3,0,0,6,5,0,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step15375 : Forces 13 101 8 [1,0,3,0,0,0,5,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step15376 : Forces 13 101 8 [1,7,3,0,0,0,5,6,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step15377 : Forces 13 101 8 [1,0,3,7,0,0,5,6,0,4,0,2] [] Required := by
  refine priced 10002 [(189,p 0x64c5a8c98940c49cca241481ca3162882),(283,p 0x64c5a8c98940c49c8a239481ca3162882),(94,p 0x64c5a8c94940a49c89a294814a3122082),(943,p 0x3262d45494a089a294814a3122082),(189,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step34427 : Forces 13 101 9 [1,0,3,0,7,0,5,6,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34428 : Forces 13 101 9 [1,8,3,0,7,0,5,6,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step34429 : Forces 13 101 9 [1,0,3,8,7,0,5,6,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step34430 : Forces 13 101 9 [1,0,3,0,7,8,5,6,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34431 : Forces 13 101 9 [1,0,3,0,7,0,5,6,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step73530 : Forces 13 101 10 [1,0,3,0,7,0,5,6,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step73531 : Forces 13 101 10 [1,9,3,0,7,0,5,6,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73532 : Forces 13 101 10 [1,0,3,9,7,0,5,6,0,4,8,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step73533 : Forces 13 101 10 [1,0,3,0,7,9,5,6,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step73534 : Forces 13 101 10 [1,0,3,0,7,0,5,6,9,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step34432 : Forces 13 101 9 [1,0,3,0,7,0,5,6,0,4,8,2] [] Required := by
  refine splitGap ?_ step73530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73531⟩, True.intro⟩, step73532⟩, True.intro⟩, step73533⟩, True.intro⟩, True.intro⟩, step73534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15378 : Forces 13 101 8 [1,0,3,0,7,0,5,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step34427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34428⟩, True.intro⟩, step34429⟩, True.intro⟩, step34430⟩, True.intro⟩, True.intro⟩, step34431⟩, True.intro⟩, step34432⟩, True.intro⟩
  decide +kernel

theorem step15379 : Forces 13 101 8 [1,0,3,0,0,7,5,6,0,4,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step15380 : Forces 13 101 8 [1,0,3,0,0,0,5,6,7,4,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step15381 : Forces 13 101 8 [1,0,3,0,0,0,5,6,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step7089 : Forces 13 101 7 [1,0,3,0,0,0,5,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step15375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15376⟩, True.intro⟩, step15377⟩, step15378⟩, step15379⟩, True.intro⟩, True.intro⟩, step15380⟩, True.intro⟩, step15381⟩, True.intro⟩
  decide +kernel

theorem step7090 : Forces 13 101 7 [1,0,3,0,0,0,5,0,6,4,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step15382 : Forces 13 101 8 [1,0,3,0,0,0,5,0,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step15383 : Forces 13 101 8 [1,7,3,0,0,0,5,0,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15384 : Forces 13 101 8 [1,0,3,7,0,0,5,0,0,4,6,2] [] Required := by
  refine collision 2 4 9 11 10 ?_
  decide +kernel

theorem step73535 : Forces 13 101 10 [1,0,3,0,7,0,5,0,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step73536 : Forces 13 101 10 [1,9,3,0,7,0,5,0,0,4,6,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step73537 : Forces 13 101 10 [1,0,3,9,7,0,5,0,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step73538 : Forces 13 101 10 [1,0,3,0,7,9,5,0,0,4,6,2] [] Required := by
  refine priced 4 [(1,p 0x5d3210710830b14830e1882)] ?_
  decide +kernel

theorem step209256 : Forces 13 101 12 [1,0,3,0,7,0,5,9,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209257 : Forces 13 101 12 [1,11,3,0,7,0,5,9,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step209258 : Forces 13 101 12 [1,0,3,11,7,0,5,9,0,4,6,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step209259 : Forces 13 101 12 [1,0,3,0,7,11,5,9,0,4,6,2] [] Required := by
  refine priced 20 [(2,p 0x19292812938b14830e1882),(3,p 0x14948b14830e1882)] ?_
  decide +kernel

theorem step209260 : Forces 13 101 12 [1,0,3,0,7,0,5,9,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step132946 : Forces 13 101 11 [1,0,3,0,7,0,5,9,0,4,6,2] [] Required := by
  refine splitGap ?_ step209256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209257⟩, True.intro⟩, step209258⟩, True.intro⟩, step209259⟩, True.intro⟩, True.intro⟩, step209260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73539 : Forces 13 101 10 [1,0,3,0,7,0,5,9,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step132946
  decide +kernel

theorem step73540 : Forces 13 101 10 [1,0,3,0,7,0,5,0,9,4,6,2] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step34433 : Forces 13 101 9 [1,0,3,0,7,0,5,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step73535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73536⟩, True.intro⟩, step73537⟩, True.intro⟩, step73538⟩, True.intro⟩, step73539⟩, step73540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15385 : Forces 13 101 8 [1,0,3,0,7,0,5,0,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step34433
  decide +kernel

theorem step15386 : Forces 13 101 8 [1,0,3,0,0,7,5,0,0,4,6,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step15387 : Forces 13 101 8 [1,0,3,0,0,0,5,7,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step15388 : Forces 13 101 8 [1,0,3,0,0,0,5,0,7,4,6,2] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step7091 : Forces 13 101 7 [1,0,3,0,0,0,5,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step15382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15383⟩, True.intro⟩, step15384⟩, step15385⟩, step15386⟩, True.intro⟩, step15387⟩, step15388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2847 : Forces 13 101 6 [1,0,3,0,0,0,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7085⟩, True.intro⟩, step7086⟩, step7087⟩, step7088⟩, True.intro⟩, step7089⟩, step7090⟩, True.intro⟩, step7091⟩, True.intro⟩
  decide +kernel

end Pure13L101
