import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8504 : Forces 13 101 7 [1,0,4,0,0,5,0,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f1483162882),(1,p 0x19316a329a641cc3cd1083122082),(1,p 0x64c5a89a688e730d14840e1882)] ?_
  decide +kernel

theorem step8505 : Forces 13 101 7 [1,6,4,0,0,5,0,0,0,3,0,2] [] Required := by
  refine priced 10001 [(385,p 0xc98b51965528e62278c41862083102),(192,p 0xc98b51965524e62268c41862083102),(577,p 0x3262d45534473986922106),(769,p 0x3262d45514473986922106)] ?_
  decide +kernel

theorem step8506 : Forces 13 101 7 [1,0,4,6,0,5,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(185,p 0xc98b51965930e622414820a31a3082),(906,p 0xc98b51955120e61e314818a3122082),(205,p 0x64c5a8baa890730d14a4122082),(83,p 0x19316a2a8a241cc14a5122082),(164,p 0xc98b51545120e60e1882),(83,p 0xc98b51345120e60e1882)] ?_
  decide +kernel

theorem step18455 : Forces 13 101 8 [1,0,4,0,6,5,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step18456 : Forces 13 101 8 [1,7,4,0,6,5,0,0,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step18457 : Forces 13 101 8 [1,0,4,7,6,5,0,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step18458 : Forces 13 101 8 [1,0,4,0,6,5,7,0,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8cb2620e290614828f1c831a3082),(909,p 0x19316a2a890838b14830e1882),(454,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step41002 : Forces 13 101 9 [1,0,4,0,6,5,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step146439 : Forces 13 101 11 [1,8,4,0,6,5,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146440 : Forces 13 101 11 [1,8,4,10,6,5,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146441 : Forces 13 101 11 [1,8,4,0,6,5,10,7,0,3,0,2] [] Required := by
  refine priced 9999 [(283,p 0x19316a326250312714930a49488e41872083902),(94,p 0xc98b5152928162106),(1604,p 0xc98b5152528162106),(94,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step146442 : Forces 13 101 11 [1,8,4,0,6,5,0,7,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step146443 : Forces 13 101 11 [1,8,4,0,6,5,0,7,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step85145 : Forces 13 101 10 [1,8,4,0,6,5,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146440⟩, True.intro⟩, True.intro⟩, step146441⟩, True.intro⟩, step146442⟩, True.intro⟩, step146443⟩, True.intro⟩
  decide +kernel

theorem step41003 : Forces 13 101 9 [1,8,4,0,6,5,0,7,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85145
  decide +kernel

theorem step41004 : Forces 13 101 9 [1,0,4,8,6,5,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41005 : Forces 13 101 9 [1,0,4,0,6,5,8,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41006 : Forces 13 101 9 [1,0,4,0,6,5,0,7,8,3,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step41007 : Forces 13 101 9 [1,0,4,0,6,5,0,7,0,3,8,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step18459 : Forces 13 101 8 [1,0,4,0,6,5,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41003⟩, True.intro⟩, step41004⟩, True.intro⟩, True.intro⟩, step41005⟩, True.intro⟩, step41006⟩, True.intro⟩, step41007⟩, True.intro⟩
  decide +kernel

theorem step18460 : Forces 13 101 8 [1,0,4,0,6,5,0,0,7,3,0,2] [] Required := by
  refine priced 250 [(13,p 0x64c5a862d265928e614728f1c831a3082),(2,p 0x64c5a862d254f1ce60e728d1483122082),(18,p 0x3262d431692678e730b10830e1882)] ?_
  decide +kernel

theorem step18461 : Forces 13 101 8 [1,0,4,0,6,5,0,0,0,3,7,2] [] Required := by
  refine priced 8 [(1,p 0x1955120e60e728d14830e1882),(1,p 0xaa288e730b10830e1882)] ?_
  decide +kernel

theorem step8507 : Forces 13 101 7 [1,0,4,0,6,5,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18456⟩, True.intro⟩, step18457⟩, True.intro⟩, True.intro⟩, step18458⟩, step18459⟩, step18460⟩, True.intro⟩, step18461⟩, True.intro⟩
  decide +kernel

theorem step8508 : Forces 13 101 7 [1,0,4,0,0,5,6,0,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step18462 : Forces 13 101 8 [1,0,4,0,0,5,0,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step85146 : Forces 13 101 10 [1,7,4,0,0,5,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step85147 : Forces 13 101 10 [1,7,4,9,0,5,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step146444 : Forces 13 101 11 [1,7,4,0,9,5,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146445 : Forces 13 101 11 [1,7,4,10,9,5,0,6,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step146446 : Forces 13 101 11 [1,7,4,0,9,5,10,6,0,3,0,2] [] Required := by
  refine priced 16 [(2,p 0x64c5a8a94940949c58841842082102),(1,p 0x3262d454a4a058841842082102),(1,p 0xc98b50a4a42108)] ?_
  decide +kernel

theorem step146447 : Forces 13 101 11 [1,7,4,0,9,5,0,6,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step146448 : Forces 13 101 11 [1,7,4,0,9,5,0,6,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step85148 : Forces 13 101 10 [1,7,4,0,9,5,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146445⟩, True.intro⟩, True.intro⟩, step146446⟩, True.intro⟩, step146447⟩, True.intro⟩, step146448⟩, True.intro⟩
  decide +kernel

theorem step85149 : Forces 13 101 10 [1,7,4,0,0,5,9,6,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step85150 : Forces 13 101 10 [1,7,4,0,0,5,0,6,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step85151 : Forces 13 101 10 [1,7,4,0,0,5,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step41008 : Forces 13 101 9 [1,7,4,0,0,5,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85147⟩, step85148⟩, True.intro⟩, step85149⟩, True.intro⟩, step85150⟩, True.intro⟩, step85151⟩, True.intro⟩
  decide +kernel

theorem step18463 : Forces 13 101 8 [1,7,4,0,0,5,0,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41008
  decide +kernel

theorem step18464 : Forces 13 101 8 [1,0,4,7,0,5,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step41009 : Forces 13 101 9 [1,0,4,0,7,5,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step41010 : Forces 13 101 9 [1,8,4,0,7,5,0,6,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step41011 : Forces 13 101 9 [1,0,4,8,7,5,0,6,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step41012 : Forces 13 101 9 [1,0,4,0,7,5,8,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41013 : Forces 13 101 9 [1,0,4,0,7,5,0,6,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step85152 : Forces 13 101 10 [1,0,4,0,7,5,0,6,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step85153 : Forces 13 101 10 [1,9,4,0,7,5,0,6,0,3,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step85154 : Forces 13 101 10 [1,0,4,9,7,5,0,6,0,3,8,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step85155 : Forces 13 101 10 [1,0,4,0,7,5,9,6,0,3,8,2] [] Required := by
  refine priced 50 [(2,p 0x64c4a0624e312614929320831a3082),(6,p 0x264a5014840e1882),(3,p 0x10840a1082)] ?_
  decide +kernel

theorem step85156 : Forces 13 101 10 [1,0,4,0,7,5,0,6,9,3,8,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step41014 : Forces 13 101 9 [1,0,4,0,7,5,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step85152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85153⟩, True.intro⟩, step85154⟩, True.intro⟩, True.intro⟩, step85155⟩, True.intro⟩, step85156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18465 : Forces 13 101 8 [1,0,4,0,7,5,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step41009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41010⟩, True.intro⟩, step41011⟩, True.intro⟩, True.intro⟩, step41012⟩, True.intro⟩, step41013⟩, True.intro⟩, step41014⟩, True.intro⟩
  decide +kernel

theorem step18466 : Forces 13 101 8 [1,0,4,0,0,5,7,6,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step18467 : Forces 13 101 8 [1,0,4,0,0,5,0,6,7,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step18468 : Forces 13 101 8 [1,0,4,0,0,5,0,6,0,3,7,2] [] Required := by
  refine priced 10 [(1,p 0x1931282241cc44d1883122082),(1,p 0x29292241cc34910830e1882)] ?_
  decide +kernel

theorem step8509 : Forces 13 101 7 [1,0,4,0,0,5,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18463⟩, True.intro⟩, step18464⟩, step18465⟩, True.intro⟩, step18466⟩, True.intro⟩, step18467⟩, True.intro⟩, step18468⟩, True.intro⟩
  decide +kernel

theorem step8510 : Forces 13 101 7 [1,0,4,0,0,5,0,0,6,3,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step8511 : Forces 13 101 7 [1,0,4,0,0,5,0,0,0,3,6,2] [] Required := by
  refine priced 20 [(1,p 0x32ca641cc44d1883122082),(1,p 0x32aa641cc44d1883122082),(2,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step3249 : Forces 13 101 6 [1,0,4,0,0,5,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8505⟩, True.intro⟩, step8506⟩, step8507⟩, True.intro⟩, step8508⟩, step8509⟩, step8510⟩, True.intro⟩, step8511⟩, True.intro⟩
  decide +kernel

theorem step8512 : Forces 13 101 7 [1,0,4,0,0,0,5,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f1483162882),(1,p 0x19316a3299283913cd1083122082),(1,p 0x64c5a89a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step8513 : Forces 13 101 7 [1,6,4,0,0,0,5,0,0,3,0,2] [] Required := by
  refine priced 10001 [(667,p 0xc98b51954a41c8a268a41852082902),(333,p 0xc98b51954a41c89e58a41842082102),(333,p 0x3262d45512107227922106),(667,p 0x3262d455121071e6922106)] ?_
  decide +kernel

theorem step8514 : Forces 13 101 7 [1,0,4,6,0,0,5,0,0,3,0,2] [] Required := by
  refine priced 10000 [(171,p 0xc98b51964c41caa241481ca3162882),(186,p 0xc98b51964c41c9a239481ca3162882),(586,p 0xc98b51954941c89e394814a3122082),(43,p 0xc98b51544841c89e314814a3122082),(500,p 0x64c5a8aa2420e3cb14a4122082),(185,p 0x64c5a8890838f14a50a1082)] ?_
  decide +kernel

theorem step18469 : Forces 13 101 8 [1,0,4,0,6,0,5,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step18470 : Forces 13 101 8 [1,7,4,0,6,0,5,0,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step18471 : Forces 13 101 8 [1,0,4,7,6,0,5,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step18472 : Forces 13 101 8 [1,0,4,0,6,7,5,0,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8cb2620e290614828f1c831a3082),(909,p 0x19316a2a890838b14830e1882),(454,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step41015 : Forces 13 101 9 [1,0,4,0,6,0,5,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41016 : Forces 13 101 9 [1,8,4,0,6,0,5,7,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step41017 : Forces 13 101 9 [1,0,4,8,6,0,5,7,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step41018 : Forces 13 101 9 [1,0,4,0,6,8,5,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41019 : Forces 13 101 9 [1,0,4,0,6,0,5,7,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step85157 : Forces 13 101 10 [1,0,4,0,6,0,5,7,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step85158 : Forces 13 101 10 [1,9,4,0,6,0,5,7,0,3,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step85159 : Forces 13 101 10 [1,0,4,9,6,0,5,7,0,3,8,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step85160 : Forces 13 101 10 [1,0,4,0,6,9,5,7,0,3,8,2] [] Required := by
  refine priced 50 [(2,p 0x64c4a0624e312614929320831a3082),(6,p 0x264a5014840e1882),(3,p 0x10840a1082)] ?_
  decide +kernel

theorem step85161 : Forces 13 101 10 [1,0,4,0,6,0,5,7,9,3,8,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step41020 : Forces 13 101 9 [1,0,4,0,6,0,5,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step85157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85158⟩, True.intro⟩, step85159⟩, True.intro⟩, step85160⟩, True.intro⟩, True.intro⟩, step85161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18473 : Forces 13 101 8 [1,0,4,0,6,0,5,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41016⟩, True.intro⟩, step41017⟩, True.intro⟩, step41018⟩, True.intro⟩, True.intro⟩, step41019⟩, True.intro⟩, step41020⟩, True.intro⟩
  decide +kernel

theorem step18474 : Forces 13 101 8 [1,0,4,0,6,0,5,0,7,3,0,2] [] Required := by
  refine priced 10002 [(231,p 0x64c5a862d264c41ca94628f1c831e3882),(840,p 0x64c5a862d254941c78e628b1483122082),(421,p 0x64c5a862d254941c78e628b10830e1882),(126,p 0x16b58f18c50e1882)] ?_
  decide +kernel

theorem step41021 : Forces 13 101 9 [1,0,4,0,6,0,5,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step41022 : Forces 13 101 9 [1,8,4,0,6,0,5,0,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41023 : Forces 13 101 9 [1,0,4,8,6,0,5,0,0,3,7,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step41024 : Forces 13 101 9 [1,0,4,0,6,8,5,0,0,3,7,2] [] Required := by
  refine priced 9997 [(71,p 0xcb2620e310614829120831e3882),(286,p 0xcb2620e310614828f1c83162882),(143,p 0x2e890838b14830e1882),(1571,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step224980 : Forces 13 101 12 [1,0,4,0,6,0,5,8,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step224981 : Forces 13 101 12 [1,11,4,0,6,0,5,8,0,3,7,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step224982 : Forces 13 101 12 [1,0,4,11,6,0,5,8,0,3,7,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e448314418818c3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step224983 : Forces 13 101 12 [1,0,4,0,6,11,5,8,0,3,7,2] [] Required := by
  refine priced 10000 [(214,p 0x64c4a0624e29261292911c83162882),(143,p 0x1931281493911c83162882),(1786,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step224984 : Forces 13 101 12 [1,0,4,0,6,0,5,8,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step146449 : Forces 13 101 11 [1,0,4,0,6,0,5,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step224980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step224981⟩, True.intro⟩, step224982⟩, True.intro⟩, step224983⟩, True.intro⟩, True.intro⟩, step224984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85162 : Forces 13 101 10 [1,0,4,0,6,0,5,8,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146449
  decide +kernel

theorem step41025 : Forces 13 101 9 [1,0,4,0,6,0,5,8,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85162
  decide +kernel

theorem step41026 : Forces 13 101 9 [1,0,4,0,6,0,5,0,8,3,7,2] [] Required := by
  refine priced 10002 [(179,p 0x64a41c78e628d1883162882),(357,p 0x54941c78e628d18830e1882),(893,p 0x54941c78e628b14830e1882),(357,p 0x4c841c78e628b14830e1882),(178,p 0x1321071e318a14840e1882),(357,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step18475 : Forces 13 101 8 [1,0,4,0,6,0,5,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step41021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41022⟩, True.intro⟩, step41023⟩, True.intro⟩, step41024⟩, True.intro⟩, step41025⟩, step41026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8515 : Forces 13 101 7 [1,0,4,0,6,0,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18470⟩, True.intro⟩, step18471⟩, True.intro⟩, step18472⟩, True.intro⟩, step18473⟩, step18474⟩, True.intro⟩, step18475⟩, True.intro⟩
  decide +kernel

theorem step8516 : Forces 13 101 7 [1,0,4,0,0,6,5,0,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step18476 : Forces 13 101 8 [1,0,4,0,0,0,5,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step18477 : Forces 13 101 8 [1,7,4,0,0,0,5,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step18478 : Forces 13 101 8 [1,0,4,7,0,0,5,6,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step41027 : Forces 13 101 9 [1,0,4,0,7,0,5,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41028 : Forces 13 101 9 [1,8,4,0,7,0,5,6,0,3,0,2] [] Required := by
  refine priced 10002 [(290,p 0x3262d464a4a0524e44831468a41852082902),(507,p 0x3262d464a4a0524e44831458a41842082102),(725,p 0x3262d454a4a04a4e44831458a41842082102),(579,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step41029 : Forces 13 101 9 [1,0,4,8,7,0,5,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41030 : Forces 13 101 9 [1,0,4,0,7,8,5,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41031 : Forces 13 101 9 [1,0,4,0,7,0,5,6,8,3,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step41032 : Forces 13 101 9 [1,0,4,0,7,0,5,6,0,3,8,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step18479 : Forces 13 101 8 [1,0,4,0,7,0,5,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step41027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41028⟩, True.intro⟩, step41029⟩, True.intro⟩, step41030⟩, True.intro⟩, True.intro⟩, step41031⟩, True.intro⟩, step41032⟩, True.intro⟩
  decide +kernel

theorem step18480 : Forces 13 101 8 [1,0,4,0,0,7,5,6,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step18481 : Forces 13 101 8 [1,0,4,0,0,0,5,6,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step18482 : Forces 13 101 8 [1,0,4,0,0,0,5,6,0,3,7,2] [] Required := by
  refine priced 10000 [(714,p 0x19312818939344f1c83162882),(715,p 0x12948f2c910830e1882),(714,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step8517 : Forces 13 101 7 [1,0,4,0,0,0,5,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18477⟩, True.intro⟩, step18478⟩, step18479⟩, step18480⟩, True.intro⟩, True.intro⟩, step18481⟩, True.intro⟩, step18482⟩, True.intro⟩
  decide +kernel

theorem step8518 : Forces 13 101 7 [1,0,4,0,0,0,5,0,6,3,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step8519 : Forces 13 101 7 [1,0,4,0,0,0,5,0,0,3,6,2] [] Required := by
  refine priced 10004 [(278,p 0x32c98839544f1c83162882),(278,p 0x32c98839144f1883162882),(833,p 0x2a890838f34b10830e1882),(555,p 0x2a890838f34910830e1882)] ?_
  decide +kernel

theorem step3250 : Forces 13 101 6 [1,0,4,0,0,0,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8513⟩, True.intro⟩, step8514⟩, step8515⟩, step8516⟩, True.intro⟩, step8517⟩, step8518⟩, True.intro⟩, step8519⟩, True.intro⟩
  decide +kernel

end Pure13L101
