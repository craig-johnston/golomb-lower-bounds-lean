import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8496 : Forces 13 101 7 [1,0,4,0,5,0,0,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f1483162882),(1,p 0x19316a329a688e628d1083122082),(1,p 0x64c5a89a689e318a14840e1882)] ?_
  decide +kernel

theorem step40957 : Forces 13 101 9 [1,6,4,0,5,0,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step40958 : Forces 13 101 9 [1,6,4,8,5,0,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step85117 : Forces 13 101 10 [1,6,4,0,5,8,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step85118 : Forces 13 101 10 [1,6,4,9,5,8,0,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step85119 : Forces 13 101 10 [1,6,4,0,5,8,9,0,0,3,0,2] [] Required := by
  refine priced 50 [(1,p 0x3262d4659290714830a41478e41862083102),(3,p 0x3262d4655290710830841468c41852082902),(6,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step318226 : Forces 13 101 13 [1,6,4,0,5,8,0,9,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step318227 : Forces 13 101 13 [1,6,4,12,5,8,0,9,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step424032 : Forces 13 101 15 [1,6,4,0,5,8,12,9,0,3,0,2] [14] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step424033 : Forces 13 101 15 [1,6,4,14,5,8,12,9,0,3,0,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step424034 : Forces 13 101 15 [1,6,4,0,5,8,12,9,14,3,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a078c41862083102),(3846,p 0x5ad6)] ?_
  decide +kernel

theorem step424035 : Forces 13 101 15 [1,6,4,0,5,8,12,9,0,3,14,2] [] Required := by
  refine priced 9998 [(833,p 0xc94940a49c68c41852082902),(1667,p 0xa4a42108)] ?_
  decide +kernel

theorem step387299 : Forces 13 101 14 [1,6,4,0,5,8,12,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step424032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424034⟩, True.intro⟩, step424035⟩, True.intro⟩
  decide +kernel

theorem step318228 : Forces 13 101 13 [1,6,4,0,5,8,12,9,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step387299
  decide +kernel

theorem step318229 : Forces 13 101 13 [1,6,4,0,5,8,0,9,12,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x19316a18b48c5a0a92730839468c41862083102),(535,p 0x19316a18b48c5a0a92730839468c41852082902),(179,p 0x19316a18b48c5a0a90730839468c41852082902),(714,p 0x3262d44473982108)] ?_
  decide +kernel

theorem step318230 : Forces 13 101 13 [1,6,4,0,5,8,0,9,0,3,12,2] [] Required := by
  refine priced 2 [(1,p 0x14948739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step224961 : Forces 13 101 12 [1,6,4,0,5,8,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step318226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318227⟩, True.intro⟩, True.intro⟩, step318228⟩, True.intro⟩, step318229⟩, True.intro⟩, step318230⟩, True.intro⟩
  decide +kernel

theorem step146413 : Forces 13 101 11 [1,6,4,0,5,8,0,9,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224961
  decide +kernel

theorem step85120 : Forces 13 101 10 [1,6,4,0,5,8,0,9,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step146413
  decide +kernel

theorem step85121 : Forces 13 101 10 [1,6,4,0,5,8,0,0,9,3,0,2] [] Required := by
  refine priced 10001 [(952,p 0x3262d431692aa90730739468c41852082902),(477,p 0xc98b5113c73982108),(2381,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step85122 : Forces 13 101 10 [1,6,4,0,5,8,0,0,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40959 : Forces 13 101 9 [1,6,4,0,5,8,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85118⟩, True.intro⟩, True.intro⟩, step85119⟩, step85120⟩, step85121⟩, True.intro⟩, step85122⟩, True.intro⟩
  decide +kernel

theorem step40960 : Forces 13 101 9 [1,6,4,0,5,0,8,0,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8caa520e44831468c41852082902),(1,p 0x64c5a8caa520e44831458a41852082902),(2,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step85123 : Forces 13 101 10 [1,6,4,0,5,0,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85124 : Forces 13 101 10 [1,6,4,9,5,0,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step318231 : Forces 13 101 13 [1,6,4,0,5,9,0,8,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step318232 : Forces 13 101 13 [1,6,4,12,5,9,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step387300 : Forces 13 101 14 [1,6,4,0,5,9,12,8,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387301 : Forces 13 101 14 [1,6,4,13,5,9,12,8,0,3,0,2] [] Required := by
  refine collision 0 5 5 8 29 ?_
  decide +kernel

theorem step387302 : Forces 13 101 14 [1,6,4,0,5,9,12,8,13,3,0,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step387303 : Forces 13 101 14 [1,6,4,0,5,9,12,8,0,3,13,2] [] Required := by
  refine priced 9999 [(769,p 0xc94940949c68c41852082902),(2308,p 0xa4a42108)] ?_
  decide +kernel

theorem step318233 : Forces 13 101 13 [1,6,4,0,5,9,12,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step387300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387302⟩, True.intro⟩, step387303⟩, True.intro⟩
  decide +kernel

theorem step318234 : Forces 13 101 13 [1,6,4,0,5,9,0,8,12,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x19316a18b48c5a0a92730839468c41862083102),(535,p 0x19316a18b48c5a0a92730839468c41852082902),(179,p 0x19316a18b48c5a0a90730839468c41852082902),(714,p 0x3262d44473982108)] ?_
  decide +kernel

theorem step318235 : Forces 13 101 13 [1,6,4,0,5,9,0,8,0,3,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step224962 : Forces 13 101 12 [1,6,4,0,5,9,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step318231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318232⟩, True.intro⟩, True.intro⟩, step318233⟩, True.intro⟩, step318234⟩, True.intro⟩, step318235⟩, True.intro⟩
  decide +kernel

theorem step146414 : Forces 13 101 11 [1,6,4,0,5,9,0,8,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224962
  decide +kernel

theorem step85125 : Forces 13 101 10 [1,6,4,0,5,9,0,8,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step146414
  decide +kernel

theorem step85126 : Forces 13 101 10 [1,6,4,0,5,0,9,8,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x64c5a852523c63142108)] ?_
  decide +kernel

theorem step85127 : Forces 13 101 10 [1,6,4,0,5,0,0,8,9,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step85128 : Forces 13 101 10 [1,6,4,0,5,0,0,8,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40961 : Forces 13 101 9 [1,6,4,0,5,0,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85124⟩, True.intro⟩, step85125⟩, step85126⟩, True.intro⟩, step85127⟩, True.intro⟩, step85128⟩, True.intro⟩
  decide +kernel

theorem step40962 : Forces 13 101 9 [1,6,4,0,5,0,0,0,8,3,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step40963 : Forces 13 101 9 [1,6,4,0,5,0,0,0,0,3,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step18426 : Forces 13 101 8 [1,6,4,0,5,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40958⟩, True.intro⟩, step40959⟩, step40960⟩, step40961⟩, step40962⟩, True.intro⟩, step40963⟩, True.intro⟩
  decide +kernel

theorem step8497 : Forces 13 101 7 [1,6,4,0,5,0,0,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18426
  decide +kernel

theorem step8498 : Forces 13 101 7 [1,0,4,6,5,0,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb29a6418a1cc4162882),(1,p 0x64c5a8ca69a2398a18c4122082),(1,p 0x3262d44d344f18c50e1882)] ?_
  decide +kernel

theorem step18427 : Forces 13 101 8 [1,0,4,0,5,6,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step18428 : Forces 13 101 8 [1,7,4,0,5,6,0,0,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step18429 : Forces 13 101 8 [1,0,4,7,5,6,0,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step18430 : Forces 13 101 8 [1,0,4,0,5,6,7,0,0,3,0,2] [] Required := by
  refine priced 10003 [(50,p 0x64c5a8cb25a0e290610828f1c831a3082),(273,p 0x64c5a8cb2520e290610828f1c831a3082),(50,p 0x64c5a8cb2520e250610828d1883162882),(249,p 0x64c5a8cb2520e250610828d1883122082),(50,p 0x3262d4659290710830b1483122082),(149,p 0x19316a2a990838b14830e1882),(149,p 0x19316a2a890838b14830e1882),(149,p 0x19316a2a890838b10830e1882),(448,p 0x19316a2a890838910830e1882),(100,p 0x64c5a8aa2420e10840e1882),(49,p 0x64c5a89a2420e10840e1882),(100,p 0xc98b51321080e1882)] ?_
  decide +kernel

theorem step40964 : Forces 13 101 9 [1,0,4,0,5,6,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step146415 : Forces 13 101 11 [1,8,4,0,5,6,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146416 : Forces 13 101 11 [1,8,4,10,5,6,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146417 : Forces 13 101 11 [1,8,4,0,5,6,10,7,0,3,0,2] [] Required := by
  refine priced 9999 [(283,p 0x19316a326250312714930a49488e41872083902),(94,p 0xc98b5152928162106),(1604,p 0xc98b5152528162106),(94,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step146418 : Forces 13 101 11 [1,8,4,0,5,6,0,7,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step146419 : Forces 13 101 11 [1,8,4,0,5,6,0,7,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step85129 : Forces 13 101 10 [1,8,4,0,5,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146416⟩, True.intro⟩, True.intro⟩, step146417⟩, True.intro⟩, step146418⟩, True.intro⟩, step146419⟩, True.intro⟩
  decide +kernel

theorem step40965 : Forces 13 101 9 [1,8,4,0,5,6,0,7,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85129
  decide +kernel

theorem step40966 : Forces 13 101 9 [1,0,4,8,5,6,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step40967 : Forces 13 101 9 [1,0,4,0,5,6,8,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step40968 : Forces 13 101 9 [1,0,4,0,5,6,0,7,8,3,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step40969 : Forces 13 101 9 [1,0,4,0,5,6,0,7,0,3,8,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step18431 : Forces 13 101 8 [1,0,4,0,5,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step40964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40965⟩, True.intro⟩, step40966⟩, True.intro⟩, True.intro⟩, step40967⟩, True.intro⟩, step40968⟩, True.intro⟩, step40969⟩, True.intro⟩
  decide +kernel

theorem step18432 : Forces 13 101 8 [1,0,4,0,5,6,0,0,7,3,0,2] [] Required := by
  refine priced 250 [(13,p 0x64c5a862d265928e614728f1c831a3082),(2,p 0x64c5a862d254f1ce60e728d1483122082),(18,p 0x3262d431692678e730b10830e1882)] ?_
  decide +kernel

theorem step18433 : Forces 13 101 8 [1,0,4,0,5,6,0,0,0,3,7,2] [] Required := by
  refine priced 10001 [(465,p 0x1965320e610728d1883122082),(582,p 0x1955120e610728d1883122082),(232,p 0x1955120e610728d14830e1882),(465,p 0x5513c739839ca10840e1882),(465,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step8499 : Forces 13 101 7 [1,0,4,0,5,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18428⟩, True.intro⟩, step18429⟩, True.intro⟩, True.intro⟩, step18430⟩, step18431⟩, step18432⟩, True.intro⟩, step18433⟩, True.intro⟩
  decide +kernel

theorem step18434 : Forces 13 101 8 [1,0,4,0,5,0,6,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step18435 : Forces 13 101 8 [1,7,4,0,5,0,6,0,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step18436 : Forces 13 101 8 [1,0,4,7,5,0,6,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step18437 : Forces 13 101 8 [1,0,4,0,5,7,6,0,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8cb2620e290614828f1c831a3082),(909,p 0x19316a2a890838b14830e1882),(454,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step40970 : Forces 13 101 9 [1,0,4,0,5,0,6,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step40971 : Forces 13 101 9 [1,8,4,0,5,0,6,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step40972 : Forces 13 101 9 [1,0,4,8,5,0,6,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step40973 : Forces 13 101 9 [1,0,4,0,5,8,6,7,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step40974 : Forces 13 101 9 [1,0,4,0,5,0,6,7,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step40975 : Forces 13 101 9 [1,0,4,0,5,0,6,7,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step18438 : Forces 13 101 8 [1,0,4,0,5,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step40970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40971⟩, True.intro⟩, step40972⟩, True.intro⟩, step40973⟩, True.intro⟩, True.intro⟩, step40974⟩, True.intro⟩, step40975⟩, True.intro⟩
  decide +kernel

theorem step18439 : Forces 13 101 8 [1,0,4,0,5,0,6,0,7,3,0,2] [] Required := by
  refine priced 10002 [(231,p 0x64c5a862d264c41ca94628f1c831e3882),(840,p 0x64c5a862d254941c78e628b1483122082),(421,p 0x64c5a862d254941c78e628b10830e1882),(126,p 0x16b58f18c50e1882)] ?_
  decide +kernel

theorem step40976 : Forces 13 101 9 [1,0,4,0,5,0,6,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step40977 : Forces 13 101 9 [1,8,4,0,5,0,6,0,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40978 : Forces 13 101 9 [1,0,4,8,5,0,6,0,0,3,7,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step40979 : Forces 13 101 9 [1,0,4,0,5,8,6,0,0,3,7,2] [] Required := by
  refine priced 9997 [(71,p 0xcb2620e310614829120831e3882),(286,p 0xcb2620e310614828f1c83162882),(143,p 0x2e890838b14830e1882),(1571,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step224963 : Forces 13 101 12 [1,0,4,0,5,0,6,8,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step224964 : Forces 13 101 12 [1,11,4,0,5,0,6,8,0,3,7,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step224965 : Forces 13 101 12 [1,0,4,11,5,0,6,8,0,3,7,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e448314418818c3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step224966 : Forces 13 101 12 [1,0,4,0,5,11,6,8,0,3,7,2] [] Required := by
  refine priced 10000 [(833,p 0xc94940b14830e1882),(1667,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step224967 : Forces 13 101 12 [1,0,4,0,5,0,6,8,11,3,7,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step146420 : Forces 13 101 11 [1,0,4,0,5,0,6,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step224963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step224964⟩, True.intro⟩, step224965⟩, True.intro⟩, step224966⟩, True.intro⟩, True.intro⟩, step224967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85130 : Forces 13 101 10 [1,0,4,0,5,0,6,8,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146420
  decide +kernel

theorem step40980 : Forces 13 101 9 [1,0,4,0,5,0,6,8,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85130
  decide +kernel

theorem step40981 : Forces 13 101 9 [1,0,4,0,5,0,6,0,8,3,7,2] [] Required := by
  refine priced 10002 [(179,p 0x64a41c78e628d1883162882),(357,p 0x54941c78e628d18830e1882),(893,p 0x54941c78e628b14830e1882),(357,p 0x4c841c78e628b14830e1882),(178,p 0x1321071e318a14840e1882),(357,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step18440 : Forces 13 101 8 [1,0,4,0,5,0,6,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step40976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40977⟩, True.intro⟩, step40978⟩, True.intro⟩, step40979⟩, True.intro⟩, step40980⟩, step40981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8500 : Forces 13 101 7 [1,0,4,0,5,0,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18435⟩, True.intro⟩, step18436⟩, True.intro⟩, step18437⟩, True.intro⟩, step18438⟩, step18439⟩, True.intro⟩, step18440⟩, True.intro⟩
  decide +kernel

theorem step18441 : Forces 13 101 8 [1,0,4,0,5,0,0,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step85131 : Forces 13 101 10 [1,7,4,0,5,0,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85132 : Forces 13 101 10 [1,7,4,9,5,0,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step146421 : Forces 13 101 11 [1,7,4,0,5,9,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146422 : Forces 13 101 11 [1,7,4,10,5,9,0,6,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step146423 : Forces 13 101 11 [1,7,4,0,5,9,10,6,0,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94940949c68a41842082102),(6,p 0xc98b5152928162106),(1,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step146424 : Forces 13 101 11 [1,7,4,0,5,9,0,6,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step146425 : Forces 13 101 11 [1,7,4,0,5,9,0,6,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step85133 : Forces 13 101 10 [1,7,4,0,5,9,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146422⟩, True.intro⟩, True.intro⟩, step146423⟩, True.intro⟩, step146424⟩, True.intro⟩, step146425⟩, True.intro⟩
  decide +kernel

theorem step146426 : Forces 13 101 11 [1,7,4,0,5,0,9,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146427 : Forces 13 101 11 [1,7,4,10,5,0,9,6,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step146428 : Forces 13 101 11 [1,7,4,0,5,10,9,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step146429 : Forces 13 101 11 [1,7,4,0,5,0,9,6,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step146430 : Forces 13 101 11 [1,7,4,0,5,0,9,6,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step85134 : Forces 13 101 10 [1,7,4,0,5,0,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146427⟩, True.intro⟩, step146428⟩, True.intro⟩, True.intro⟩, step146429⟩, True.intro⟩, step146430⟩, True.intro⟩
  decide +kernel

theorem step85135 : Forces 13 101 10 [1,7,4,0,5,0,0,6,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step85136 : Forces 13 101 10 [1,7,4,0,5,0,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40982 : Forces 13 101 9 [1,7,4,0,5,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85132⟩, True.intro⟩, step85133⟩, step85134⟩, True.intro⟩, step85135⟩, True.intro⟩, step85136⟩, True.intro⟩
  decide +kernel

theorem step18442 : Forces 13 101 8 [1,7,4,0,5,0,0,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step40982
  decide +kernel

theorem step18443 : Forces 13 101 8 [1,0,4,7,5,0,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step40983 : Forces 13 101 9 [1,0,4,0,5,7,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step40984 : Forces 13 101 9 [1,8,4,0,5,7,0,6,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step40985 : Forces 13 101 9 [1,0,4,8,5,7,0,6,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step40986 : Forces 13 101 9 [1,0,4,0,5,7,8,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step40987 : Forces 13 101 9 [1,0,4,0,5,7,0,6,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step85137 : Forces 13 101 10 [1,0,4,0,5,7,0,6,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step85138 : Forces 13 101 10 [1,9,4,0,5,7,0,6,0,3,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step85139 : Forces 13 101 10 [1,0,4,9,5,7,0,6,0,3,8,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step85140 : Forces 13 101 10 [1,0,4,0,5,7,9,6,0,3,8,2] [] Required := by
  refine priced 10003 [(50,p 0x3262502d2714930f1c831a3082),(273,p 0x326250292714930f1c831a3082),(50,p 0x326250292712930d1883162882),(249,p 0x326250292712930d1883122082),(50,p 0x19312814938b1483122082),(149,p 0xa92940b14830e1882),(149,p 0x14948b14830e1882),(149,p 0x14948b10830e1882),(448,p 0x14948910830e1882),(100,p 0x525210840e1882),(49,p 0x4a5210840e1882),(100,p 0x25290e1882)] ?_
  decide +kernel

theorem step85141 : Forces 13 101 10 [1,0,4,0,5,7,0,6,9,3,8,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step40988 : Forces 13 101 9 [1,0,4,0,5,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step85137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85138⟩, True.intro⟩, step85139⟩, True.intro⟩, True.intro⟩, step85140⟩, True.intro⟩, step85141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18444 : Forces 13 101 8 [1,0,4,0,5,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step40983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40984⟩, True.intro⟩, step40985⟩, True.intro⟩, True.intro⟩, step40986⟩, True.intro⟩, step40987⟩, True.intro⟩, step40988⟩, True.intro⟩
  decide +kernel

theorem step40989 : Forces 13 101 9 [1,0,4,0,5,0,7,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step40990 : Forces 13 101 9 [1,8,4,0,5,0,7,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step40991 : Forces 13 101 9 [1,0,4,8,5,0,7,6,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step40992 : Forces 13 101 9 [1,0,4,0,5,8,7,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step40993 : Forces 13 101 9 [1,0,4,0,5,0,7,6,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step40994 : Forces 13 101 9 [1,0,4,0,5,0,7,6,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step18445 : Forces 13 101 8 [1,0,4,0,5,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step40989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40990⟩, True.intro⟩, step40991⟩, True.intro⟩, step40992⟩, True.intro⟩, True.intro⟩, step40993⟩, True.intro⟩, step40994⟩, True.intro⟩
  decide +kernel

theorem step18446 : Forces 13 101 8 [1,0,4,0,5,0,0,6,7,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step40995 : Forces 13 101 9 [1,0,4,0,5,0,0,6,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step40996 : Forces 13 101 9 [1,8,4,0,5,0,0,6,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40997 : Forces 13 101 9 [1,0,4,8,5,0,0,6,0,3,7,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step224968 : Forces 13 101 12 [1,0,4,0,5,8,0,6,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step224969 : Forces 13 101 12 [1,11,4,0,5,8,0,6,0,3,7,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step224970 : Forces 13 101 12 [1,0,4,11,5,8,0,6,0,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step224971 : Forces 13 101 12 [1,0,4,0,5,8,11,6,0,3,7,2] [] Required := by
  refine priced 40 [(4,p 0xc94940d14830e1882),(1,p 0xa92940d14830e1882),(4,p 0xa92940b10830e1882),(1,p 0x12948b10830e1882)] ?_
  decide +kernel

theorem step224972 : Forces 13 101 12 [1,0,4,0,5,8,0,6,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step146431 : Forces 13 101 11 [1,0,4,0,5,8,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step224968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step224969⟩, True.intro⟩, step224970⟩, True.intro⟩, True.intro⟩, step224971⟩, True.intro⟩, step224972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85142 : Forces 13 101 10 [1,0,4,0,5,8,0,6,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146431
  decide +kernel

theorem step40998 : Forces 13 101 9 [1,0,4,0,5,8,0,6,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85142
  decide +kernel

theorem step224973 : Forces 13 101 12 [1,0,4,0,5,0,8,6,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step224974 : Forces 13 101 12 [1,11,4,0,5,0,8,6,0,3,7,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step224975 : Forces 13 101 12 [1,0,4,11,5,0,8,6,0,3,7,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e448314418818c3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step224976 : Forces 13 101 12 [1,0,4,0,5,11,8,6,0,3,7,2] [] Required := by
  refine priced 10000 [(214,p 0x64c4a0624e29261292911c83162882),(143,p 0x1931281493911c83162882),(1786,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step224977 : Forces 13 101 12 [1,0,4,0,5,0,8,6,11,3,7,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step146432 : Forces 13 101 11 [1,0,4,0,5,0,8,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step224973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step224974⟩, True.intro⟩, step224975⟩, True.intro⟩, step224976⟩, True.intro⟩, True.intro⟩, step224977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85143 : Forces 13 101 10 [1,0,4,0,5,0,8,6,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146432
  decide +kernel

theorem step40999 : Forces 13 101 9 [1,0,4,0,5,0,8,6,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85143
  decide +kernel

theorem step41000 : Forces 13 101 9 [1,0,4,0,5,0,0,6,8,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step18447 : Forces 13 101 8 [1,0,4,0,5,0,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step40995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40996⟩, True.intro⟩, step40997⟩, True.intro⟩, step40998⟩, step40999⟩, True.intro⟩, step41000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8501 : Forces 13 101 7 [1,0,4,0,5,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18442⟩, True.intro⟩, step18443⟩, True.intro⟩, step18444⟩, step18445⟩, True.intro⟩, step18446⟩, True.intro⟩, step18447⟩, True.intro⟩
  decide +kernel

theorem step8502 : Forces 13 101 7 [1,0,4,0,5,0,0,0,6,3,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step18448 : Forces 13 101 8 [1,0,4,0,5,0,0,0,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step18449 : Forces 13 101 8 [1,7,4,0,5,0,0,0,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18450 : Forces 13 101 8 [1,0,4,7,5,0,0,0,0,3,6,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step18451 : Forces 13 101 8 [1,0,4,0,5,7,0,0,0,3,6,2] [] Required := by
  refine priced 8 [(1,p 0x1955120e60e728d14830e1882),(1,p 0xaa288e730b10830e1882)] ?_
  decide +kernel

theorem step18452 : Forces 13 101 8 [1,0,4,0,5,0,7,0,0,3,6,2] [] Required := by
  refine priced 10002 [(114,p 0x1964c41c890628f1c83162882),(113,p 0x1964a41c890628f1c83162882),(114,p 0x1964a41c890628d1883162882),(682,p 0x1954841c88e628b14830e1882),(1136,p 0x1544841c78c628b10830e1882),(682,p 0x4210)] ?_
  decide +kernel

theorem step146433 : Forces 13 101 11 [1,0,4,0,5,0,0,7,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step146434 : Forces 13 101 11 [1,10,4,0,5,0,0,7,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step146435 : Forces 13 101 11 [1,0,4,10,5,0,0,7,0,3,6,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step318236 : Forces 13 101 13 [1,0,4,0,5,10,0,7,0,3,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step318237 : Forces 13 101 13 [1,12,4,0,5,10,0,7,0,3,6,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0990730839468c41852082902),(1667,p 0x12948739c2108),(833,p 0x94a439ce),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step318238 : Forces 13 101 13 [1,0,4,12,5,10,0,7,0,3,6,2] [] Required := by
  refine priced 10000 [(48,p 0x64c4a0b94730939441c820e31a3082),(104,p 0x64c4a0b94730939439c81ce31a3082),(48,p 0x64c4a0b94730839439c81ce31a3082),(19,p 0x64c4a0b90730839439c81ce3162882),(200,p 0x1931282e41cc20e5162882),(200,p 0x1931282a41cc20e5162882),(19,p 0x192d282a41cc20e5162882),(19,p 0x192d282241cc1ce5162882),(57,p 0x192d282241cc1ce5122082),(38,p 0x1929282241cc1ce5122082),(19,p 0xa94941120e6122082),(915,p 0x1494911ce60e1882)] ?_
  decide +kernel

theorem step387304 : Forces 13 101 14 [1,0,4,0,5,10,12,7,0,3,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step448193 : Forces 13 101 17 [1,13,4,0,5,10,12,7,0,3,6,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step448194 : Forces 13 101 17 [1,13,4,16,5,10,12,7,0,3,6,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step448195 : Forces 13 101 17 [1,13,4,0,5,10,12,7,16,3,6,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step441163 : Forces 13 101 16 [1,13,4,0,5,10,12,7,0,3,6,2] [] Required := by
  refine splitGap ?_ step448193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424036 : Forces 13 101 15 [1,13,4,0,5,10,12,7,0,3,6,2] [] Required := by
  refine advance 4 6 ?_ step441163
  decide +kernel

theorem step387305 : Forces 13 101 14 [1,13,4,0,5,10,12,7,0,3,6,2] [] Required := by
  refine advance 0 2 ?_ step424036
  decide +kernel

theorem step387306 : Forces 13 101 14 [1,0,4,13,5,10,12,7,0,3,6,2] [] Required := by
  refine collision 2 5 5 7 22 ?_
  decide +kernel

theorem step387307 : Forces 13 101 14 [1,0,4,0,5,10,12,7,13,3,6,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step318239 : Forces 13 101 13 [1,0,4,0,5,10,12,7,0,3,6,2] [] Required := by
  refine splitGap ?_ step387304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387305⟩, True.intro⟩, step387306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318240 : Forces 13 101 13 [1,0,4,0,5,10,0,7,12,3,6,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step224978 : Forces 13 101 12 [1,0,4,0,5,10,0,7,0,3,6,2] [] Required := by
  refine splitGap ?_ step318236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318237⟩, True.intro⟩, step318238⟩, True.intro⟩, True.intro⟩, step318239⟩, True.intro⟩, step318240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146436 : Forces 13 101 11 [1,0,4,0,5,10,0,7,0,3,6,2] [] Required := by
  refine advance 9 12 ?_ step224978
  decide +kernel

theorem step318241 : Forces 13 101 13 [1,0,4,0,5,0,10,7,0,3,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step318242 : Forces 13 101 13 [1,12,4,0,5,0,10,7,0,3,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step318243 : Forces 13 101 13 [1,0,4,12,5,0,10,7,0,3,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step318244 : Forces 13 101 13 [1,0,4,0,5,12,10,7,0,3,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step318245 : Forces 13 101 13 [1,0,4,0,5,0,10,7,12,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step224979 : Forces 13 101 12 [1,0,4,0,5,0,10,7,0,3,6,2] [] Required := by
  refine splitGap ?_ step318241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318242⟩, True.intro⟩, step318243⟩, True.intro⟩, step318244⟩, True.intro⟩, True.intro⟩, step318245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146437 : Forces 13 101 11 [1,0,4,0,5,0,10,7,0,3,6,2] [] Required := by
  refine advance 9 12 ?_ step224979
  decide +kernel

theorem step146438 : Forces 13 101 11 [1,0,4,0,5,0,0,7,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step85144 : Forces 13 101 10 [1,0,4,0,5,0,0,7,0,3,6,2] [] Required := by
  refine splitGap ?_ step146433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step146434⟩, True.intro⟩, step146435⟩, True.intro⟩, step146436⟩, step146437⟩, True.intro⟩, step146438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41001 : Forces 13 101 9 [1,0,4,0,5,0,0,7,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step85144
  decide +kernel

theorem step18453 : Forces 13 101 8 [1,0,4,0,5,0,0,7,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41001
  decide +kernel

theorem step18454 : Forces 13 101 8 [1,0,4,0,5,0,0,0,7,3,6,2] [] Required := by
  refine priced 9998 [(105,p 0xcaa990628f1883162882),(489,p 0xca6990628f1483162882),(105,p 0xca678e628f1483162882),(175,p 0x9a278e628d14830e1882),(839,p 0x2689e318a14840e1882),(175,p 0x2279e318a14840a1082)] ?_
  decide +kernel

theorem step8503 : Forces 13 101 7 [1,0,4,0,5,0,0,0,0,3,6,2] [] Required := by
  refine splitGap ?_ step18448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18449⟩, True.intro⟩, step18450⟩, True.intro⟩, step18451⟩, step18452⟩, step18453⟩, step18454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3248 : Forces 13 101 6 [1,0,4,0,5,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8497⟩, True.intro⟩, step8498⟩, True.intro⟩, step8499⟩, step8500⟩, step8501⟩, step8502⟩, True.intro⟩, step8503⟩, True.intro⟩
  decide +kernel

end Pure13L101
