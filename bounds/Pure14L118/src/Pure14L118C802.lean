import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10936 : Forces 14 118 9 [1,0,0,0,4,0,6,0,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839320c51e6962882),(2,p 0x1b356a2aa9283911cc51a4922082),(2,p 0x356b26990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38201 : Forces 14 118 11 [1,8,0,0,4,0,6,0,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step72344 : Forces 14 118 12 [1,8,10,0,4,0,6,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72345 : Forces 14 118 12 [1,8,10,11,4,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step119415 : Forces 14 118 13 [1,8,10,0,4,11,6,0,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step119416 : Forces 14 118 13 [1,8,10,12,4,11,6,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step119417 : Forces 14 118 13 [1,8,10,0,4,11,6,12,0,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step119418 : Forces 14 118 13 [1,8,10,0,4,11,6,0,12,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step119419 : Forces 14 118 13 [1,8,10,0,4,11,6,0,0,7,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step72346 : Forces 14 118 12 [1,8,10,0,4,11,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119417⟩, step119418⟩, True.intro⟩, step119419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119420 : Forces 14 118 13 [1,8,10,0,4,0,6,11,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119421 : Forces 14 118 13 [1,8,10,12,4,0,6,11,0,7,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x1b356a366a502d272a518a1cc40c61863083182),(32,p 0x1b356a3662502d272a518a1cc40c61863083182),(21,p 0xd9ab51b312816939528c50e620630c3184),(9,p 0xd9ab51b312814939520c50e620630c3184),(22,p 0xd9ab51b2d2814939520c50e620630c3184),(9,p 0xd9ab51b2d2814939320c50e620630c3184),(459,p 0x6cd5a8d96940a49c99062873103186),(22,p 0x6cd5a8d94940a49c99062873103186),(9,p 0x6cd5a8d94940a49c99062863103186),(70,p 0x366ad45ca4a0524e4483143188),(168,p 0x366ad454a4a04a4e4473143188),(69,p 0x1b356a2a5250252722398a),(343,p 0xd9ab515292822398a),(57,p 0x29291e318a)] ?_
  decide +kernel

theorem step119422 : Forces 14 118 13 [1,8,10,0,4,12,6,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step119423 : Forces 14 118 13 [1,8,10,0,4,0,6,11,12,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step119424 : Forces 14 118 13 [1,8,10,0,4,0,6,11,0,7,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72347 : Forces 14 118 12 [1,8,10,0,4,0,6,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119421⟩, True.intro⟩, step119422⟩, True.intro⟩, True.intro⟩, step119423⟩, True.intro⟩, step119424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72348 : Forces 14 118 12 [1,8,10,0,4,0,6,0,11,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step72349 : Forces 14 118 12 [1,8,10,0,4,0,6,0,0,7,11,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step38202 : Forces 14 118 11 [1,8,10,0,4,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72345⟩, True.intro⟩, step72346⟩, True.intro⟩, step72347⟩, step72348⟩, True.intro⟩, step72349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38203 : Forces 14 118 11 [1,8,0,10,4,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 10001 [(645,p 0x6cd5a8dae520e4c8314398834518828c2),(323,p 0x6cd5a8caa520e44831439882c518828c2),(161,p 0x366ad455121071e398a24318818c2)] ?_
  decide +kernel

theorem step38204 : Forces 14 118 11 [1,8,0,0,4,10,6,0,0,7,0,3,2] [] Required := by
  refine priced 10003 [(794,p 0x6cd5a8daa520e250612828f34518828c2),(317,p 0x6cd5a8aa6420e210610828b24318818c2),(159,p 0x366ad4551210710830b1c318818c2)] ?_
  decide +kernel

theorem step72350 : Forces 14 118 12 [1,8,0,0,4,0,6,10,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step119425 : Forces 14 118 13 [1,8,11,0,4,0,6,10,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119426 : Forces 14 118 13 [1,8,11,12,4,0,6,10,0,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step119427 : Forces 14 118 13 [1,8,11,0,4,12,6,10,0,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step119428 : Forces 14 118 13 [1,8,11,0,4,0,6,10,12,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step119429 : Forces 14 118 13 [1,8,11,0,4,0,6,10,0,7,12,3,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step72351 : Forces 14 118 12 [1,8,11,0,4,0,6,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119426⟩, True.intro⟩, step119427⟩, True.intro⟩, True.intro⟩, step119428⟩, True.intro⟩, step119429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72352 : Forces 14 118 12 [1,8,0,11,4,0,6,10,0,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step72353 : Forces 14 118 12 [1,8,0,0,4,11,6,10,0,7,0,3,2] [] Required := by
  refine priced 9996 [(185,p 0x366ad46cd4a06a4e292614929144718838c2),(185,p 0x1b356a365250292712930f34518828c2),(926,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step72354 : Forces 14 118 12 [1,8,0,0,4,0,6,10,11,7,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72355 : Forces 14 118 12 [1,8,0,0,4,0,6,10,0,7,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step38205 : Forces 14 118 11 [1,8,0,0,4,0,6,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72351⟩, step72352⟩, True.intro⟩, step72353⟩, True.intro⟩, True.intro⟩, step72354⟩, True.intro⟩, step72355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38206 : Forces 14 118 11 [1,8,0,0,4,0,6,0,10,7,0,3,2] [] Required := by
  refine priced 10001 [(412,p 0x6cd5a86ad25ca41c992628f34518828c2),(103,p 0x6cd5a86ad25ca41c990628f34518828c2),(413,p 0x6cd5a86ad25ca41c990628f2c518828c2),(103,p 0x6cd5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step38207 : Forces 14 118 11 [1,8,0,0,4,0,6,0,0,7,10,3,2] [] Required := by
  refine priced 9998 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(790,p 0x154c841c78e628b1c318818c2),(526,p 0x21081218c6)] ?_
  decide +kernel

theorem step20586 : Forces 14 118 10 [1,8,0,0,4,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step38201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38202⟩, step38203⟩, True.intro⟩, step38204⟩, True.intro⟩, step38205⟩, step38206⟩, True.intro⟩, step38207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10937 : Forces 14 118 9 [1,8,0,0,4,0,6,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20586
  decide +kernel

theorem step20587 : Forces 14 118 10 [1,0,8,0,4,0,6,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72356 : Forces 14 118 12 [1,9,8,0,4,0,6,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72357 : Forces 14 118 12 [1,9,8,11,4,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step72358 : Forces 14 118 12 [1,9,8,0,4,11,6,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step72359 : Forces 14 118 12 [1,9,8,0,4,0,6,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step72360 : Forces 14 118 12 [1,9,8,0,4,0,6,0,11,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step72361 : Forces 14 118 12 [1,9,8,0,4,0,6,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step38208 : Forces 14 118 11 [1,9,8,0,4,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72357⟩, True.intro⟩, step72358⟩, True.intro⟩, step72359⟩, step72360⟩, True.intro⟩, step72361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20588 : Forces 14 118 10 [1,9,8,0,4,0,6,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38208
  decide +kernel

theorem step20589 : Forces 14 118 10 [1,0,8,9,4,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20590 : Forces 14 118 10 [1,0,8,0,4,9,6,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step20591 : Forces 14 118 10 [1,0,8,0,4,0,6,9,0,7,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20592 : Forces 14 118 10 [1,0,8,0,4,0,6,0,9,7,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step20593 : Forces 14 118 10 [1,0,8,0,4,0,6,0,0,7,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f1483162882),(357,p 0x154c941c88e628b1083122082),(358,p 0x154c941c88e628b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step10938 : Forces 14 118 9 [1,0,8,0,4,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20588⟩, True.intro⟩, step20589⟩, True.intro⟩, step20590⟩, True.intro⟩, step20591⟩, step20592⟩, True.intro⟩, step20593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10939 : Forces 14 118 9 [1,0,0,8,4,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 10003 [(787,p 0xd9ab51b5ca41c99062873106962882),(224,p 0xd9ab51754941c89062873105962882),(113,p 0x6cc5a8890838631838a1082)] ?_
  decide +kernel

theorem step10940 : Forces 14 118 9 [1,0,0,0,4,8,6,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(475,p 0xd9ab51b5ca41c520c29052279a3082),(118,p 0xd9ab51b5ca41c4a0c21051e6962882),(60,p 0xd9ab51554941c420c21051a58e1882),(297,p 0x366ad455321071648e1882),(89,p 0x3662d455321071238e1882),(296,p 0x3662d455121071238e1882)] ?_
  decide +kernel

theorem step10941 : Forces 14 118 9 [1,0,0,0,4,0,6,8,0,7,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step10942 : Forces 14 118 9 [1,0,0,0,4,0,6,0,8,7,0,3,2] [] Required := by
  refine priced 10003 [(43,p 0xd9ab50d5a4d96839528c51e7962882),(827,p 0xd9ab50d5a4b94839320c51e6962882),(130,p 0xd9ab50d5a4a94839120c51648e1882),(348,p 0x631838a1082)] ?_
  decide +kernel

theorem step10943 : Forces 14 118 9 [1,0,0,0,4,0,6,0,0,7,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839320c51e5962882),(357,p 0x2a99283911cc5164922082),(358,p 0x2a99283911cc51648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4662 : Forces 14 118 8 [1,0,0,0,4,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step10936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10937⟩, step10938⟩, step10939⟩, True.intro⟩, step10940⟩, True.intro⟩, step10941⟩, step10942⟩, True.intro⟩, step10943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10944 : Forces 14 118 9 [1,0,0,0,4,0,6,0,0,0,7,3,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6b94839320c51e6962882),(2,p 0xdaaa9283911cc51a4922082),(2,p 0xaa6990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10945 : Forces 14 118 9 [1,8,0,0,4,0,6,0,0,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db54941c890628f2c518828c2),(2,p 0x6d54c941c78e628b24318818c2),(1,p 0xaa6890838d18c51618c6),(2,p 0x26421018c61218c6),(1,p 0x264210)] ?_
  decide +kernel

theorem step10946 : Forces 14 118 9 [1,0,8,0,4,0,6,0,0,0,7,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db5ca41c990628f1883162882),(681,p 0x6d54c941c78e628b14830e1882),(682,p 0x5d34c841c78c628b10830e1882),(227,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step10947 : Forces 14 118 9 [1,0,0,8,4,0,6,0,0,0,7,3,2] [] Required := by
  refine collision 3 5 10 13 12 ?_
  decide +kernel

theorem step10948 : Forces 14 118 9 [1,0,0,0,4,8,6,0,0,0,7,3,2] [] Required := by
  refine collision 4 6 10 13 12 ?_
  decide +kernel

theorem step10949 : Forces 14 118 9 [1,0,0,0,4,0,6,8,0,0,7,3,2] [] Required := by
  refine priced 10000 [(188,p 0x6db352818939324c5226962882),(672,p 0x6d5252812939120c51a58e1882),(242,p 0x6d525281293911cc51658e1882),(215,p 0x6d5252812938f1cc51658e1882),(242,p 0x6d5252812938f1cc51648e1882),(323,p 0x1525291638a1082),(1183,p 0x25291238a1082)] ?_
  decide +kernel

theorem step10950 : Forces 14 118 9 [1,0,0,0,4,0,6,0,8,0,7,3,2] [] Required := by
  refine priced 10000 [(909,p 0x6cd524b94839324c51e6962882),(909,p 0x38a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step10951 : Forces 14 118 9 [1,0,0,0,4,0,6,0,0,8,7,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839320c51e5962882),(357,p 0x2a99283911cc5164922082),(358,p 0x2a99283911cc51648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4663 : Forces 14 118 8 [1,0,0,0,4,0,6,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step10944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10945⟩, step10946⟩, step10947⟩, True.intro⟩, step10948⟩, True.intro⟩, step10949⟩, step10950⟩, step10951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4664 : Forces 14 118 8 [1,0,0,0,4,0,0,6,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5055320c51e6962882),(2,p 0x36daa52504d11cc51a4922082),(2,p 0x36aa64a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20594 : Forces 14 118 10 [1,7,0,0,4,0,0,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step38209 : Forces 14 118 11 [1,7,9,0,4,0,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step38210 : Forces 14 118 11 [1,7,9,10,4,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step72362 : Forces 14 118 12 [1,7,9,0,4,10,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step72363 : Forces 14 118 12 [1,7,9,11,4,10,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step72364 : Forces 14 118 12 [1,7,9,0,4,10,11,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step72365 : Forces 14 118 12 [1,7,9,0,4,10,0,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step119430 : Forces 14 118 13 [1,7,9,0,4,10,0,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119431 : Forces 14 118 13 [1,7,9,12,4,10,0,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step153588 : Forces 14 118 14 [1,7,9,0,4,10,12,6,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153589 : Forces 14 118 14 [1,7,9,13,4,10,12,6,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step178911 : Forces 14 118 16 [1,7,9,0,4,10,12,6,13,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178912 : Forces 14 118 16 [1,7,9,15,4,10,12,6,13,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step178913 : Forces 14 118 16 [1,7,9,0,4,10,12,6,13,11,15,3,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step170116 : Forces 14 118 15 [1,7,9,0,4,10,12,6,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step178911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153590 : Forces 14 118 14 [1,7,9,0,4,10,12,6,13,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170116
  decide +kernel

theorem step153591 : Forces 14 118 14 [1,7,9,0,4,10,12,6,0,11,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119432 : Forces 14 118 13 [1,7,9,0,4,10,12,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step153588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153590⟩, True.intro⟩, step153591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153592 : Forces 14 118 14 [1,7,9,0,4,10,0,6,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153593 : Forces 14 118 14 [1,7,9,13,4,10,0,6,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step153594 : Forces 14 118 14 [1,7,9,0,4,10,13,6,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step153595 : Forces 14 118 14 [1,7,9,0,4,10,0,6,12,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step119433 : Forces 14 118 13 [1,7,9,0,4,10,0,6,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step153592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153593⟩, True.intro⟩, True.intro⟩, step153594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119434 : Forces 14 118 13 [1,7,9,0,4,10,0,6,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72366 : Forces 14 118 12 [1,7,9,0,4,10,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119431⟩, True.intro⟩, True.intro⟩, step119432⟩, True.intro⟩, step119433⟩, True.intro⟩, step119434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72367 : Forces 14 118 12 [1,7,9,0,4,10,0,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38211 : Forces 14 118 11 [1,7,9,0,4,10,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72363⟩, True.intro⟩, True.intro⟩, step72364⟩, True.intro⟩, step72365⟩, step72366⟩, step72367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38212 : Forces 14 118 11 [1,7,9,0,4,0,10,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step38213 : Forces 14 118 11 [1,7,9,0,4,0,0,6,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step72368 : Forces 14 118 12 [1,7,9,0,4,0,0,6,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72369 : Forces 14 118 12 [1,7,9,11,4,0,0,6,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step119435 : Forces 14 118 13 [1,7,9,0,4,11,0,6,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119436 : Forces 14 118 13 [1,7,9,12,4,11,0,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step153596 : Forces 14 118 14 [1,7,9,0,4,11,12,6,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153597 : Forces 14 118 14 [1,7,9,13,4,11,12,6,0,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step153598 : Forces 14 118 14 [1,7,9,0,4,11,12,6,13,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step153599 : Forces 14 118 14 [1,7,9,0,4,11,12,6,0,10,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119437 : Forces 14 118 13 [1,7,9,0,4,11,12,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step153596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153598⟩, True.intro⟩, step153599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153600 : Forces 14 118 14 [1,7,9,0,4,11,0,6,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153601 : Forces 14 118 14 [1,7,9,13,4,11,0,6,12,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step153602 : Forces 14 118 14 [1,7,9,0,4,11,13,6,12,10,0,3,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step153603 : Forces 14 118 14 [1,7,9,0,4,11,0,6,12,10,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step119438 : Forces 14 118 13 [1,7,9,0,4,11,0,6,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step153600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153601⟩, True.intro⟩, True.intro⟩, step153602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119439 : Forces 14 118 13 [1,7,9,0,4,11,0,6,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72370 : Forces 14 118 12 [1,7,9,0,4,11,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119436⟩, True.intro⟩, True.intro⟩, step119437⟩, True.intro⟩, step119438⟩, True.intro⟩, step119439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72371 : Forces 14 118 12 [1,7,9,0,4,0,11,6,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step72372 : Forces 14 118 12 [1,7,9,0,4,0,0,6,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step72373 : Forces 14 118 12 [1,7,9,0,4,0,0,6,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38214 : Forces 14 118 11 [1,7,9,0,4,0,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72369⟩, True.intro⟩, step72370⟩, step72371⟩, True.intro⟩, step72372⟩, True.intro⟩, step72373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38215 : Forces 14 118 11 [1,7,9,0,4,0,0,6,0,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x32a9294113463142908),(1,p 0x2e99294113463142908),(1,p 0x2a99294113463142908),(1,p 0xa9294913463142908)] ?_
  decide +kernel

theorem step20595 : Forces 14 118 10 [1,7,9,0,4,0,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38210⟩, True.intro⟩, step38211⟩, step38212⟩, True.intro⟩, step38213⟩, step38214⟩, step38215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20596 : Forces 14 118 10 [1,7,0,9,4,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(141,p 0xdb6d9a94154c9314418834618830c2),(141,p 0xdb6d9a94154c8314418834518828c2),(281,p 0xdb6d9694154c8314398834518828c2),(423,p 0xdb6b94941344831439882c518828c2),(282,p 0x36aa64a5044631818c6)] ?_
  decide +kernel

theorem step38216 : Forces 14 118 11 [1,7,0,0,4,9,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step72374 : Forces 14 118 12 [1,7,10,0,4,9,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step72375 : Forces 14 118 12 [1,7,10,11,4,9,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step72376 : Forces 14 118 12 [1,7,10,0,4,9,11,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step72377 : Forces 14 118 12 [1,7,10,0,4,9,0,6,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step119440 : Forces 14 118 13 [1,7,10,0,4,9,0,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119441 : Forces 14 118 13 [1,7,10,12,4,9,0,6,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119442 : Forces 14 118 13 [1,7,10,0,4,9,12,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step119443 : Forces 14 118 13 [1,7,10,0,4,9,0,6,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step119444 : Forces 14 118 13 [1,7,10,0,4,9,0,6,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72378 : Forces 14 118 12 [1,7,10,0,4,9,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119441⟩, True.intro⟩, True.intro⟩, step119442⟩, True.intro⟩, step119443⟩, True.intro⟩, step119444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72379 : Forces 14 118 12 [1,7,10,0,4,9,0,6,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step38217 : Forces 14 118 11 [1,7,10,0,4,9,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72375⟩, True.intro⟩, True.intro⟩, step72376⟩, True.intro⟩, step72377⟩, step72378⟩, step72379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38218 : Forces 14 118 11 [1,7,0,10,4,9,0,6,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step38219 : Forces 14 118 11 [1,7,0,0,4,9,10,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db64a4a0524e252612928f34518828c2),(869,p 0x1b6d5292812938d2c318818c2),(435,p 0xdaaa92940b1c318818c2)] ?_
  decide +kernel

theorem step38220 : Forces 14 118 11 [1,7,0,0,4,9,0,6,10,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612729134618830c2),(666,p 0x1b294a1073891c318818c2)] ?_
  decide +kernel

theorem step72380 : Forces 14 118 12 [1,7,0,0,4,9,0,6,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step119445 : Forces 14 118 13 [1,7,11,0,4,9,0,6,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119446 : Forces 14 118 13 [1,7,11,12,4,9,0,6,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119447 : Forces 14 118 13 [1,7,11,0,4,9,12,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step119448 : Forces 14 118 13 [1,7,11,0,4,9,0,6,12,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step170117 : Forces 14 118 15 [1,7,11,0,4,9,0,6,0,10,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step170118 : Forces 14 118 15 [1,7,11,14,4,9,0,6,0,10,12,3,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step170119 : Forces 14 118 15 [1,7,11,0,4,9,14,6,0,10,12,3,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step170120 : Forces 14 118 15 [1,7,11,0,4,9,0,6,14,10,12,3,2] [] Required := by
  refine priced 13 [(1,p 0xa92730839478c41852082902),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step153604 : Forces 14 118 14 [1,7,11,0,4,9,0,6,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step170117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170118⟩, True.intro⟩, True.intro⟩, step170119⟩, True.intro⟩, step170120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119449 : Forces 14 118 13 [1,7,11,0,4,9,0,6,0,10,12,3,2] [] Required := by
  refine advance 4 6 ?_ step153604
  decide +kernel

theorem step72381 : Forces 14 118 12 [1,7,11,0,4,9,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119446⟩, True.intro⟩, True.intro⟩, step119447⟩, True.intro⟩, step119448⟩, True.intro⟩, step119449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72382 : Forces 14 118 12 [1,7,0,11,4,9,0,6,0,10,0,3,2] [] Required := by
  refine priced 10004 [(541,p 0x366ad46cd4a0a92730939441c834618830c2),(270,p 0x366ad45ca4a0990730839439c82c518828c2),(270,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step72383 : Forces 14 118 12 [1,7,0,0,4,9,11,6,0,10,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(278,p 0xd9ab515292812938d2c418820c2),(555,p 0xd9ab515292812938d2c318818c2),(278,p 0xd9ab515292812938d24318818c2)] ?_
  decide +kernel

theorem step72384 : Forces 14 118 12 [1,7,0,0,4,9,0,6,11,10,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step72385 : Forces 14 118 12 [1,7,0,0,4,9,0,6,0,10,11,3,2] [] Required := by
  refine priced 10004 [(426,p 0xd9a941524e612729134618830c2),(212,p 0xa94941120e610728d2c418820c2),(213,p 0xa92941120e60e728d24318818c2),(851,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step38221 : Forces 14 118 11 [1,7,0,0,4,9,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72381⟩, step72382⟩, True.intro⟩, True.intro⟩, step72383⟩, True.intro⟩, step72384⟩, True.intro⟩, step72385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38222 : Forces 14 118 11 [1,7,0,0,4,9,0,6,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20597 : Forces 14 118 10 [1,7,0,0,4,9,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38217⟩, step38218⟩, True.intro⟩, True.intro⟩, step38219⟩, True.intro⟩, step38220⟩, step38221⟩, step38222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38223 : Forces 14 118 11 [1,7,0,0,4,0,9,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step72386 : Forces 14 118 12 [1,7,10,0,4,0,9,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step72387 : Forces 14 118 12 [1,7,10,11,4,0,9,6,0,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step72388 : Forces 14 118 12 [1,7,10,0,4,11,9,6,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step72389 : Forces 14 118 12 [1,7,10,0,4,0,9,6,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step119450 : Forces 14 118 13 [1,7,10,0,4,0,9,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119451 : Forces 14 118 13 [1,7,10,12,4,0,9,6,0,11,0,3,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step153605 : Forces 14 118 14 [1,7,10,0,4,12,9,6,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153606 : Forces 14 118 14 [1,7,10,13,4,12,9,6,0,11,0,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step170121 : Forces 14 118 15 [1,7,10,0,4,12,9,6,13,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step170122 : Forces 14 118 15 [1,7,10,14,4,12,9,6,13,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step170123 : Forces 14 118 15 [1,7,10,0,4,12,9,6,13,11,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step153607 : Forces 14 118 14 [1,7,10,0,4,12,9,6,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step170121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153608 : Forces 14 118 14 [1,7,10,0,4,12,9,6,0,11,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step119452 : Forces 14 118 13 [1,7,10,0,4,12,9,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step153605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153607⟩, True.intro⟩, step153608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119453 : Forces 14 118 13 [1,7,10,0,4,0,9,6,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step119454 : Forces 14 118 13 [1,7,10,0,4,0,9,6,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72390 : Forces 14 118 12 [1,7,10,0,4,0,9,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119451⟩, True.intro⟩, step119452⟩, True.intro⟩, True.intro⟩, step119453⟩, True.intro⟩, step119454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72391 : Forces 14 118 12 [1,7,10,0,4,0,9,6,0,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0xba64a503463142908)] ?_
  decide +kernel

theorem step38224 : Forces 14 118 11 [1,7,10,0,4,0,9,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72387⟩, True.intro⟩, step72388⟩, True.intro⟩, True.intro⟩, step72389⟩, step72390⟩, step72391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38225 : Forces 14 118 11 [1,7,0,10,4,0,9,6,0,0,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x6db6cd4a0524e4c9314418834518828c2),(416,p 0x6db5ca4a04a4e44831439882c518828c2),(209,p 0x6db5ca4a04a4e44831431882c518828c2),(208,p 0xdaa992940631818c6)] ?_
  decide +kernel

theorem step38226 : Forces 14 118 11 [1,7,0,0,4,10,9,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db64a4a0524e252612928f34518828c2),(869,p 0x1b6d5292812938d2c318818c2),(435,p 0xdaaa92940b1c318818c2)] ?_
  decide +kernel

theorem step72392 : Forces 14 118 12 [1,7,0,0,4,0,9,6,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step119455 : Forces 14 118 13 [1,7,11,0,4,0,9,6,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119456 : Forces 14 118 13 [1,7,11,12,4,0,9,6,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step119457 : Forces 14 118 13 [1,7,11,0,4,12,9,6,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step119458 : Forces 14 118 13 [1,7,11,0,4,0,9,6,10,12,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ab50d5a462d04c931478c41852082902),(322,p 0xd9ab50d5a45ad04c931478c41852082902),(323,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step119459 : Forces 14 118 13 [1,7,11,0,4,0,9,6,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step72393 : Forces 14 118 12 [1,7,11,0,4,0,9,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119456⟩, True.intro⟩, step119457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119458⟩, step119459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72394 : Forces 14 118 12 [1,7,0,11,4,0,9,6,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step72395 : Forces 14 118 12 [1,7,0,0,4,11,9,6,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step72396 : Forces 14 118 12 [1,7,0,0,4,0,9,6,10,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72397 : Forces 14 118 12 [1,7,0,0,4,0,9,6,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step38227 : Forces 14 118 11 [1,7,0,0,4,0,9,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72393⟩, step72394⟩, True.intro⟩, step72395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72396⟩, step72397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72398 : Forces 14 118 12 [1,7,0,0,4,0,9,6,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step119460 : Forces 14 118 13 [1,7,11,0,4,0,9,6,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119461 : Forces 14 118 13 [1,7,11,12,4,0,9,6,0,10,0,3,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step153609 : Forces 14 118 14 [1,7,11,0,4,12,9,6,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153610 : Forces 14 118 14 [1,7,11,13,4,12,9,6,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step153611 : Forces 14 118 14 [1,7,11,0,4,12,9,6,13,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step153612 : Forces 14 118 14 [1,7,11,0,4,12,9,6,0,10,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step119462 : Forces 14 118 13 [1,7,11,0,4,12,9,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step153609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153611⟩, True.intro⟩, step153612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119463 : Forces 14 118 13 [1,7,11,0,4,0,9,6,12,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step119464 : Forces 14 118 13 [1,7,11,0,4,0,9,6,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step72399 : Forces 14 118 12 [1,7,11,0,4,0,9,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119461⟩, True.intro⟩, step119462⟩, True.intro⟩, True.intro⟩, step119463⟩, True.intro⟩, step119464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72400 : Forces 14 118 12 [1,7,0,11,4,0,9,6,0,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step72401 : Forces 14 118 12 [1,7,0,0,4,11,9,6,0,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step72402 : Forces 14 118 12 [1,7,0,0,4,0,9,6,11,10,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step119465 : Forces 14 118 13 [1,7,0,0,4,0,9,6,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step119466 : Forces 14 118 13 [1,7,12,0,4,0,9,6,0,10,11,3,2] [] Required := by
  refine priced 3 [(1,p 0xa92940f18c5162106)] ?_
  decide +kernel

theorem step119467 : Forces 14 118 13 [1,7,0,12,4,0,9,6,0,10,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step119468 : Forces 14 118 13 [1,7,0,0,4,12,9,6,0,10,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step119469 : Forces 14 118 13 [1,7,0,0,4,0,9,6,12,10,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step72403 : Forces 14 118 12 [1,7,0,0,4,0,9,6,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step119465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119466⟩, step119467⟩, True.intro⟩, step119468⟩, True.intro⟩, True.intro⟩, step119469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38228 : Forces 14 118 11 [1,7,0,0,4,0,9,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72399⟩, step72400⟩, True.intro⟩, step72401⟩, True.intro⟩, True.intro⟩, step72402⟩, True.intro⟩, step72403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38229 : Forces 14 118 11 [1,7,0,0,4,0,9,6,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step20598 : Forces 14 118 10 [1,7,0,0,4,0,9,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38224⟩, step38225⟩, True.intro⟩, step38226⟩, True.intro⟩, True.intro⟩, step38227⟩, step38228⟩, step38229⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
