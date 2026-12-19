import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step346 : Forces 13 101 4 [0,2,0,0,0,1,0,0,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x196596594c939889e58a310b),(1,p 0x196596534c839879a4883109),(1,p 0x196594d34473986963863107),(6,p 0x18c603)] ?_
  decide +kernel

theorem step1352 : Forces 13 101 5 [3,2,0,0,0,1,0,0,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca649cc44f2c518828c2),(1,p 0xcb2cb29a641cc3cd24418820c2),(1,p 0xcb2ca69a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1353 : Forces 13 101 5 [3,2,4,0,0,1,0,0,0,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0x6596595d524e62278c41862083102),(385,p 0x65965955320e61e68a41852082902),(384,p 0x6596574d320e61e58841842082102),(289,p 0x6596554d120e61e58841842082102),(384,p 0x6596554d11ce61a58841842082102),(1026,p 0x6595534c739c294a),(353,p 0x65755344739c294a),(96,p 0xc630529444739c294a),(352,p 0x318c14a50739c294a)] ?_
  decide +kernel

theorem step1354 : Forces 13 101 5 [3,2,0,4,0,1,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e622414834618830c2),(52,p 0x65965965524e622414834518820c2),(769,p 0x65965955320e61e394824418820c2),(154,p 0x65965955120e61a314824418820c2),(154,p 0x6596534d120e61a314824418820c2),(307,p 0x64c5ac4210),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step1355 : Forces 13 101 5 [3,2,0,0,4,1,0,0,0,0,0,0] [] Required := by
  refine collision 0 2 4 6 5 ?_
  decide +kernel

theorem step1356 : Forces 13 101 5 [3,2,0,0,0,1,4,0,0,0,0,0] [] Required := by
  refine collision 0 2 5 7 5 ?_
  decide +kernel

theorem step1357 : Forces 13 101 5 [3,2,0,0,0,1,0,4,0,0,0,0] [] Required := by
  refine priced 10000 [(345,p 0x65965931282a51cc45134618830c2),(345,p 0x65965931282649cc44d34418820c2),(344,p 0x65965729282241cc3cd24418820c2),(345,p 0x65965325282241cc3491c318818c2),(1380,p 0x325ad6)] ?_
  decide +kernel

theorem step1358 : Forces 13 101 5 [3,2,0,0,0,1,0,0,4,0,0,0] [] Required := by
  refine priced 10002 [(238,p 0x65964c524caa51cc4cf34618830c2),(119,p 0x65964c524ca649cc4cf34618830c2),(595,p 0x65964c524aa649cc3cd24418820c2),(238,p 0x65964c5249a641cc3cd24418820c2),(120,p 0x65964c52499e39cc3cd1c318818c2),(119,p 0xc98b58629418c6),(238,p 0x64c5ac18c6),(119,p 0x3262d6)] ?_
  decide +kernel

theorem step1359 : Forces 13 101 5 [3,2,0,0,0,1,0,0,0,4,0,0] [] Required := by
  refine priced 10000 [(261,p 0x659316a32cae59cc4d134618830c2),(131,p 0x659316a32caa51cc4cf34618830c2),(262,p 0x659316a32aa641cc3cd24418820c2),(392,p 0x659316a2eaa241cc3cd24418820c2),(65,p 0x659316a2e9a241cc3cd24418820c2),(327,p 0x6592d6a2689e39cc3491c318818c2),(1503,p 0x325ad6),(3464,p 0x6318)] ?_
  decide +kernel

theorem step1360 : Forces 13 101 5 [3,2,0,0,0,1,0,0,0,0,4,0] [] Required := by
  refine priced 10002 [(444,p 0x64c62ccb2ca649cc44f34618820c2),(223,p 0x64c62ccb2ba649cc44d24418820c2),(222,p 0x64c62ccb29a641cc3cd24418820c2),(444,p 0x64c62ccae9a241cc3cd24418818c2),(223,p 0x64c62cca69a239cc3491c318818c2),(4000,p 0x6318)] ?_
  decide +kernel

theorem step9978 : Forces 13 101 7 [3,2,0,0,0,1,0,0,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step9979 : Forces 13 101 7 [3,2,6,0,0,1,0,0,0,0,0,4] [] Required := by
  refine priced 10000 [(133,p 0x1965965528e62278c41862083102),(22,p 0x1965965528e62268c41862083102),(155,p 0x1965965324e62268c41862083102),(132,p 0x1965955324e62268c41862082102),(354,p 0x196594d320e61e68841842082102),(133,p 0x196574d320e61e68841842082102),(354,p 0xcb2aa6890730d24420c2104),(841,p 0x195d34cf1ce61a2108)] ?_
  decide +kernel

theorem step9980 : Forces 13 101 7 [3,2,0,6,0,1,0,0,0,0,0,4] [] Required := by
  refine priced 9997 [(333,p 0x1965965528e622414834618830c2),(167,p 0x196595d324e622394824418820c2),(333,p 0x1965955320e61e314824418820c2),(167,p 0x1965755120e61e314824418820c2),(333,p 0x196574d120e61e314824418820c2)] ?_
  decide +kernel

theorem step9981 : Forces 13 101 7 [3,2,0,0,6,1,0,0,0,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x1965965524e612728f34618830c2),(666,p 0x196554d11ce60e728b1c318818c2),(667,p 0x325294)] ?_
  decide +kernel

theorem step9982 : Forces 13 101 7 [3,2,0,0,0,1,6,0,0,0,0,4] [] Required := by
  refine priced 10007 [(60,p 0x1965964c41c620c55344818840c2),(119,p 0x1965964c41c620c5513c718838c2),(138,p 0x196594c941c420c44f24418820c2),(774,p 0x196594c941c420c3cd24418820c2),(139,p 0x196554c841c420c3cd24418820c2),(278,p 0x196554c841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step9983 : Forces 13 101 7 [3,2,0,0,0,1,0,6,0,0,0,4] [] Required := by
  refine priced 10003 [(288,p 0x1965931282a51cc45134618830c2),(165,p 0x1965931282649cc44f34618830c2),(247,p 0x196592d282649cc44d24418820c2),(288,p 0x1965729282241cc3cd24418820c2),(41,p 0x1965525282241cc34d24418820c2),(370,p 0x1965525282241cc3491c318818c2)] ?_
  decide +kernel

theorem step9984 : Forces 13 101 7 [3,2,0,0,0,1,0,0,6,0,0,4] [] Required := by
  refine priced 10000 [(421,p 0x1964c524caa51cc4cf34618830c2),(211,p 0x1964c524aa649cc3cd24418820c2),(105,p 0x1964c524aa641cc3cd24418820c2),(316,p 0x1964c5249a641cc3cd24418820c2),(105,p 0x1964c5249a241cc3cd24418818c2),(210,p 0x195ca52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step9985 : Forces 13 101 7 [3,2,0,0,0,1,0,0,0,6,0,4] [] Required := by
  refine priced 5 [(1,p 0x19316a2eaa241cc3cd24418818c2)] ?_
  decide +kernel

theorem step21378 : Forces 13 101 8 [3,2,0,0,0,1,0,0,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21379 : Forces 13 101 8 [3,2,7,0,0,1,0,0,0,0,6,4] [] Required := by
  refine priced 10002 [(313,p 0x65965324e62268c41862083102),(624,p 0x6594d320e61e68841842082102),(313,p 0x6534d120e61a48841842082102),(1250,p 0x5d34cf1ce61a2108)] ?_
  decide +kernel

theorem step21380 : Forces 13 101 8 [3,2,0,7,0,1,0,0,0,0,6,4] [] Required := by
  refine priced 9999 [(333,p 0x65965528e622394834618830c2),(334,p 0x6595d324e622394824418820c2),(111,p 0x6595d120e61e314824418820c2),(555,p 0x6574d120e61e314824418820c2)] ?_
  decide +kernel

theorem step21381 : Forces 13 101 8 [3,2,0,0,7,1,0,0,0,0,6,4] [] Required := by
  refine priced 10005 [(541,p 0x65965324e612728f34618830c2),(135,p 0x65955120e60e728d24418818c2),(675,p 0x6574d120e60e728d1c318818c2),(90,p 0x32ba678e73091c318818c2),(181,p 0x2e9a278e73091c318818c2)] ?_
  decide +kernel

theorem step21382 : Forces 13 101 8 [3,2,0,0,0,1,7,0,0,0,6,4] [] Required := by
  refine priced 10003 [(159,p 0x65964b41c5a0c4d13c718838c2),(317,p 0x65954941c4a0c44f24418820c2),(794,p 0x6594c941c420c3cd24418820c2),(317,p 0x65344841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step48746 : Forces 13 101 9 [3,2,0,0,0,1,0,7,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48747 : Forces 13 101 9 [3,2,8,0,0,1,0,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step48748 : Forces 13 101 9 [3,2,0,8,0,1,0,7,0,0,6,4] [] Required := by
  refine priced 10000 [(333,p 0x32c98941528e622414834618830c2),(134,p 0x32c96941324e622394824418820c2),(66,p 0x32c94941324e622394824418820c2),(134,p 0x32c94941324e61e314824418820c2),(600,p 0x32b94941120e61e314824418820c2),(66,p 0x32a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step48749 : Forces 13 101 9 [3,2,0,0,8,1,0,7,0,0,6,4] [] Required := by
  refine priced 10004 [(667,p 0x32c98941528e612729134618830c2),(666,p 0x194c94a078e73091c318818c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step48750 : Forces 13 101 9 [3,2,0,0,0,1,8,7,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44d24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step48751 : Forces 13 101 9 [3,2,0,0,0,1,0,7,8,0,6,4] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step48752 : Forces 13 101 9 [3,2,0,0,0,1,0,7,0,8,6,4] [] Required := by
  refine priced 5 [(1,p 0x1729282241cc3cd24418818c2)] ?_
  decide +kernel

theorem step21383 : Forces 13 101 8 [3,2,0,0,0,1,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step48746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48747⟩, step48748⟩, step48749⟩, True.intro⟩, step48750⟩, True.intro⟩, step48751⟩, step48752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21384 : Forces 13 101 8 [3,2,0,0,0,1,0,0,7,0,6,4] [] Required := by
  refine priced 9997 [(444,p 0x64c524caa51cc4cf34618830c2),(223,p 0x64c524aa649cc3cd24418820c2),(444,p 0x64c5249a641cc3cd24418820c2),(222,p 0x64a52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step21385 : Forces 13 101 8 [3,2,0,0,0,1,0,0,0,7,6,4] [] Required := by
  refine priced 10000 [(1333,p 0x32aa241cc3cd24418820c2),(667,p 0x2a9a241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step9986 : Forces 13 101 7 [3,2,0,0,0,1,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step21378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21379⟩, step21380⟩, step21381⟩, True.intro⟩, step21382⟩, step21383⟩, step21384⟩, step21385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3957 : Forces 13 101 6 [3,2,0,0,0,1,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step9978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9979⟩, step9980⟩, step9981⟩, True.intro⟩, step9982⟩, step9983⟩, step9984⟩, step9985⟩, step9986⟩, True.intro⟩
  decide +kernel

theorem step1361 : Forces 13 101 5 [3,2,0,0,0,1,0,0,0,0,0,4] [] Required := by
  refine advance 0 2 ?_ step3957
  decide +kernel

theorem step347 : Forces 13 101 4 [3,2,0,0,0,1,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step1352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1353⟩, step1354⟩, step1355⟩, True.intro⟩, step1356⟩, step1357⟩, step1358⟩, step1359⟩, step1360⟩, step1361⟩
  decide +kernel

theorem step348 : Forces 13 101 4 [0,2,3,0,0,1,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(10,p 0xcb2cb2caa51cc4cf1c830c410d),(147,p 0xcb2cb2ba649cc4cf1c830c410d),(10,p 0xcb2cb2ba649cc44d18830c410d),(629,p 0xcb2cb2ba649cc44d1883084109),(216,p 0xcb2cb2aa641cc3cd1083084109),(216,p 0xcb2caa9a241cc3491083084109),(245,p 0x65965344f1ce61a4884187),(246,p 0x6595d344f1ce60c5287),(540,p 0xc96b583),(2741,p 0x18c603)] ?_
  decide +kernel

theorem step349 : Forces 13 101 4 [0,2,0,3,0,1,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(208,p 0xcb2cb2cae59cc44829068c310d),(209,p 0xcb2cb2ca649cc44829068c310d),(833,p 0xcb2cb29a641cc3c62904883109),(139,p 0x659314a108405),(278,p 0x19316b108405),(3333,p 0x18c603)] ?_
  decide +kernel

theorem step350 : Forces 13 101 4 [0,2,0,0,3,1,0,0,0,0,0,0] [] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca649cc20e51e58a310b),(1,p 0xcb2cb29a641cc1ce51a4883109),(1,p 0x6596534d11ce6163863107),(6,p 0x18c603)] ?_
  decide +kernel

theorem step351 : Forces 13 101 4 [0,2,0,0,0,1,3,0,0,0,0,0] [] Required := by
  refine priced 18 [(1,p 0xcb2cb2c92838941889e58a310b),(1,p 0xcb2cb2992838841879a4883109),(1,p 0x6596534c841c6963863107),(6,p 0x18c603)] ?_
  decide +kernel

theorem step352 : Forces 13 101 4 [0,2,0,0,0,1,0,3,0,0,0,0] [] Required := by
  refine priced 10002 [(335,p 0xcb2cb262504c93988a268c310d),(104,p 0xcb2cb262504c939889a6883109),(335,p 0xcb2cb262504c939889a4883109),(105,p 0xcb2cb2625044839889a4883109),(167,p 0xcb2caa4a5044839869a4883109),(126,p 0xcb2ca64a5044839869a4863107),(334,p 0xcb2ca64a504483986923863107),(42,p 0x32c94a505),(188,p 0xc98b585),(42,p 0x18c605),(3222,p 0x18c603)] ?_
  decide +kernel

theorem step353 : Forces 13 101 4 [0,2,0,0,0,1,0,0,3,0,0,0] [] Required := by
  refine priced 10002 [(441,p 0xcb2c98a4994c939899e68c3109),(147,p 0xcb2c98a4994c939879a4883109),(687,p 0xcb2c98a4934c839879a4883109),(49,p 0xcb2c98a4933c739879a3863107),(147,p 0x1965529492678e73062943863107),(3823,p 0x18c603)] ?_
  decide +kernel

theorem step354 : Forces 13 101 4 [0,2,0,0,0,1,0,0,0,3,0,0] [] Required := by
  refine priced 9998 [(45,p 0xcb262d46595cb3989a278c310d),(128,p 0xcb262d46595cb3988a268c310d),(45,p 0xcb262d465954a39889e68c310d),(21,p 0xcb262d465944839889e6883109),(12,p 0xcb262d465944839889a4883109),(145,p 0xcb262d465944839879a4883109),(160,p 0xcb262d465544839879a4883109),(602,p 0xcb262d45d544839879a4883109),(21,p 0xcb262d45d544839879a4863107),(157,p 0xcb262d45d544839879a3863107),(20,p 0xcb262d45d344839879a3863107),(140,p 0xcb262d45d144839879a3863107),(66,p 0xcb262d44d14483986923863107),(140,p 0xcb262d44d13c73986923863107),(3298,p 0x18c603)] ?_
  decide +kernel

theorem step355 : Forces 13 101 4 [0,2,0,0,0,1,0,0,0,0,3,0] [] Required := by
  refine priced 10002 [(444,p 0xc98c5996594c939889e68c3109),(223,p 0xc98c5996574c939889a4883109),(222,p 0xc98c5996534c839879a4883109),(444,p 0xc98c5995d344839879a4883107),(223,p 0xc98c5994d34473986923863107),(2000,p 0xc98c585)] ?_
  decide +kernel

theorem step1362 : Forces 13 101 5 [0,2,0,0,0,1,0,0,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x6596594c939889e58a310b),(1,p 0x6596534c839879a4883109),(1,p 0x6594d34473986963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3958 : Forces 13 101 6 [4,2,0,0,0,1,0,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step3959 : Forces 13 101 6 [4,2,5,0,0,1,0,0,0,0,0,3] [] Required := by
  refine priced 10002 [(323,p 0x1965965528e62268c41862083102),(161,p 0x1965965324e62268c41862083102),(322,p 0x196574d120e61a48841842082102),(323,p 0xcb2aa6890730d24420c2104),(323,p 0x6575533c73986922106),(161,p 0x6554d33c73986922106),(968,p 0x1955344f1ce61a2108)] ?_
  decide +kernel

theorem step3960 : Forces 13 101 6 [4,2,0,5,0,1,0,0,0,0,0,3] [] Required := by
  refine priced 9999 [(345,p 0x1965965524e622414834618828c2),(689,p 0x1965955320e61e394824418820c2),(115,p 0x1965955120e61a314824418820c2),(230,p 0x196554d120e61a314824418820c2),(230,p 0xc5ac4210)] ?_
  decide +kernel

theorem step3961 : Forces 13 101 6 [4,2,0,0,5,1,0,0,0,0,0,3] [] Required := by
  refine collision 0 2 4 6 6 ?_
  decide +kernel

theorem step3962 : Forces 13 101 6 [4,2,0,0,0,1,5,0,0,0,0,3] [] Required := by
  refine collision 0 2 5 7 6 ?_
  decide +kernel

theorem step3963 : Forces 13 101 6 [4,2,0,0,0,1,0,5,0,0,0,3] [] Required := by
  refine priced 10001 [(395,p 0x1965931282a51cc45134618830c2),(131,p 0x1965931282a51cc44d34618830c2),(132,p 0x196592d282649cc44d24418820c2),(263,p 0x1965929282241cc3cd24418820c2),(66,p 0x1965529282241cc34924418818c2),(329,p 0x1965325282241cc3491c318818c2),(1710,p 0x5ad6)] ?_
  decide +kernel

theorem step3964 : Forces 13 101 6 [4,2,0,0,0,1,0,0,5,0,0,3] [] Required := by
  refine priced 9998 [(399,p 0x1964c524caa51cc4cf34618830c2),(42,p 0x1964c524ca649cc3cd34618820c2),(134,p 0x1964c524ba649cc3cd24418820c2),(483,p 0x1964c5249a641cc3cd24418820c2),(133,p 0x1964c5249a641cc3cd24418818c2),(21,p 0x1964b52499e39cc3491c318818c2),(119,p 0x32b94a4933c7398314a1c318818c2),(1374,p 0x5ad6)] ?_
  decide +kernel

theorem step3965 : Forces 13 101 6 [4,2,0,0,0,1,0,0,0,5,0,3] [] Required := by
  refine priced 9998 [(45,p 0x19316a32cae59cc4d13c618830c2),(128,p 0x19316a32cae59cc45134618830c2),(45,p 0x19316a32caa51cc44f34618830c2),(21,p 0x19316a32ca241cc44f34418820c2),(12,p 0x19316a32ca241cc44d24418820c2),(145,p 0x19316a32ca241cc3cd24418820c2),(160,p 0x19316a32aa241cc3cd24418820c2),(602,p 0x19316a2eaa241cc3cd24418820c2),(21,p 0x19316a2eaa241cc3cd24318818c2),(157,p 0x19316a2eaa241cc3cd1c318818c2),(20,p 0x19316a2e9a241cc3cd1c318818c2),(140,p 0x19316a2e8a241cc3cd1c318818c2),(66,p 0x19316a268a241cc3491c318818c2),(140,p 0x19316a2689e39cc3491c318818c2)] ?_
  decide +kernel

theorem step21386 : Forces 13 101 8 [4,2,0,0,0,1,0,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21387 : Forces 13 101 8 [4,2,7,0,0,1,0,0,0,0,5,3] [] Required := by
  refine priced 10002 [(313,p 0x65965324e62268c41862083102),(624,p 0x6594d320e61e68841842082102),(313,p 0x6534d120e61a48841842082102),(1250,p 0x5d34cf1ce61a2108)] ?_
  decide +kernel

theorem step21388 : Forces 13 101 8 [4,2,0,7,0,1,0,0,0,0,5,3] [] Required := by
  refine priced 9998 [(333,p 0x65965528e622414834618830c2),(334,p 0x65955324e61e394824418820c2),(333,p 0x65955120e61e314824418820c2),(333,p 0x6574d120e61e314824418820c2),(334,p 0x4210)] ?_
  decide +kernel

theorem step21389 : Forces 13 101 8 [4,2,0,0,7,1,0,0,0,0,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step21390 : Forces 13 101 8 [4,2,0,0,0,1,7,0,0,0,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step99367 : Forces 13 101 10 [4,2,0,0,0,1,0,7,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99368 : Forces 13 101 10 [4,2,9,0,0,1,0,7,0,0,5,3] [] Required := by
  refine priced 10000 [(714,p 0x32c98941324e62268c41862082102),(715,p 0x194c94a0890730d24420c2104),(714,p 0x2e992940f1ce61a2108)] ?_
  decide +kernel

theorem step165436 : Forces 13 101 11 [4,2,0,9,0,1,0,7,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165437 : Forces 13 101 11 [4,2,10,9,0,1,0,7,0,0,5,3] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0a94731120a40c51862883142),(334,p 0x32a94941324e61a3148),(666,p 0x32a94941120e61a3148),(334,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step165438 : Forces 13 101 11 [4,2,0,9,10,1,0,7,0,0,5,3] [] Required := by
  refine priced 9997 [(568,p 0x1964c4a0a94730939441c834618830c2),(227,p 0x1964c4a0992730839439c834618830c2),(114,p 0xcaa4a5044839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step165439 : Forces 13 101 11 [4,2,0,9,0,1,10,7,0,0,5,3] [] Required := by
  refine priced 10001 [(976,p 0x1964a4a04a4e252622394824418820c2),(244,p 0x65525281e314824418820c2),(243,p 0x65525281a314824418820c2),(244,p 0x65525281a314824418818c2),(244,p 0x5294)] ?_
  decide +kernel

theorem step165440 : Forces 13 101 11 [4,2,0,9,0,1,0,7,10,0,5,3] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step252729 : Forces 13 101 12 [4,2,0,9,0,1,0,7,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252730 : Forces 13 101 12 [4,2,11,9,0,1,0,7,0,10,5,3] [] Required := by
  refine priced 9997 [(45,p 0x64c4a0b96731320a40e51862883142),(128,p 0x64c4a0b96731120a40c51862883142),(45,p 0x64c4a0a9473111ca40c51862883142),(21,p 0x1931282241cc4472903146),(12,p 0xc98941120e6223148),(145,p 0xc98941120e61e3148),(160,p 0xc94941120e61e3148),(780,p 0xb94941120e61e3148),(20,p 0xb92941120e61e3148),(140,p 0x16949120e61e3148),(66,p 0x4a52448398314a),(140,p 0x4a523c7398314a)] ?_
  decide +kernel

theorem step252731 : Forces 13 101 12 [4,2,0,9,11,1,0,7,0,10,5,3] [] Required := by
  refine priced 50 [(3,p 0x64c4a0992730839441c834618830c2),(2,p 0x64c4a0992730839441c82c418820c2)] ?_
  decide +kernel

theorem step252732 : Forces 13 101 12 [4,2,0,9,0,1,11,7,0,10,5,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step252733 : Forces 13 101 12 [4,2,0,9,0,1,0,7,11,10,5,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step165441 : Forces 13 101 11 [4,2,0,9,0,1,0,7,0,10,5,3] [] Required := by
  refine splitGap ?_ step252729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252730⟩, True.intro⟩, step252731⟩, True.intro⟩, step252732⟩, True.intro⟩, step252733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99369 : Forces 13 101 10 [4,2,0,9,0,1,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step165436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165437⟩, True.intro⟩, step165438⟩, True.intro⟩, step165439⟩, True.intro⟩, step165440⟩, step165441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99370 : Forces 13 101 10 [4,2,0,0,9,1,0,7,0,0,5,3] [] Required := by
  refine priced 10004 [(667,p 0x32c98941528e612729134618830c2),(666,p 0x194c94a078e73091c318818c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step99371 : Forces 13 101 10 [4,2,0,0,0,1,9,7,0,0,5,3] [] Required := by
  refine priced 10002 [(781,p 0x32c94940949c4a4c44f24418820c2),(313,p 0x32a92940949c4a4c44d24418820c2),(156,p 0xca64a503cd24318818c2),(938,p 0xca64a503491c318818c2),(1093,p 0x2108)] ?_
  decide +kernel

theorem step99372 : Forces 13 101 10 [4,2,0,0,0,1,0,7,9,0,5,3] [] Required := by
  refine priced 25 [(1,p 0x32629231482649cc44f34618830c2),(2,p 0x3262922d482649cc44d24418820c2)] ?_
  decide +kernel

theorem step165442 : Forces 13 101 11 [4,2,0,0,0,1,0,7,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165443 : Forces 13 101 11 [4,2,10,0,0,1,0,7,0,9,5,3] [] Required := by
  refine priced 9998 [(1034,p 0xc96941120e61e68841842082102),(345,p 0xa92941120e61a68841842082102),(1724,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step252734 : Forces 13 101 12 [4,2,0,10,0,1,0,7,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252735 : Forces 13 101 12 [4,2,11,10,0,1,0,7,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step252736 : Forces 13 101 12 [4,2,0,10,11,1,0,7,0,9,5,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step252737 : Forces 13 101 12 [4,2,0,10,0,1,11,7,0,9,5,3] [] Required := by
  refine priced 10002 [(455,p 0x64b4a04a4e252622394824418820c2),(909,p 0x1729281e314824418820c2),(454,p 0x1525281e314824318818c2)] ?_
  decide +kernel

theorem step252738 : Forces 13 101 12 [4,2,0,10,0,1,0,7,11,9,5,3] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165444 : Forces 13 101 11 [4,2,0,10,0,1,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step252734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252735⟩, True.intro⟩, step252736⟩, True.intro⟩, step252737⟩, True.intro⟩, step252738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348772 : Forces 13 101 13 [4,2,0,0,10,1,0,7,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348773 : Forces 13 101 13 [4,2,12,0,10,1,0,7,0,9,5,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step348774 : Forces 13 101 13 [4,2,0,12,10,1,0,7,0,9,5,3] [] Required := by
  refine priced 5001 [(435,p 0x64c4a0992730839439c834618820c2),(217,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step348775 : Forces 13 101 13 [4,2,0,0,10,1,12,7,0,9,5,3] [] Required := by
  refine priced 16 [(1,p 0x64c4a0524e252612929134518828c2),(2,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step348776 : Forces 13 101 13 [4,2,0,0,10,1,0,7,12,9,5,3] [] Required := by
  refine priced 9996 [(45,p 0x172ce61272913c618830c2),(128,p 0x172ce610729134618830c2),(45,p 0x1528e610728f34618830c2),(21,p 0x1120e610728f34418820c2),(12,p 0x1120e610728d24418820c2),(907,p 0x1120e60e728d24418820c2),(21,p 0x1120e60e728d24318818c2),(317,p 0x1120e60e728d1c318818c2),(66,p 0x89073091c318818c2),(140,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step252739 : Forces 13 101 12 [4,2,0,0,10,1,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step348772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348773⟩, step348774⟩, True.intro⟩, True.intro⟩, step348775⟩, True.intro⟩, step348776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165445 : Forces 13 101 11 [4,2,0,0,10,1,0,7,0,9,5,3] [] Required := by
  refine advance 4 6 ?_ step252739
  decide +kernel

theorem step165446 : Forces 13 101 11 [4,2,0,0,0,1,10,7,0,9,5,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step165447 : Forces 13 101 11 [4,2,0,0,0,1,0,7,10,9,5,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step99373 : Forces 13 101 10 [4,2,0,0,0,1,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step165442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165443⟩, step165444⟩, step165445⟩, True.intro⟩, step165446⟩, True.intro⟩, step165447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48753 : Forces 13 101 9 [4,2,0,0,0,1,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step99367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99368⟩, step99369⟩, step99370⟩, True.intro⟩, step99371⟩, True.intro⟩, step99372⟩, step99373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21391 : Forces 13 101 8 [4,2,0,0,0,1,0,7,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48753
  decide +kernel

theorem step99374 : Forces 13 101 10 [4,2,0,0,0,1,0,0,7,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99375 : Forces 13 101 10 [4,2,9,0,0,1,0,0,7,0,5,3] [] Required := by
  refine priced 33 [(1,p 0x32629265324e62278c41862082902),(3,p 0x3262924d320e61e68841842082102),(3,p 0x5a944cf1ce61a2108),(2,p 0x4210)] ?_
  decide +kernel

theorem step99376 : Forces 13 101 10 [4,2,0,9,0,1,0,0,7,0,5,3] [] Required := by
  refine priced 10001 [(54,p 0x32629265930e626414834618830c2),(484,p 0x32629265324e622394834618820c2),(107,p 0x32629265324e61e394824418820c2),(645,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step99377 : Forces 13 101 10 [4,2,0,0,9,1,0,0,7,0,5,3] [] Required := by
  refine priced 9999 [(214,p 0x3262926572ce612728f34618830c2),(357,p 0x32629265324e612728f34618830c2),(572,p 0x3262924d120e60e728d24318818c2),(286,p 0x2d4a2678e73091c318818c2)] ?_
  decide +kernel

theorem step99378 : Forces 13 101 10 [4,2,0,0,0,1,9,0,7,0,5,3] [] Required := by
  refine priced 9999 [(81,p 0x32629264c41c620c4d33c718838c2),(1179,p 0x3262924c941c4a0c3cd24418820c2),(285,p 0x3262924c841c420c3cd24318818c2),(244,p 0x842069218c6),(81,p 0x69218c6),(244,p 0x629418c6)] ?_
  decide +kernel

theorem step99379 : Forces 13 101 10 [4,2,0,0,0,1,0,9,7,0,5,3] [] Required := by
  refine priced 25 [(1,p 0x32629231482649cc44f34618830c2),(2,p 0x3262922d482649cc44d24418820c2)] ?_
  decide +kernel

theorem step99380 : Forces 13 101 10 [4,2,0,0,0,1,0,0,7,9,5,3] [] Required := by
  refine priced 10001 [(1667,p 0xaa241cc3cd24318818c2),(833,p 0x99e39cc34924318818c2)] ?_
  decide +kernel

theorem step48754 : Forces 13 101 9 [4,2,0,0,0,1,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step99374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99375⟩, step99376⟩, step99377⟩, True.intro⟩, step99378⟩, step99379⟩, True.intro⟩, step99380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21392 : Forces 13 101 8 [4,2,0,0,0,1,0,0,7,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48754
  decide +kernel

theorem step21393 : Forces 13 101 8 [4,2,0,0,0,1,0,0,0,7,5,3] [] Required := by
  refine priced 10000 [(1333,p 0x32aa241cc3cd24418820c2),(667,p 0x2a9a241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step9987 : Forces 13 101 7 [4,2,0,0,0,1,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step21386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21387⟩, step21388⟩, step21389⟩, True.intro⟩, step21390⟩, step21391⟩, step21392⟩, step21393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3966 : Forces 13 101 6 [4,2,0,0,0,1,0,0,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step9987
  decide +kernel

theorem step1363 : Forces 13 101 5 [4,2,0,0,0,1,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step3958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3959⟩, step3960⟩, step3961⟩, True.intro⟩, step3962⟩, step3963⟩, step3964⟩, step3965⟩, step3966⟩, True.intro⟩
  decide +kernel

theorem step1364 : Forces 13 101 5 [0,2,4,0,0,1,0,0,0,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x32cb2aa649cc44d1883084109),(1,p 0x196534cf1ce61a4884187)] ?_
  decide +kernel

theorem step1365 : Forces 13 101 5 [0,2,0,4,0,1,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(161,p 0x32cb2caa51cc44829068c310d),(323,p 0x32cb2caa51cc44829068c3109),(161,p 0x32cb2aa641cc3c72904883109),(161,p 0x32cb29a641cc3c62904883109),(162,p 0x32cb29a241cc3c62904883109),(161,p 0x32cb29a241cc3462904883109),(161,p 0x32caa9a241cc3462904883109),(807,p 0x18b583)] ?_
  decide +kernel

theorem step1366 : Forces 13 101 5 [0,2,0,0,4,1,0,0,0,0,0,3] [] Required := by
  refine priced 9999 [(215,p 0x32cb2ca649cc24e51e68c310d),(430,p 0x32cb2ca649cc20e51e58a310b),(968,p 0x32caa9a239cc1ce51a3863107),(107,p 0x32a92948739c3863105),(215,p 0x195494a43863105),(108,p 0x316b129485)] ?_
  decide +kernel

theorem step1367 : Forces 13 101 5 [0,2,0,0,0,1,4,0,0,0,0,3] [] Required := by
  refine priced 9996 [(135,p 0x32cb2c98838c4189a2890310f),(135,p 0x32cb2c98838c4189a278e310f),(811,p 0x32cb2992838841879a4883109),(270,p 0x32caa89083884187923863107)] ?_
  decide +kernel

theorem step1368 : Forces 13 101 5 [0,2,0,0,0,1,0,4,0,0,0,3] [] Required := by
  refine priced 10001 [(455,p 0x32cb2625054a3988a268c310d),(170,p 0x32cb262504c939889a68c3109),(170,p 0x32cb262504c939889a4883109),(228,p 0x32caa4a504483986924883107),(227,p 0x32ca64a504483986923863107),(341,p 0xc94a505),(1136,p 0x16b585)] ?_
  decide +kernel

theorem step1369 : Forces 13 101 5 [0,2,0,0,0,1,0,0,4,0,0,3] [] Required := by
  refine priced 10002 [(448,p 0x32c98a49954939899e68c310b),(74,p 0x32c98a4994c939879a4883109),(75,p 0x32c98a4954c939879a4883109),(522,p 0x32c98a4934c839879a4883109),(75,p 0x32c98a4934c839879a4883107),(37,p 0x32c96a4933c73986923863107),(187,p 0x32b94a4933c73986923863107),(1045,p 0x16b585)] ?_
  decide +kernel

theorem step1370 : Forces 13 101 5 [0,2,0,0,0,1,0,0,0,4,0,3] [] Required := by
  refine priced 6 [(1,p 0x3262d465544839889a4883109)] ?_
  decide +kernel

theorem step1371 : Forces 13 101 5 [0,2,0,0,0,1,0,0,0,0,4,3] [] Required := by
  refine priced 10001 [(441,p 0x196594c939889e68c3109),(294,p 0x196554c939889a4883109),(74,p 0x196554c839879a4883109),(73,p 0x1965544839879a4883109),(74,p 0x1965344839879a4883109),(368,p 0x195d344839879a4883107),(110,p 0x194d34483986923863107),(110,p 0x194d33c73986923863107)] ?_
  decide +kernel

theorem step356 : Forces 13 101 4 [0,2,0,0,0,1,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step1362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1363⟩, True.intro⟩, step1364⟩, step1365⟩, step1366⟩, True.intro⟩, step1367⟩, step1368⟩, step1369⟩, step1370⟩, step1371⟩, True.intro⟩
  decide +kernel

theorem step70 : Forces 13 101 3 [0,2,0,0,0,1,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step347⟩, True.intro⟩, step348⟩, step349⟩, step350⟩, True.intro⟩, step351⟩, step352⟩, step353⟩, step354⟩, step355⟩, step356⟩
  decide +kernel

theorem step71 : Forces 13 101 3 [0,0,2,0,0,1,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(10,p 0x1965965954a39899e390634d),(147,p 0x196596574c939899e390634d),(10,p 0x196596574c939889a310634d),(629,p 0x196596574c939889a3106249),(216,p 0x196596554c839879a2106249),(216,p 0x196595534483986922106249),(245,p 0x196594d13c739869221061c7),(246,p 0x196574d13c7398314a1c7),(540,p 0xc96b583),(2741,p 0x18c603)] ?_
  decide +kernel

theorem step72 : Forces 13 101 3 [0,0,0,2,0,1,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(208,p 0x196596595cb398890520d34d),(209,p 0x196596594c9398890520d34d),(833,p 0x196596534c839878c5209249),(139,p 0x1964c5284210145),(278,p 0x64c5ac4210145),(3333,p 0x18c603)] ?_
  decide +kernel

theorem step73 : Forces 13 101 3 [0,0,0,0,2,1,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(61,p 0x1965965964c39861ca3cf3cf),(106,p 0x196596594c939849ca3cf34d),(580,p 0x196596594c939841ca3cb2cb),(228,p 0x196595d344739839ca3471c7),(301,p 0xcb2ca69a239cc2c71c7),(228,p 0xcb2ca689e39cc2c71c7),(73,p 0x19316b1294871c7),(3548,p 0x18c603)] ?_
  decide +kernel

theorem step74 : Forces 13 101 3 [0,0,0,0,0,1,2,0,0,0,0,0] [] Required := by
  refine priced 10000 [(86,p 0x1965965931071883194d1451),(29,p 0x1965965931071883134d1451),(86,p 0x1965965931071883133cf3cf),(891,p 0x19659653250710830f349249),(431,p 0xcb2ca6990838d2c71c7),(3621,p 0x18c603)] ?_
  decide +kernel

theorem step75 : Forces 13 101 3 [0,0,0,0,0,1,0,2,0,0,0,0] [] Required := by
  refine priced 10002 [(335,p 0x1965964c4a0992731144d34d),(104,p 0x1965964c4a0992731134d249),(335,p 0x1965964c4a09927311349249),(105,p 0x1965964c4a08907311349249),(167,p 0x196595494a0890730d349249),(126,p 0x196594c94a0890730d3491c7),(334,p 0x196594c94a0890730d2471c7),(42,p 0xcb25294145),(188,p 0x3262d6145),(42,p 0x6318145),(3222,p 0x18c603)] ?_
  decide +kernel

theorem step76 : Forces 13 101 3 [0,0,0,0,0,1,0,0,2,0,0,0] [] Required := by
  refine priced 10002 [(441,p 0x1965931493299273133cd349),(147,p 0x19659314932992730f349249),(687,p 0x19659314926990730f349249),(49,p 0x1965931492678e730f3471c7),(147,p 0x32caa52924cf1ce60c52871c7),(3823,p 0x18c603)] ?_
  decide +kernel

theorem step77 : Forces 13 101 3 [0,0,0,0,0,1,0,0,0,2,0,0] [] Required := by
  refine priced 9998 [(45,p 0x1964c5a8cb2b96731344f34d),(128,p 0x1964c5a8cb2b96731144d34d),(45,p 0x1964c5a8cb2a9473113cd34d),(21,p 0x1964c5a8cb289073113cd249),(12,p 0x1964c5a8cb28907311349249),(145,p 0x1964c5a8cb2890730f349249),(160,p 0x1964c5a8caa890730f349249),(602,p 0x1964c5a8baa890730f349249),(21,p 0x1964c5a8baa890730f3491c7),(157,p 0x1964c5a8baa890730f3471c7),(20,p 0x1964c5a8ba6890730f3471c7),(140,p 0x1964c5a8ba2890730f3471c7),(66,p 0x1964c5a89a2890730d2471c7),(140,p 0x1964c5a89a278e730d2471c7),(3298,p 0x18c603)] ?_
  decide +kernel

end Pure13L101
