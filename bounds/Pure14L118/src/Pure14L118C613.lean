import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1762 : Forces 14 118 7 [1,0,0,0,0,3,0,5,0,0,4,0,2] [6] Required := by
  refine priced 58 [(4,p 0x6cd62cdb65a5054939889e6962882),(2,p 0x6cd62cdaa52504c839879a4922082),(2,p 0x6cd62caa64a5044739869238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step9243 : Forces 14 118 9 [1,6,0,0,0,3,0,5,0,0,4,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a49cc44f34518828c2),(2,p 0x366b166d529282641cc3cd24418820c2),(2,p 0x366b1655325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9244 : Forces 14 118 9 [1,6,8,0,0,3,0,5,0,0,4,0,2] [] Required := by
  refine priced 10002 [(122,p 0x1b358b36d9a941728e62668c41862083102),(488,p 0x1b358b36d96941324e62268c41862083102),(122,p 0x1b358b36b96941320e61e58841842082102),(81,p 0x1b358b2ea92941120e61a48841842082102),(163,p 0x6cd62cbaa4a504483986922106),(548,p 0x6cd62cba64a504483986922106),(82,p 0x6cd62cba64a504473986922106),(162,p 0x1b358b2e99294111ce61a2108)] ?_
  decide +kernel

theorem step9245 : Forces 14 118 9 [1,6,0,8,0,3,0,5,0,0,4,0,2] [] Required := by
  refine priced 10003 [(417,p 0x1b358b36d96941324e622414834618830c2),(833,p 0x1b358b36b94941324e61e314824418820c2)] ?_
  decide +kernel

theorem step9246 : Forces 14 118 9 [1,6,0,0,8,3,0,5,0,0,4,0,2] [] Required := by
  refine priced 9999 [(358,p 0x1b358b36d9a941528e612729134618830c2),(287,p 0x1b358b36d96941324e610728f34618830c2),(108,p 0x1b358b36a92941120e60e728d1c318818c2),(143,p 0x1b358b32a92941120e60e728d1c318818c2),(502,p 0xd9ac5974c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step9247 : Forces 14 118 9 [1,6,0,0,0,3,8,5,0,0,4,0,2] [] Required := by
  refine priced 4998 [(95,p 0x1b358b36d9a940d49c6a4c5d544818840c2),(429,p 0xd9ac59b54a4a04a4e3cd24418820c2),(238,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step9248 : Forces 14 118 9 [1,6,0,0,0,3,0,5,8,0,4,0,2] [] Required := by
  refine priced 10001 [(307,p 0x1b358b366a9235482a49cc4d134618830c2),(95,p 0x1b358b366a9235482649cc4cf34618830c2),(615,p 0x1b358b365a9229482649cc3cd24418820c2),(70,p 0xd9ac59729492641cc34d24418820c2),(355,p 0x366b16294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step9249 : Forces 14 118 9 [1,6,0,0,0,3,0,5,0,8,4,0,2] [] Required := by
  refine priced 10002 [(556,p 0x1b358b1ac5172d282641cc44d2c418820c2),(277,p 0x1b358b1ac5172d282641cc44d24418820c2),(556,p 0x1b358b1ac51729282241cc3cd24418820c2),(278,p 0x1b358b1ac51729282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step18417 : Forces 14 118 10 [1,6,0,0,0,3,0,5,0,0,4,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step18418 : Forces 14 118 10 [1,6,9,0,0,3,0,5,0,0,4,8,2] [] Required := by
  refine priced 16 [(1,p 0x36b94941120e61e68a41842082102),(1,p 0x2ea92941120e61a48841842082102),(1,p 0xba64a504473986922106),(1,p 0x2e992940f1ce61a2108),(2,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step18419 : Forces 14 118 10 [1,6,0,9,0,3,0,5,0,0,4,8,2] [] Required := by
  refine priced 9998 [(270,p 0x36d9a941524e622414834618830c2),(271,p 0x36b96941324e62231482c418820c2),(540,p 0x36b94941324e61e31482c418820c2),(270,p 0x2e992941120e61a314824318818c2)] ?_
  decide +kernel

theorem step18420 : Forces 14 118 10 [1,6,0,0,9,3,0,5,0,0,4,8,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step18421 : Forces 14 118 10 [1,6,0,0,0,3,9,5,0,0,4,8,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step18422 : Forces 14 118 10 [1,6,0,0,0,3,0,5,9,0,4,8,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step18423 : Forces 14 118 10 [1,6,0,0,0,3,0,5,0,9,4,8,2] [] Required := by
  refine priced 10001 [(308,p 0x1b2d282641cc3cd24418820c2),(77,p 0x1b2d282241cc3cd24418820c2),(307,p 0x1729282241cc3cd24418820c2),(154,p 0x1725282241cc3cd24418820c2),(846,p 0x1725282241cc3cd24318818c2),(77,p 0x1725282241cc34d24318818c2),(154,p 0x1525282241cc34d24318818c2),(154,p 0x29291e39cc34d24318818c2)] ?_
  decide +kernel

theorem step9250 : Forces 14 118 9 [1,6,0,0,0,3,0,5,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step18417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18418⟩, step18419⟩, step18420⟩, True.intro⟩, step18421⟩, True.intro⟩, step18422⟩, step18423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3854 : Forces 14 118 8 [1,6,0,0,0,3,0,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step9243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9244⟩, step9245⟩, step9246⟩, True.intro⟩, step9247⟩, True.intro⟩, step9248⟩, step9249⟩, True.intro⟩, step9250⟩, True.intro⟩
  decide +kernel

theorem step1763 : Forces 14 118 7 [1,6,0,0,0,3,0,5,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step3854
  decide +kernel

theorem step1764 : Forces 14 118 7 [1,0,6,0,0,3,0,5,0,0,4,0,2] [] Required := by
  refine priced 1000000 [(21739,p 0x366b166db35282a49cc4d118831a3082),(4348,p 0x366b166db35282649cc44f18831a3082),(13043,p 0x366b166db35282649cc44f1883162882),(26087,p 0x366b166d92d282649cc44d1483122082),(21740,p 0x366b166d729282641cc3cd1083122082),(60869,p 0x366b165d325282241cc34b10830e1882),(52174,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1765 : Forces 14 118 7 [1,0,0,6,0,3,0,5,0,0,4,0,2] [] Required := by
  refine priced 1000000 [(21739,p 0x366b166db35282a49cc4c829069a3082),(4348,p 0x366b166db35282649cc44729069a3082),(13043,p 0x366b166db35282649cc4472906962882),(26087,p 0x366b166d92d282649cc4462905922082),(21740,p 0x366b166d729282641cc3c62904922082),(60869,p 0x366b165d325282241cc34529048e1882),(52174,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1766 : Forces 14 118 7 [1,0,0,0,6,3,0,5,0,0,4,0,2] [] Required := by
  refine priced 1000000 [(21739,p 0x366b166db35282a49cc24e52269a3082),(4348,p 0x366b166db35282649cc20e51e69a3082),(13043,p 0x366b166db35282649cc20e51e6962882),(26087,p 0x366b166d92d282649cc20e51a5922082),(21740,p 0x366b166d729282641cc1ce51a4922082),(60869,p 0x1b358b2e992941120e61648e1882),(52174,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1767 : Forces 14 118 7 [1,0,0,0,0,3,6,5,0,0,4,0,2] [] Required := by
  refine priced 10002 [(686,p 0x366b166d92d2816938949889e5962882),(28,p 0x366b166d7292812938949889e5962882),(115,p 0x1b358b36a92940949c8964922082),(600,p 0x1b358b2e992940949c69648e1882),(485,p 0xd9ac58a52859238a1082)] ?_
  decide +kernel

theorem step1768 : Forces 14 118 7 [1,0,0,0,0,3,0,5,6,0,4,0,2] [] Required := by
  refine priced 1000000 [(21739,p 0x366b166cd5246a905493989a269a3082),(4348,p 0x366b166cd5246a904c939889e69a3082),(13043,p 0x366b166cd5246a904c939889e6962882),(26087,p 0x366b166cc5245a904c939889a5922082),(21740,p 0x366b166cb52452904c839879a4922082),(60869,p 0x6cd62c5a9444839869648e1882),(52174,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1769 : Forces 14 118 7 [1,0,0,0,0,3,0,5,0,6,4,0,2] [] Required := by
  refine priced 1000000 [(21739,p 0x366b16358a366a505493989a269a3082),(4348,p 0x366b16358a366a504c939889e69a3082),(13043,p 0x366b16358a366a504c939889e6962882),(26087,p 0x366b16358a325a504c939889a5922082),(21740,p 0x366b16358a2e52504c839879a4922082),(60869,p 0x1b358b264a5044839869648e1882),(52174,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1770 : Forces 14 118 7 [1,0,0,0,0,3,0,5,0,0,4,6,2] [] Required := by
  refine priced 1000000 [(21739,p 0xdb66a505493989a269a3082),(4348,p 0xdb66a504c939889e69a3082),(13043,p 0xdb66a504c939889e6962882),(26087,p 0xdb25a504c939889a5922082),(21740,p 0xdae52504c839879a4922082),(60869,p 0xba64a5044839869648e1882),(52174,p 0xa1082)] ?_
  decide +kernel

theorem step874 : Forces 14 118 6 [1,0,0,0,0,3,0,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step1762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1763⟩, step1764⟩, step1765⟩, step1766⟩, True.intro⟩, step1767⟩, True.intro⟩, step1768⟩, step1769⟩, True.intro⟩, step1770⟩, True.intro⟩
  decide +kernel

theorem step875 : Forces 14 118 6 [1,0,0,0,0,3,0,0,5,0,4,0,2] [] Required := by
  refine priced 10000 [(324,p 0x6cd62cd9aa4974c939899e6962882),(200,p 0x6cd62cd9aa4974c939889e6962882),(199,p 0x6cd62cd9aa4954c939879a5922082),(424,p 0x6cd62cd96a4954c939879a4922082),(262,p 0xd9ac5933c739869238e1882),(37,p 0xd9ac5933c739869238a1082),(474,p 0x318c0a1082)] ?_
  decide +kernel

theorem step876 : Forces 14 118 6 [1,0,0,0,0,3,0,0,0,5,4,0,2] [] Required := by
  refine priced 10002 [(31,p 0x6cd62c6b146db5c939889e6962882),(546,p 0x6cd62c6b146d754939889e6962882),(31,p 0x6cd62c6b146d754839889a5962882),(85,p 0x6cd62c6b145d54c839889a4922082),(155,p 0x6cd62c6b145d54c839879a4922082),(232,p 0x6cd62c6b145554c839879a4922082),(85,p 0x6cd62c6b1455544839879a38e1882),(155,p 0x6cd62c6b1455144739869238e1882),(61,p 0x6cd62c6b1444839c69238e1882),(11,p 0x6cd62c6b1444839c59238e1882),(61,p 0x1b358b1ac50842059238e1882),(1,p 0x366b16358a10840b10840a1082)] ?_
  decide +kernel

theorem step877 : Forces 14 118 6 [1,0,0,0,0,3,0,0,0,0,4,5,2] [] Required := by
  refine priced 10000 [(571,p 0x1b6d74c939889e6922082),(36,p 0x1b5d34c839879a6922082),(464,p 0x1b5d34c839879a4922082),(143,p 0x1b4d344839869a48e1882),(215,p 0x174d344739869238e1882),(71,p 0x154d344739869238e1882),(214,p 0x154d13c739869238a1082),(715,p 0x4c842059238a1082)] ?_
  decide +kernel

theorem step878 : Forces 14 118 6 [1,0,0,0,0,3,0,0,0,0,0,4,2] [5] Required := by
  refine priced 58 [(4,p 0x6db6d754939889e6962882),(2,p 0x6db5554c839879a4922082),(2,p 0x6d54d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step879 : Forces 14 118 6 [1,5,0,0,0,3,0,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 11 13 6 ?_
  decide +kernel

theorem step3855 : Forces 14 118 8 [1,0,5,0,0,3,0,0,0,0,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f1883162882),(2,p 0x36daaaa641cc3cd1083122082),(2,p 0xdaa9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18424 : Forces 14 118 10 [1,7,5,0,0,3,0,0,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e62278c41852082902),(2,p 0x1b6d555320e61e68841842082102),(2,p 0x1b5534d11ce61a2108)] ?_
  decide +kernel

theorem step18425 : Forces 14 118 10 [1,7,5,9,0,3,0,0,0,0,0,4,2] [] Required := by
  refine priced 10001 [(769,p 0x1b65555120e61a3148),(769,p 0x1b5d555120e61a3148),(770,p 0x1b5d54cf1ce61a3148),(769,p 0x154d13c7398294a)] ?_
  decide +kernel

theorem step18426 : Forces 14 118 10 [1,7,5,0,9,3,0,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step18427 : Forces 14 118 10 [1,7,5,0,0,3,9,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step34666 : Forces 14 118 11 [1,7,5,0,0,3,0,9,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step34667 : Forces 14 118 11 [1,7,5,10,0,3,0,9,0,0,0,4,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6d729282641cc3c62902946),(454,p 0xdb6a94941120e61a3148),(1364,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34668 : Forces 14 118 11 [1,7,5,0,10,3,0,9,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step34669 : Forces 14 118 11 [1,7,5,0,0,3,10,9,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step66092 : Forces 14 118 12 [1,7,5,0,0,3,0,9,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step66093 : Forces 14 118 12 [1,7,5,11,0,3,0,9,10,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x36a94a4911ce61a2948),(3334,p 0x5294)] ?_
  decide +kernel

theorem step66094 : Forces 14 118 12 [1,7,5,0,11,3,0,9,10,0,0,4,2] [] Required := by
  refine priced 9998 [(714,p 0x36d9aa48b520992730939478c41862083102),(357,p 0x3652943c73982108),(358,p 0x2e52943c73982108),(1428,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step66095 : Forces 14 118 12 [1,7,5,0,0,3,11,9,10,0,0,4,2] [] Required := by
  refine priced 10000 [(370,p 0xdb6529229482268841842082102),(741,p 0xdb6529229481e68841842082102),(370,p 0xdae529229481e68841842082102),(371,p 0x6d529491a2108),(370,p 0x5d529491a2108),(371,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step168085 : Forces 14 118 15 [1,7,5,0,0,3,0,9,10,11,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step168086 : Forces 14 118 15 [1,7,5,14,0,3,0,9,10,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step177614 : Forces 14 118 16 [1,7,5,0,14,3,0,9,10,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177615 : Forces 14 118 16 [1,7,5,15,14,3,0,9,10,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step177616 : Forces 14 118 16 [1,7,5,0,14,3,15,9,10,11,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x1b356a1ab48d5a078e41862083102),(1111,p 0x356b122106)] ?_
  decide +kernel

theorem step177617 : Forces 14 118 16 [1,7,5,0,14,3,0,9,10,11,15,4,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step168087 : Forces 14 118 15 [1,7,5,0,14,3,0,9,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step177614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177615⟩, True.intro⟩, True.intro⟩, step177616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168088 : Forces 14 118 15 [1,7,5,0,0,3,14,9,10,11,0,4,2] [] Required := by
  refine priced 2 [(1,p 0xc5ac6922106)] ?_
  decide +kernel

theorem step168089 : Forces 14 118 15 [1,7,5,0,0,3,0,9,10,11,14,4,2] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step150328 : Forces 14 118 14 [1,7,5,0,0,3,0,9,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step168085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168086⟩, step168087⟩, True.intro⟩, step168088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112792 : Forces 14 118 13 [1,7,5,0,0,3,0,9,10,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step150328
  decide +kernel

theorem step66096 : Forces 14 118 12 [1,7,5,0,0,3,0,9,10,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step112792
  decide +kernel

theorem step66097 : Forces 14 118 12 [1,7,5,0,0,3,0,9,10,0,11,4,2] [] Required := by
  refine priced 10000 [(263,p 0x1b2d4914a41120e61a68841842082102),(1316,p 0xb94a49120e61a48841842082102),(526,p 0xb94a48f1ce61a2108),(2632,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step34670 : Forces 14 118 11 [1,7,5,0,0,3,0,9,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step66092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66093⟩, step66094⟩, True.intro⟩, step66095⟩, True.intro⟩, True.intro⟩, step66096⟩, step66097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66098 : Forces 14 118 12 [1,7,5,0,0,3,0,9,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66099 : Forces 14 118 12 [1,7,5,11,0,3,0,9,0,10,0,4,2] [] Required := by
  refine priced 73 [(3,p 0x366ad46cb4a0a9473111ca40c51862883142),(1,p 0x6cd5a8b94941320e61e3148),(5,p 0x6cd5a8a94941320e61e3148),(1,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step66100 : Forces 14 118 12 [1,7,5,0,11,3,0,9,0,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x366ad45ca4a0992730839468c41852082902),(2,p 0x16b5894a439ce),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step66101 : Forces 14 118 12 [1,7,5,0,0,3,11,9,0,10,0,4,2] [] Required := by
  refine priced 9999 [(357,p 0x366ad454a4a04a4e25262268c41842082102),(714,p 0x1b356a2a525025271e68841842082102),(715,p 0x6ad65494a07922106),(714,p 0x62d65494a06922106)] ?_
  decide +kernel

theorem step168090 : Forces 14 118 15 [1,7,5,0,0,3,0,9,11,10,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step177618 : Forces 14 118 16 [1,7,5,14,0,3,0,9,11,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step177619 : Forces 14 118 16 [1,7,5,14,15,3,0,9,11,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step177620 : Forces 14 118 16 [1,7,5,14,0,3,15,9,11,10,0,4,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step177621 : Forces 14 118 16 [1,7,5,14,0,3,0,9,11,10,15,4,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step168091 : Forces 14 118 15 [1,7,5,14,0,3,0,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step177618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177619⟩, True.intro⟩, step177620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177622 : Forces 14 118 16 [1,7,5,0,14,3,0,9,11,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177623 : Forces 14 118 16 [1,7,5,15,14,3,0,9,11,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step183233 : Forces 14 118 17 [1,7,5,0,14,3,15,9,11,10,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183234 : Forces 14 118 17 [1,7,5,16,14,3,15,9,11,10,0,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step183235 : Forces 14 118 17 [1,7,5,0,14,3,15,9,11,10,16,4,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step177624 : Forces 14 118 16 [1,7,5,0,14,3,15,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step183233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177625 : Forces 14 118 16 [1,7,5,0,14,3,0,9,11,10,15,4,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step168092 : Forces 14 118 15 [1,7,5,0,14,3,0,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step177622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177623⟩, True.intro⟩, True.intro⟩, step177624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177626 : Forces 14 118 16 [1,7,5,0,0,3,14,9,11,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step177627 : Forces 14 118 16 [1,7,5,15,0,3,14,9,11,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step183236 : Forces 14 118 17 [1,7,5,0,15,3,14,9,11,10,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183237 : Forces 14 118 17 [1,7,5,16,15,3,14,9,11,10,0,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step183238 : Forces 14 118 17 [1,7,5,0,15,3,14,9,11,10,16,4,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step177628 : Forces 14 118 16 [1,7,5,0,15,3,14,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step183236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177629 : Forces 14 118 16 [1,7,5,0,0,3,14,9,11,10,15,4,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step168093 : Forces 14 118 15 [1,7,5,0,0,3,14,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step177626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177627⟩, step177628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168094 : Forces 14 118 15 [1,7,5,0,0,3,0,9,11,10,14,4,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step150329 : Forces 14 118 14 [1,7,5,0,0,3,0,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step168090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168091⟩, step168092⟩, True.intro⟩, step168093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112793 : Forces 14 118 13 [1,7,5,0,0,3,0,9,11,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step150329
  decide +kernel

theorem step66102 : Forces 14 118 12 [1,7,5,0,0,3,0,9,11,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step112793
  decide +kernel

theorem step66103 : Forces 14 118 12 [1,7,5,0,0,3,0,9,0,10,11,4,2] [] Required := by
  refine priced 10004 [(385,p 0xd9a941528e62268c41862083102),(769,p 0xa94941120e61e68841842082102),(769,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step34671 : Forces 14 118 11 [1,7,5,0,0,3,0,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step66098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66099⟩, step66100⟩, True.intro⟩, step66101⟩, True.intro⟩, step66102⟩, True.intro⟩, step66103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34672 : Forces 14 118 11 [1,7,5,0,0,3,0,9,0,0,10,4,2] [] Required := by
  refine priced 10 [(1,p 0x36a94941120e61a68841842082102),(1,p 0xba64a504473986922106),(1,p 0x2a992940f1ce61a2108),(1,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step18428 : Forces 14 118 10 [1,7,5,0,0,3,0,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34667⟩, step34668⟩, True.intro⟩, step34669⟩, True.intro⟩, step34670⟩, step34671⟩, step34672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18429 : Forces 14 118 10 [1,7,5,0,0,3,0,0,9,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x36a94a4933c73986922106),(1,p 0x2ea94a4933c73986922106)] ?_
  decide +kernel

theorem step34673 : Forces 14 118 11 [1,7,5,0,0,3,0,0,0,9,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step34674 : Forces 14 118 11 [1,7,5,10,0,3,0,0,0,9,0,4,2] [] Required := by
  refine priced 10000 [(230,p 0x6cd5a8daea9473111ca40c51862883142),(115,p 0x6cd5a8baa990730f18a40c51862883142),(1034,p 0xd9ab51555320e61e3148),(115,p 0xd9ab51555120e61e3148)] ?_
  decide +kernel

theorem step34675 : Forces 14 118 11 [1,7,5,0,10,3,0,0,0,9,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step34676 : Forces 14 118 11 [1,7,5,0,0,3,10,0,0,9,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step66104 : Forces 14 118 12 [1,7,5,0,0,3,0,10,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66105 : Forces 14 118 12 [1,7,5,11,0,3,0,10,0,9,0,4,2] [] Required := by
  refine priced 73 [(3,p 0x366ad46cb4a0a9473111ca40c51862883142),(1,p 0x6cd5a8b94941320e61e3148),(5,p 0x6cd5a8a94941320e61e3148),(1,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step66106 : Forces 14 118 12 [1,7,5,0,11,3,0,10,0,9,0,4,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad46cb4a0a94730839478c41862083102),(454,p 0x366ad454a4a0890730739468841842082102),(1364,p 0xb5ac4a523c73982108),(1363,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step66107 : Forces 14 118 12 [1,7,5,0,0,3,11,10,0,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a525025271e68841842082102),(1,p 0x6ad65494a06922106),(1,p 0x5ad625291a2108),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step168095 : Forces 14 118 15 [1,7,5,0,0,3,0,10,11,9,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step177630 : Forces 14 118 16 [1,7,5,14,0,3,0,10,11,9,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step177631 : Forces 14 118 16 [1,7,5,14,15,3,0,10,11,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step183239 : Forces 14 118 17 [1,7,5,14,0,3,15,10,11,9,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step183240 : Forces 14 118 17 [1,7,5,14,16,3,15,10,11,9,0,4,2] [] Required := by
  refine collision 3 5 7 10 30 ?_
  decide +kernel

theorem step183241 : Forces 14 118 17 [1,7,5,14,0,3,15,10,11,9,16,4,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step177632 : Forces 14 118 16 [1,7,5,14,0,3,15,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step183239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177633 : Forces 14 118 16 [1,7,5,14,0,3,0,10,11,9,15,4,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step168096 : Forces 14 118 15 [1,7,5,14,0,3,0,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step177630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177631⟩, True.intro⟩, step177632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177634 : Forces 14 118 16 [1,7,5,0,14,3,0,10,11,9,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177635 : Forces 14 118 16 [1,7,5,15,14,3,0,10,11,9,0,4,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step183242 : Forces 14 118 17 [1,7,5,0,14,3,15,10,11,9,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183243 : Forces 14 118 17 [1,7,5,16,14,3,15,10,11,9,0,4,2] [] Required := by
  refine collision 3 5 7 10 30 ?_
  decide +kernel

theorem step183244 : Forces 14 118 17 [1,7,5,0,14,3,15,10,11,9,16,4,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step177636 : Forces 14 118 16 [1,7,5,0,14,3,15,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step183242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177637 : Forces 14 118 16 [1,7,5,0,14,3,0,10,11,9,15,4,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step168097 : Forces 14 118 15 [1,7,5,0,14,3,0,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step177634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177635⟩, True.intro⟩, True.intro⟩, step177636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177638 : Forces 14 118 16 [1,7,5,0,0,3,14,10,11,9,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step177639 : Forces 14 118 16 [1,7,5,15,0,3,14,10,11,9,0,4,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step183245 : Forces 14 118 17 [1,7,5,0,15,3,14,10,11,9,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183246 : Forces 14 118 17 [1,7,5,16,15,3,14,10,11,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step183247 : Forces 14 118 17 [1,7,5,0,15,3,14,10,11,9,16,4,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step177640 : Forces 14 118 16 [1,7,5,0,15,3,14,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step183245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177641 : Forces 14 118 16 [1,7,5,0,0,3,14,10,11,9,15,4,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step168098 : Forces 14 118 15 [1,7,5,0,0,3,14,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step177638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177639⟩, step177640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168099 : Forces 14 118 15 [1,7,5,0,0,3,0,10,11,9,14,4,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step150330 : Forces 14 118 14 [1,7,5,0,0,3,0,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step168095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168096⟩, step168097⟩, True.intro⟩, step168098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112794 : Forces 14 118 13 [1,7,5,0,0,3,0,10,11,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step150330
  decide +kernel

theorem step66108 : Forces 14 118 12 [1,7,5,0,0,3,0,10,11,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step112794
  decide +kernel

theorem step66109 : Forces 14 118 12 [1,7,5,0,0,3,0,10,0,9,11,4,2] [] Required := by
  refine priced 10004 [(385,p 0xd9a941528e62268c41862083102),(769,p 0xa94941120e61e68841842082102),(769,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step34677 : Forces 14 118 11 [1,7,5,0,0,3,0,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step66104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66105⟩, step66106⟩, True.intro⟩, step66107⟩, True.intro⟩, step66108⟩, True.intro⟩, step66109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66110 : Forces 14 118 12 [1,7,5,0,0,3,0,0,10,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step66111 : Forces 14 118 12 [1,7,5,11,0,3,0,0,10,9,0,4,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435692ea9473111ca40c51862883142),(277,p 0xd96b513447398314a),(834,p 0x1ab593447398314a),(277,p 0x1ab5933c7398314a)] ?_
  decide +kernel

theorem step66112 : Forces 14 118 12 [1,7,5,0,11,3,0,0,10,9,0,4,2] [] Required := by
  refine priced 9998 [(588,p 0x366ad435692a992730839478c41862083102),(2353,p 0x18b5913c73982108),(2941,p 0x4210)] ?_
  decide +kernel

theorem step66113 : Forces 14 118 12 [1,7,5,0,0,3,11,0,10,9,0,4,2] [] Required := by
  refine priced 2 [(1,p 0x18b5884206922106),(1,p 0x4210)] ?_
  decide +kernel

theorem step168100 : Forces 14 118 15 [1,7,5,0,0,3,0,11,10,9,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step168101 : Forces 14 118 15 [1,7,5,14,0,3,0,11,10,9,0,4,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step177642 : Forces 14 118 16 [1,7,5,0,14,3,0,11,10,9,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177643 : Forces 14 118 16 [1,7,5,15,14,3,0,11,10,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step183248 : Forces 14 118 17 [1,7,5,0,14,3,15,11,10,9,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183249 : Forces 14 118 17 [1,7,5,16,14,3,15,11,10,9,0,4,2] [] Required := by
  refine collision 3 5 7 10 30 ?_
  decide +kernel

theorem step183250 : Forces 14 118 17 [1,7,5,0,14,3,15,11,10,9,16,4,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step177644 : Forces 14 118 16 [1,7,5,0,14,3,15,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step183248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177645 : Forces 14 118 16 [1,7,5,0,14,3,0,11,10,9,15,4,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step168102 : Forces 14 118 15 [1,7,5,0,14,3,0,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step177642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177643⟩, True.intro⟩, True.intro⟩, step177644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177646 : Forces 14 118 16 [1,7,5,0,0,3,14,11,10,9,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step177647 : Forces 14 118 16 [1,7,5,15,0,3,14,11,10,9,0,4,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step183251 : Forces 14 118 17 [1,7,5,0,15,3,14,11,10,9,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183252 : Forces 14 118 17 [1,7,5,16,15,3,14,11,10,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step183253 : Forces 14 118 17 [1,7,5,0,15,3,14,11,10,9,16,4,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step177648 : Forces 14 118 16 [1,7,5,0,15,3,14,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step183251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177649 : Forces 14 118 16 [1,7,5,0,0,3,14,11,10,9,15,4,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step168103 : Forces 14 118 15 [1,7,5,0,0,3,14,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step177646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177647⟩, step177648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168104 : Forces 14 118 15 [1,7,5,0,0,3,0,11,10,9,14,4,2] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step150331 : Forces 14 118 14 [1,7,5,0,0,3,0,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step168100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168101⟩, step168102⟩, True.intro⟩, step168103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112795 : Forces 14 118 13 [1,7,5,0,0,3,0,11,10,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step150331
  decide +kernel

theorem step66114 : Forces 14 118 12 [1,7,5,0,0,3,0,11,10,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step112795
  decide +kernel

theorem step66115 : Forces 14 118 12 [1,7,5,0,0,3,0,0,10,9,11,4,2] [] Required := by
  refine priced 10002 [(517,p 0x5d524e62278c41852082902),(62,p 0x55320e62278a41852082902),(27,p 0x55320e61e68a41852082902),(418,p 0x55320e61e68841842082102),(27,p 0x4d31ce61e68841842082102),(10,p 0x4d11ce61a3108),(99,p 0x4d11ce61a2908),(275,p 0x4d11ce61a2108),(89,p 0x1320e71a2108),(10,p 0x1120e7162108),(179,p 0x111ce7162108)] ?_
  decide +kernel

theorem step34678 : Forces 14 118 11 [1,7,5,0,0,3,0,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step66110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66111⟩, step66112⟩, True.intro⟩, step66113⟩, step66114⟩, True.intro⟩, True.intro⟩, step66115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34679 : Forces 14 118 11 [1,7,5,0,0,3,0,0,0,9,10,4,2] [] Required := by
  refine priced 9 [(1,p 0x175511ce61e58841842082102),(1,p 0x5513c73987922106),(1,p 0x5513c73986922106)] ?_
  decide +kernel

theorem step18430 : Forces 14 118 10 [1,7,5,0,0,3,0,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step34673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34674⟩, step34675⟩, True.intro⟩, step34676⟩, step34677⟩, step34678⟩, True.intro⟩, step34679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18431 : Forces 14 118 10 [1,7,5,0,0,3,0,0,0,0,9,4,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step9251 : Forces 14 118 9 [1,7,5,0,0,3,0,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18425⟩, step18426⟩, True.intro⟩, step18427⟩, step18428⟩, step18429⟩, step18430⟩, step18431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3856 : Forces 14 118 8 [1,7,5,0,0,3,0,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9251
  decide +kernel

theorem step3857 : Forces 14 118 8 [1,0,5,7,0,3,0,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(462,p 0x1b6db5d524e622394818a3162882),(76,p 0x1b6d555324e61e314814a3122082),(308,p 0x1b6d555320e61e314814a3122082),(231,p 0xdb6aaa990730f18a4122082),(77,p 0xdaeaaa990730f18a4122082),(231,p 0xdaeaa688e730d14a4122082),(77,p 0xdaaaa688e730d14a4122082),(76,p 0x36aa69a239cc18a50e1882)] ?_
  decide +kernel

theorem step3858 : Forces 14 118 8 [1,0,5,0,7,3,0,0,0,0,0,4,2] [] Required := by
  refine priced 10004 [(533,p 0x1b6db65528e612728f1c831a3082),(287,p 0x1b6d755320e610728d1883122082),(82,p 0x1b6d54d120e60e728b10830e1882),(82,p 0x1b55344f1ce60e1882),(409,p 0x6d54d11ce70e1882),(82,p 0x5d54d11ce70e1882),(82,p 0x2e529421080e1882)] ?_
  decide +kernel

theorem step3859 : Forces 14 118 8 [1,0,5,0,0,3,7,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(333,p 0x1b6db54a41c520c44f1c83162882),(167,p 0x1b6db54a41c520c44f1883162882),(167,p 0x1b6d754941c4a0c3cd1483122082),(166,p 0x1b6d554941c4a0c3cb1483122082),(334,p 0x1b5d54c841c420c3c910830e1882),(666,p 0xdaaaa2420e34910830e1882)] ?_
  decide +kernel

end Pure14L118
