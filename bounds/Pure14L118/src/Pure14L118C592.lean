import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3760 : Forces 14 118 8 [1,4,0,0,0,3,6,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5ca41c4a0c44f34518828c2),(2,p 0x6db6d554941c420c3cd24418820c2),(2,p 0x36daa9a6420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3761 : Forces 14 118 8 [1,4,7,0,0,3,6,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(244,p 0x36db6dae520e29062678e41872083902),(732,p 0x36db2ba64a0e21061e58841842082102),(487,p 0x36daeaa6420e21061e48841842082102),(488,p 0x36baaaa2420e21061e2108),(732,p 0x36baa4a52)] ?_
  decide +kernel

theorem step3762 : Forces 14 118 8 [1,4,0,7,0,3,6,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(233,p 0x36db6dae520e29062239483c618830c2),(232,p 0x36db6baa4a0e25061e394824418820c2),(620,p 0x36db6ba64a0e25061e394824418820c2),(78,p 0x36db6aa64a0e25061e394824418820c2),(155,p 0x36db6aa64a0e21061e314824418820c2),(77,p 0x36daeaa64a0e21061e314824418820c2),(465,p 0xd630aa64210)] ?_
  decide +kernel

theorem step3763 : Forces 14 118 8 [1,4,0,0,7,3,6,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(323,p 0x36db6db65a0e29061482913c718838c2),(80,p 0x36db6dae5a0e29061282913c718838c2),(81,p 0x36db6dae520e25061282913c618830c2),(242,p 0x1b6d7553210710830b1c318818c2),(726,p 0xdb6baa890838b1c318818c2),(242,p 0x6cb5ac4a52)] ?_
  decide +kernel

theorem step3764 : Forces 14 118 8 [1,4,0,0,0,3,6,7,0,0,0,0,2] [] Required := by
  refine priced 9999 [(195,p 0x36db6d9a940d49c5a4c55344818840c2),(33,p 0x36db6d96940a49c524c45124418820c2),(65,p 0x36db6d96940a49c524c44f24418820c2),(32,p 0x36db6a94940949c4a4c44f24418820c2),(732,p 0x1b6db54a4a04a4e3cd24418820c2),(32,p 0x1b6db5494a04a4e3cd24418820c2),(374,p 0xdb6aa64a503491c318818c2)] ?_
  decide +kernel

theorem step3765 : Forces 14 118 8 [1,4,0,0,0,3,6,0,7,0,0,0,2] [] Required := by
  refine priced 10001 [(347,p 0x36db66a925ca41c520c4cf3c618830c2),(29,p 0x36db66a9254941c4a0c44f2c418820c2),(29,p 0x36db65a9254941c4a0c44f24418820c2),(260,p 0x36db65a9254941c4a0c3cd24418820c2),(491,p 0x36db65a924c941c4a0c3cd24418820c2),(202,p 0x1b6d7294926420e3c91c318818c2)] ?_
  decide +kernel

theorem step3766 : Forces 14 118 8 [1,4,0,0,0,3,6,0,0,7,0,0,2] [] Required := by
  refine priced 10000 [(230,p 0x36d9ab51b5ca41c520c4cf3c618830c2),(115,p 0x36d9ab51b5ca41c520c44f3c618830c2),(115,p 0x36d9ab51754a41c4a0c44f24418820c2),(115,p 0x36d9ab51754941c4a0c3cd24418820c2),(574,p 0x36d9ab51754941c420c3cd24418820c2),(230,p 0x36d96b51544841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step3767 : Forces 14 118 8 [1,4,0,0,0,3,6,0,0,0,7,0,2] [] Required := by
  refine priced 10002 [(81,p 0x366b166db5cb41c520c4d13c718838c2),(80,p 0x366b166db54941c4a0c44f2c418820c2),(81,p 0x366b166d74c941c4a0c44f24418820c2),(161,p 0x366b166d74c941c4a0c3cf24418820c2),(807,p 0x366b166d74c941c4a0c3cd24418820c2),(80,p 0x366b166d74c941c420c3cd24418820c2),(484,p 0x1b358b2eaa6420e3cb1c318818c2)] ?_
  decide +kernel

theorem step3768 : Forces 14 118 8 [1,4,0,0,0,3,6,0,0,0,0,7,2] [] Required := by
  refine collision 5 7 11 13 9 ?_
  decide +kernel

theorem step1698 : Forces 14 118 7 [1,4,0,0,0,3,6,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3761⟩, step3762⟩, step3763⟩, True.intro⟩, True.intro⟩, step3764⟩, step3765⟩, step3766⟩, step3767⟩, step3768⟩, True.intro⟩
  decide +kernel

theorem step3769 : Forces 14 118 8 [1,4,0,0,0,3,0,6,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d282a49cc44f34518828c2),(2,p 0x6db6d529282641cc3cd24418820c2),(2,p 0x6db55325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9011 : Forces 14 118 9 [1,4,7,0,0,3,0,6,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e62278c41852082902),(2,p 0x36db6a94941320e61e68841842082102),(2,p 0x36daa99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9012 : Forces 14 118 9 [1,4,7,8,0,3,0,6,0,0,0,0,2] [] Required := by
  refine priced 10003 [(114,p 0x1b6db6cd4a0a9473131ca40c51862883142),(113,p 0x1b6db6cb4a0a9473131ca40c51862883142),(228,p 0x1b6db6cb4a0a9273111ca40c51862883142),(454,p 0x36db6b94941324e61e3148),(227,p 0x36db6a92941120e61e3148),(228,p 0xdb6aa64a50447398314a),(1136,p 0x6318)] ?_
  decide +kernel

theorem step9013 : Forces 14 118 9 [1,4,7,0,8,3,0,6,0,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step9014 : Forces 14 118 9 [1,4,7,0,0,3,8,6,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step9015 : Forces 14 118 9 [1,4,7,0,0,3,0,6,8,0,0,0,2] [] Required := by
  refine priced 9999 [(408,p 0x1b6db35491aa41528e62678c41862083102),(102,p 0x1b6db2d4916a41324e62268c41862083102),(612,p 0x1b6d7294914a41120e61a48841842082102),(817,p 0x36c94a50f1ce61a2108),(204,p 0xdae52941ce7162108)] ?_
  decide +kernel

theorem step9016 : Forces 14 118 9 [1,4,7,0,0,3,0,6,0,8,0,0,2] [] Required := by
  refine priced 10001 [(188,p 0x1b6cd5a8d9a941528e62678c41862083102),(338,p 0x1b6cd5a8d96941528e62278c41862083102),(339,p 0x1b6cd5a8a94941120e61e68841842082102),(564,p 0x6db2d6a2a4a504483986922106),(75,p 0x1b2d6b12948739c314a)] ?_
  decide +kernel

theorem step9017 : Forces 14 118 9 [1,4,7,0,0,3,0,6,0,0,8,0,2] [] Required := by
  refine priced 10002 [(122,p 0x1b358b36d9a941728e62668c41862083102),(488,p 0x1b358b36d96941324e62268c41862083102),(122,p 0x1b358b36b96941320e61e58841842082102),(81,p 0x1b358b2ea92941120e61a48841842082102),(163,p 0x6cd62cbaa4a504483986922106),(548,p 0x6cd62cba64a504483986922106),(82,p 0x6cd62cba64a504473986922106),(162,p 0x1b358b2e99294111ce61a2108)] ?_
  decide +kernel

theorem step18193 : Forces 14 118 10 [1,4,7,0,0,3,0,6,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step18194 : Forces 14 118 10 [1,4,7,9,0,3,0,6,0,0,0,8,2] [] Required := by
  refine priced 10003 [(114,p 0x6db6cd4a0a9473131ca40c51862883142),(113,p 0x6db6cb4a0a9473131ca40c51862883142),(228,p 0x6db6cb4a0a9273111ca40c51862883142),(454,p 0xdb6b94941324e61e3148),(227,p 0xdb6a92941120e61e3148),(228,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step18195 : Forces 14 118 10 [1,4,7,0,9,3,0,6,0,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step18196 : Forces 14 118 10 [1,4,7,0,0,3,9,6,0,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step18197 : Forces 14 118 10 [1,4,7,0,0,3,0,6,9,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step150069 : Forces 14 118 14 [1,4,7,0,0,3,0,6,0,9,0,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step150070 : Forces 14 118 14 [1,4,7,13,0,3,0,6,0,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51529282241cc3c62902946),(1,p 0x6cb5a8a94941120e61a2948),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step167952 : Forces 14 118 15 [1,4,7,0,13,3,0,6,0,9,0,8,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step167953 : Forces 14 118 15 [1,4,7,14,13,3,0,6,0,9,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step167954 : Forces 14 118 15 [1,4,7,0,13,3,14,6,0,9,0,8,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94940949c68841842082102),(1428,p 0x5ad64c94a02108)] ?_
  decide +kernel

theorem step167955 : Forces 14 118 15 [1,4,7,0,13,3,0,6,14,9,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48c5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step177572 : Forces 14 118 16 [1,4,7,0,13,3,0,6,0,9,14,8,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step177573 : Forces 14 118 16 [1,4,7,15,13,3,0,6,0,9,14,8,2] [] Required := by
  refine collision 2 4 10 12 22 ?_
  decide +kernel

theorem step177574 : Forces 14 118 16 [1,4,7,0,13,3,15,6,0,9,14,8,2] [] Required := by
  refine collision 5 8 10 13 24 ?_
  decide +kernel

theorem step177575 : Forces 14 118 16 [1,4,7,0,13,3,0,6,15,9,14,8,2] [] Required := by
  refine collision 8 10 10 13 24 ?_
  decide +kernel

theorem step167956 : Forces 14 118 15 [1,4,7,0,13,3,0,6,0,9,14,8,2] [] Required := by
  refine splitGap ?_ step177572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177573⟩, True.intro⟩, True.intro⟩, step177574⟩, True.intro⟩, step177575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150071 : Forces 14 118 14 [1,4,7,0,13,3,0,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step167952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167953⟩, True.intro⟩, True.intro⟩, step167954⟩, True.intro⟩, step167955⟩, True.intro⟩, step167956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150072 : Forces 14 118 14 [1,4,7,0,0,3,13,6,0,9,0,8,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a2a525025271e68841842082102),(1428,p 0x16b59325281a2108)] ?_
  decide +kernel

theorem step150073 : Forces 14 118 14 [1,4,7,0,0,3,0,6,13,9,0,8,2] [] Required := by
  refine priced 10000 [(625,p 0x366ad435691ab41528e62678c41862083102),(312,p 0xd96b51120e61a48841842082102),(313,p 0x365ad44483986922106)] ?_
  decide +kernel

theorem step150074 : Forces 14 118 14 [1,4,7,0,0,3,0,6,0,9,13,8,2] [] Required := by
  refine priced 5 [(1,p 0xa94941120e61e58841842082102),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step112298 : Forces 14 118 13 [1,4,7,0,0,3,0,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step150069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150070⟩, step150071⟩, True.intro⟩, step150072⟩, True.intro⟩, step150073⟩, True.intro⟩, step150074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65422 : Forces 14 118 12 [1,4,7,0,0,3,0,6,0,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step112298
  decide +kernel

theorem step34259 : Forces 14 118 11 [1,4,7,0,0,3,0,6,0,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step65422
  decide +kernel

theorem step18198 : Forces 14 118 10 [1,4,7,0,0,3,0,6,0,9,0,8,2] [] Required := by
  refine advance 11 13 ?_ step34259
  decide +kernel

theorem step18199 : Forces 14 118 10 [1,4,7,0,0,3,0,6,0,0,9,8,2] [] Required := by
  refine priced 16 [(1,p 0x36b94941120e61e68a41842082102),(1,p 0x2ea92941120e61a48841842082102),(1,p 0xba64a504473986922106),(1,p 0x2e992940f1ce61a2108),(2,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step9018 : Forces 14 118 9 [1,4,7,0,0,3,0,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step18193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18194⟩, step18195⟩, True.intro⟩, step18196⟩, True.intro⟩, step18197⟩, step18198⟩, step18199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3770 : Forces 14 118 8 [1,4,7,0,0,3,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9012⟩, step9013⟩, True.intro⟩, step9014⟩, True.intro⟩, step9015⟩, step9016⟩, step9017⟩, step9018⟩, True.intro⟩
  decide +kernel

theorem step3771 : Forces 14 118 8 [1,4,0,7,0,3,0,6,0,0,0,0,2] [] Required := by
  refine priced 10002 [(400,p 0x36db6d9a941528e626414834618830c2),(67,p 0x36db6b94941324e61e314824418820c2),(466,p 0x36db6a94941320e61e314824418820c2),(134,p 0x36db2a92941320e61a314824418820c2),(66,p 0x36daea92941320e61a314824418820c2),(134,p 0x36daea92941120e61a314824418820c2),(466,p 0x325ad6)] ?_
  decide +kernel

theorem step3772 : Forces 14 118 8 [1,4,0,0,7,3,0,6,0,0,0,0,2] [] Required := by
  refine priced 10005 [(556,p 0x36db6d98941528e612729134618830c2),(119,p 0x36db6d96941324e612729134618830c2),(198,p 0x36daea92941120e60e728b1c318818c2),(159,p 0x1b6d54c94a088e73091c318818c2),(833,p 0x1b5ca52818c6),(476,p 0x365ad6)] ?_
  decide +kernel

theorem step3773 : Forces 14 118 8 [1,4,0,0,0,3,7,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(195,p 0x36db6d9a940d49c5a4c55344818840c2),(33,p 0x36db6d96940a49c524c45124418820c2),(65,p 0x36db6d96940a49c524c44f24418820c2),(32,p 0x36db6a94940949c4a4c44f24418820c2),(732,p 0x1b6db54a4a04a4e3cd24418820c2),(32,p 0x1b6db5494a04a4e3cd24418820c2),(374,p 0xdb6aa64a503491c318818c2)] ?_
  decide +kernel

theorem step3774 : Forces 14 118 8 [1,4,0,0,0,3,0,6,7,0,0,0,2] [] Required := by
  refine priced 1000004 [(55556,p 0x36db66a9235482a51cc4cf34618830c2),(9259,p 0x36db65a9229482649cc34d24418820c2),(32407,p 0x36dae529229482649cc34d24418820c2),(27778,p 0x6db294a2239cc3491c318818c2),(55556,p 0x325ad6)] ?_
  decide +kernel

theorem step9019 : Forces 14 118 9 [1,4,0,0,0,3,0,6,0,7,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b2d282a49cc44f34518828c2),(2,p 0x36d9ab51529282641cc3cd24418820c2),(2,p 0xd9ab59325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18200 : Forces 14 118 10 [1,4,8,0,0,3,0,6,0,7,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e62278c41852082902),(2,p 0x1b6cd5a8a94941320e61e68841842082102),(2,p 0x6cd5ac99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18201 : Forces 14 118 10 [1,4,8,9,0,3,0,6,0,7,0,0,2] [] Required := by
  refine priced 10003 [(114,p 0xdb66ad46cd4a0a9473131ca40c51862883142),(113,p 0xdb66ad46cb4a0a9473131ca40c51862883142),(228,p 0xdb66ad46cb4a0a9273111ca40c51862883142),(454,p 0x1b6cd5a8b94941324e61e3148),(227,p 0x1b6cd5a8a92941120e61e3148),(228,p 0x1b356b264a50447398314a),(1136,p 0x6318)] ?_
  decide +kernel

theorem step18202 : Forces 14 118 10 [1,4,8,0,9,3,0,6,0,7,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step18203 : Forces 14 118 10 [1,4,8,0,0,3,9,6,0,7,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step18204 : Forces 14 118 10 [1,4,8,0,0,3,0,6,9,7,0,0,2] [] Required := by
  refine priced 10003 [(114,p 0xdb66ad435691ab41528e62678c41862083102),(113,p 0xdb66ad4356916b41528e62678c41862083102),(228,p 0xdb66ad4356916b41524e62278c41862083102),(454,p 0x6db356a16b49324e61e68841842082102),(227,p 0x1b6cd5a8890730f34420c2104),(228,p 0xd9ab5911ce61a2108),(1136,p 0x6318)] ?_
  decide +kernel

theorem step18205 : Forces 14 118 10 [1,4,8,0,0,3,0,6,0,7,9,0,2] [] Required := by
  refine priced 10003 [(556,p 0xd9ac58d628d96941524e62278c41852082902),(555,p 0xd9ac58d628b94941120e61e68841842082102),(556,p 0x6cd62c99294111ce61a2108)] ?_
  decide +kernel

theorem step34260 : Forces 14 118 11 [1,4,8,0,0,3,0,6,0,7,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step34261 : Forces 14 118 11 [1,4,8,10,0,3,0,6,0,7,0,9,2] [] Required := by
  refine priced 10002 [(192,p 0x366ad46cd4a0b94731320a40c51862883142),(257,p 0x366ad46cb4a0a9473111ca40c51862883142),(64,p 0x6cd5a8b94941320e61e3148),(641,p 0x6cd5a8a94941320e61e3148),(64,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step34262 : Forces 14 118 11 [1,4,8,0,10,3,0,6,0,7,0,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step34263 : Forces 14 118 11 [1,4,8,0,0,3,10,6,0,7,0,9,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step34264 : Forces 14 118 11 [1,4,8,0,0,3,0,6,10,7,0,9,2] [] Required := by
  refine priced 9998 [(229,p 0x366ad435691ab41528e62678e41862083102),(285,p 0x366ad435691ab41528e62278c41862083102),(57,p 0x366ad4356916b41524e62268c41862083102),(115,p 0x1ab59120e61a48841842082102),(971,p 0x6ad64473986922106)] ?_
  decide +kernel

theorem step34265 : Forces 14 118 11 [1,4,8,0,0,3,0,6,0,7,10,9,2] [] Required := by
  refine priced 33 [(5,p 0xb94941120e61e68841842082102),(1,p 0xa9294111ce61a2108),(1,p 0x99294111ce61a2108),(1,p 0x992940f1ce61a2108),(1,p 0x94a4314a)] ?_
  decide +kernel

theorem step18206 : Forces 14 118 10 [1,4,8,0,0,3,0,6,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step34260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34261⟩, step34262⟩, True.intro⟩, step34263⟩, True.intro⟩, step34264⟩, True.intro⟩, step34265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9020 : Forces 14 118 9 [1,4,8,0,0,3,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step18200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18201⟩, step18202⟩, True.intro⟩, step18203⟩, True.intro⟩, step18204⟩, True.intro⟩, step18205⟩, step18206⟩, True.intro⟩
  decide +kernel

theorem step9021 : Forces 14 118 9 [1,4,0,8,0,3,0,6,0,7,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8d96941524e622394834518828c2),(1,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step9022 : Forces 14 118 9 [1,4,0,0,8,3,0,6,0,7,0,0,2] [] Required := by
  refine priced 10001 [(134,p 0x1b6cd5a8d9a941528e61272913c618830c2),(312,p 0x1b6cd5a8d98941528e61272913c618830c2),(134,p 0x1b6cd5a8d98941528e612728f34618830c2),(45,p 0x1b6cd5a8b94941120e610728d2c418820c2),(268,p 0x1b6cd5a8b94941120e610728d24318818c2),(45,p 0x1b6cd5a8a94941120e610728d24318818c2),(1026,p 0x6cb5ac18c6)] ?_
  decide +kernel

theorem step9023 : Forces 14 118 9 [1,4,0,0,0,3,8,6,0,7,0,0,2] [] Required := by
  refine priced 10009 [(211,p 0x1b6cd5a8d9a940d49c6a4c55344718838c2),(947,p 0xdb66ad454a4a04a4e3cd24418820c2),(105,p 0x1b356b264a503c91c318818c2),(105,p 0x6cb5ac4a523c91c318818c2),(106,p 0x6cb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step9024 : Forces 14 118 9 [1,4,0,0,0,3,0,6,8,7,0,0,2] [] Required := by
  refine priced 10003 [(114,p 0x1b6cd5a86ad235682a51cc4cf34618830c2),(113,p 0x1b6cd5a86ad22d682a51cc4cf34618830c2),(228,p 0x1b6cd5a86ad22d682a49cc44f34618830c2),(454,p 0xdb66ad42d692649cc3cd24418820c2),(227,p 0x6db356a2241cc3cd24418818c2),(228,p 0x1b356b2239cc3491c318818c2),(1136,p 0x6318)] ?_
  decide +kernel

theorem step9025 : Forces 14 118 9 [1,4,0,0,0,3,0,6,0,7,8,0,2] [] Required := by
  refine priced 10002 [(556,p 0x1b358b1ac5172d282641cc44d2c418820c2),(277,p 0x1b358b1ac5172d282641cc44d24418820c2),(556,p 0x1b358b1ac51729282241cc3cd24418820c2),(278,p 0x1b358b1ac51729282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step18207 : Forces 14 118 10 [1,4,0,0,0,3,0,6,0,7,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step65423 : Forces 14 118 12 [1,4,9,0,0,3,0,6,0,7,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step65424 : Forces 14 118 12 [1,4,9,11,0,3,0,6,0,7,0,8,2] [] Required := by
  refine priced 10002 [(213,p 0x366ad464b4a0a9473111ca40c51862883142),(425,p 0x6cd5a8b94941320e61e3148),(426,p 0x6cd5a8a94941120e61a3148),(851,p 0x64b5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step65425 : Forces 14 118 12 [1,4,9,0,11,3,0,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step65426 : Forces 14 118 12 [1,4,9,0,0,3,11,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step65427 : Forces 14 118 12 [1,4,9,0,0,3,0,6,11,7,0,8,2] [] Required := by
  refine priced 10000 [(682,p 0x366ad435691ab41528e62268c41862083102),(227,p 0x1b356a16b49528e62268841842082102),(227,p 0x16b59120e61a2108)] ?_
  decide +kernel

theorem step65428 : Forces 14 118 12 [1,4,9,0,0,3,0,6,0,7,11,8,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61e68841842082102),(714,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step34266 : Forces 14 118 11 [1,4,9,0,0,3,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step65423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65424⟩, step65425⟩, True.intro⟩, step65426⟩, True.intro⟩, step65427⟩, True.intro⟩, step65428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18208 : Forces 14 118 10 [1,4,9,0,0,3,0,6,0,7,0,8,2] [] Required := by
  refine advance 11 13 ?_ step34266
  decide +kernel

theorem step18209 : Forces 14 118 10 [1,4,0,9,0,3,0,6,0,7,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d96941528e622414834618830c2),(833,p 0x6cd5a8b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step18210 : Forces 14 118 10 [1,4,0,0,9,3,0,6,0,7,0,8,2] [] Required := by
  refine priced 10001 [(482,p 0x6cd5a8d9a941528e612728f34618830c2),(602,p 0x6cd5a8a94941120e610728d24418820c2),(121,p 0x6cb5a8a92941120e60e72891c318818c2),(120,p 0xb5ac18c6),(121,p 0x18c6)] ?_
  decide +kernel

theorem step18211 : Forces 14 118 10 [1,4,0,0,0,3,9,6,0,7,0,8,2] [] Required := by
  refine priced 9997 [(26,p 0x6cd5a8d9a940d49c6a4c5d344818840c2),(131,p 0x6cd5a8d9a940b49c5a4c55344818840c2),(263,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(814,p 0x366ad454a4a04a4e3cd24418820c2),(236,p 0x1b2d6a2a4a503c91c318818c2)] ?_
  decide +kernel

theorem step18212 : Forces 14 118 10 [1,4,0,0,0,3,0,6,9,7,0,8,2] [] Required := by
  refine priced 9996 [(288,p 0x6cd5a86ad235682a51cc4cf34618830c2),(65,p 0x6cd5a86ad235682a51cc44d2c518828c2),(512,p 0x6cd5a86ad22d682a51cc44d2c518828c2),(64,p 0x6cd5a86ad22d682a49cc3cd2c518828c2),(257,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step18213 : Forces 14 118 10 [1,4,0,0,0,3,0,6,0,7,9,8,2] [] Required := by
  refine priced 10001 [(83,p 0x1b35282649cc44d34618830c2),(334,p 0x1729282649cc44d24418820c2),(1000,p 0x1729282241cc3cd24418820c2),(333,p 0x1729282241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step9026 : Forces 14 118 9 [1,4,0,0,0,3,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step18207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18208⟩, step18209⟩, step18210⟩, True.intro⟩, step18211⟩, True.intro⟩, step18212⟩, True.intro⟩, step18213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3775 : Forces 14 118 8 [1,4,0,0,0,3,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step9019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9020⟩, step9021⟩, step9022⟩, True.intro⟩, step9023⟩, True.intro⟩, step9024⟩, True.intro⟩, step9025⟩, step9026⟩, True.intro⟩
  decide +kernel

theorem step9027 : Forces 14 118 9 [1,4,0,0,0,3,0,6,0,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a49cc44f34518828c2),(2,p 0x366b166d529282641cc3cd24418820c2),(2,p 0x366b1655325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9028 : Forces 14 118 9 [1,4,8,0,0,3,0,6,0,0,7,0,2] [] Required := by
  refine priced 10002 [(122,p 0x1b358b36d9a941728e62668c41862083102),(488,p 0x1b358b36d96941324e62268c41862083102),(122,p 0x1b358b36b96941320e61e58841842082102),(81,p 0x1b358b2ea92941120e61a48841842082102),(163,p 0x6cd62cbaa4a504483986922106),(548,p 0x6cd62cba64a504483986922106),(82,p 0x6cd62cba64a504473986922106),(162,p 0x1b358b2e99294111ce61a2108)] ?_
  decide +kernel

theorem step9029 : Forces 14 118 9 [1,4,0,8,0,3,0,6,0,0,7,0,2] [] Required := by
  refine priced 10002 [(392,p 0x1b358b36d9a941528e626414834618830c2),(196,p 0x1b358b36b94941324e61e314824418820c2),(294,p 0x1b358b36a94941320e61e314824418820c2),(98,p 0x1b358b36a92941320e61e314824418820c2),(295,p 0x1b358b2ea92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step9030 : Forces 14 118 9 [1,4,0,0,8,3,0,6,0,0,7,0,2] [] Required := by
  refine priced 10001 [(385,p 0x1b358b36d9a941528e612729134618830c2),(288,p 0x1b358b36d96941324e610728d34618830c2),(192,p 0x1b358b36a92941120e610728d24318818c2),(385,p 0xd9ac5974c94a089073091c318818c2)] ?_
  decide +kernel

theorem step9031 : Forces 14 118 9 [1,4,0,0,0,3,8,6,0,0,7,0,2] [] Required := by
  refine priced 4998 [(95,p 0x1b358b36d9a940d49c6a4c5d544818840c2),(429,p 0xd9ac59b54a4a04a4e3cd24418820c2),(238,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step18214 : Forces 14 118 10 [1,4,0,0,0,3,0,6,8,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18215 : Forces 14 118 10 [1,4,9,0,0,3,0,6,8,0,7,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step18216 : Forces 14 118 10 [1,4,0,9,0,3,0,6,8,0,7,0,2] [] Required := by
  refine priced 10002 [(348,p 0xd9ac59b354918a41524e626414834618830c2),(75,p 0xd9ac59b354916a41324e622394834618830c2),(522,p 0xd9ac59b2d4916a41324e61e314824418820c2),(299,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step18217 : Forces 14 118 10 [1,4,0,0,9,3,0,6,8,0,7,0,2] [] Required := by
  refine priced 5002 [(230,p 0xd9ac59b35491aa41728e612729134618830c2),(115,p 0xd9ac59b354918a41324e612728f34618830c2),(172,p 0xd9ac58a52888e73091c318818c2),(115,p 0x366b16294a0e73891c318818c2)] ?_
  decide +kernel

theorem step18218 : Forces 14 118 10 [1,4,0,0,0,3,9,6,8,0,7,0,2] [] Required := by
  refine priced 10002 [(517,p 0x6cd62cd9aa48b520528e44f34518828c2),(62,p 0x366b166cb524529044f2c518828c2),(27,p 0x366b166cb52452903cd2c518828c2),(418,p 0x366b166cb52452903cd24418820c2),(27,p 0x1b358b365a923cd24418820c2),(10,p 0x6cd62c629434d1c318818c2),(99,p 0x6cd62c5a9434b1c318818c2),(285,p 0x6cd62c52943491c318818c2),(79,p 0x366b16294a1a48e18c4),(10,p 0x366b16294a1648e18c4),(179,p 0x1b358b162108)] ?_
  decide +kernel

theorem step18219 : Forces 14 118 10 [1,4,0,0,0,3,0,6,8,9,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step34267 : Forces 14 118 11 [1,4,0,0,0,3,0,6,8,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step34268 : Forces 14 118 11 [1,4,10,0,0,3,0,6,8,0,7,9,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step34269 : Forces 14 118 11 [1,4,0,10,0,3,0,6,8,0,7,9,2] [] Required := by
  refine priced 10003 [(417,p 0x1b35491aa41528e626414834618830c2),(416,p 0x1b2d4914a41324e61e314824418820c2),(417,p 0xb94a49120e61a314824418820c2)] ?_
  decide +kernel

theorem step34270 : Forces 14 118 11 [1,4,0,0,10,3,0,6,8,0,7,9,2] [] Required := by
  refine priced 10002 [(118,p 0x1b35491aa41728e614729134618830c2),(411,p 0x1b35491aa41524e612729134618830c2),(118,p 0x1b35491aa41524e612728f34618830c2),(59,p 0x1b35491aa41524e612728d34518828c2),(470,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step34271 : Forces 14 118 11 [1,4,0,0,0,3,10,6,8,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step34272 : Forces 14 118 11 [1,4,0,0,0,3,0,6,8,10,7,9,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step18220 : Forces 14 118 10 [1,4,0,0,0,3,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step34267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34268⟩, step34269⟩, step34270⟩, True.intro⟩, step34271⟩, True.intro⟩, True.intro⟩, step34272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9032 : Forces 14 118 9 [1,4,0,0,0,3,0,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step18214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18215⟩, step18216⟩, step18217⟩, True.intro⟩, step18218⟩, True.intro⟩, True.intro⟩, step18219⟩, True.intro⟩, step18220⟩, True.intro⟩
  decide +kernel

theorem step9033 : Forces 14 118 9 [1,4,0,0,0,3,0,6,0,8,7,0,2] [] Required := by
  refine priced 10002 [(556,p 0x1b358b1ac5172d282641cc44d2c418820c2),(277,p 0x1b358b1ac5172d282641cc44d24418820c2),(556,p 0x1b358b1ac51729282241cc3cd24418820c2),(278,p 0x1b358b1ac51729282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step18221 : Forces 14 118 10 [1,4,0,0,0,3,0,6,0,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step18222 : Forces 14 118 10 [1,4,9,0,0,3,0,6,0,0,7,8,2] [] Required := by
  refine priced 16 [(1,p 0x36b94941120e61e68a41842082102),(1,p 0x2ea92941120e61a48841842082102),(1,p 0xba64a504473986922106),(1,p 0x2e992940f1ce61a2108),(2,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step65429 : Forces 14 118 12 [1,4,0,9,0,3,0,6,0,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65430 : Forces 14 118 12 [1,4,11,9,0,3,0,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step65431 : Forces 14 118 12 [1,4,0,9,11,3,0,6,0,0,7,8,2] [] Required := by
  refine priced 10005 [(423,p 0x1b6cd4a0a94730939441c834618830c2),(305,p 0x1b64b4a0992730839439c834618830c2),(211,p 0xdaa4a5044839839ca24318818c2),(141,p 0xba64a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step65432 : Forces 14 118 12 [1,4,0,9,0,3,11,6,0,0,7,8,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step65433 : Forces 14 118 12 [1,4,0,9,0,3,0,6,11,0,7,8,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step65434 : Forces 14 118 12 [1,4,0,9,0,3,0,6,0,11,7,8,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(833,p 0xb94941320e61e394824418820c2),(278,p 0xb94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step34273 : Forces 14 118 11 [1,4,0,9,0,3,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step65429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65430⟩, True.intro⟩, step65431⟩, True.intro⟩, step65432⟩, True.intro⟩, step65433⟩, step65434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18223 : Forces 14 118 10 [1,4,0,9,0,3,0,6,0,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step34273
  decide +kernel

theorem step18224 : Forces 14 118 10 [1,4,0,0,9,3,0,6,0,0,7,8,2] [] Required := by
  refine priced 10000 [(513,p 0x36d9a941524e612729134618830c2),(85,p 0x36d96941324e610728f34618830c2),(257,p 0x36a92941120e60e728d24318818c2),(85,p 0x174c94a088e730b1c318818c2),(513,p 0x174c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step18225 : Forces 14 118 10 [1,4,0,0,0,3,9,6,0,0,7,8,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step18226 : Forces 14 118 10 [1,4,0,0,0,3,0,6,9,0,7,8,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step18227 : Forces 14 118 10 [1,4,0,0,0,3,0,6,0,9,7,8,2] [] Required := by
  refine priced 10001 [(83,p 0x1b35282649cc44d34618830c2),(334,p 0x1729282649cc44d24418820c2),(1000,p 0x1729282241cc3cd24418820c2),(333,p 0x1729282241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step9034 : Forces 14 118 9 [1,4,0,0,0,3,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step18221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18222⟩, step18223⟩, step18224⟩, True.intro⟩, step18225⟩, True.intro⟩, step18226⟩, step18227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3776 : Forces 14 118 8 [1,4,0,0,0,3,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step9027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9028⟩, step9029⟩, step9030⟩, True.intro⟩, step9031⟩, True.intro⟩, step9032⟩, step9033⟩, True.intro⟩, step9034⟩, True.intro⟩
  decide +kernel

end Pure14L118
