import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2775 : Forces 14 118 8 [1,0,0,0,0,6,4,0,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94838941889e6962882),(2,p 0x36daaa92838841879a4922082),(2,p 0x1b5534c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13449 : Forces 14 118 10 [1,7,0,0,0,6,4,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step47600 : Forces 14 118 12 [1,7,9,0,0,6,4,0,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step47601 : Forces 14 118 12 [1,7,9,11,0,6,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6d529071283111ca40a51852882942),(715,p 0xdb2aa64a0e21061e2948)] ?_
  decide +kernel

theorem step47602 : Forces 14 118 12 [1,7,9,0,11,6,4,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step47603 : Forces 14 118 12 [1,7,9,0,0,6,4,11,0,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x36daa525025271e68841842082102),(1,p 0xdaaa92940949c7962106)] ?_
  decide +kernel

theorem step85984 : Forces 14 118 13 [1,7,9,0,0,6,4,0,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step85985 : Forces 14 118 13 [1,7,9,12,0,6,4,0,11,0,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x36d9aa49529071483111ca40e51862883142),(577,p 0x6db2949264a0e25061e3148),(64,p 0x6db294926420e21061e3148)] ?_
  decide +kernel

theorem step85986 : Forces 14 118 13 [1,7,9,0,12,6,4,0,11,0,0,2,3] [] Required := by
  refine priced 33 [(2,p 0x36d9aa495290714830941478e41862083102),(2,p 0xdaa52924c841c2108),(1,p 0x3652944c841c2108),(2,p 0xd94a5084202108)] ?_
  decide +kernel

theorem step85987 : Forces 14 118 13 [1,7,9,0,0,6,4,12,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step132530 : Forces 14 118 14 [1,7,9,0,0,6,4,0,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step132531 : Forces 14 118 14 [1,7,9,13,0,6,4,0,11,12,0,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b356a1ab49529071283111ca40c51852882942),(1053,p 0x1b316a264a0e21061e2948)] ?_
  decide +kernel

theorem step132532 : Forces 14 118 14 [1,7,9,0,13,6,4,0,11,12,0,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step132533 : Forces 14 118 14 [1,7,9,0,0,6,4,13,11,12,0,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step132534 : Forces 14 118 14 [1,7,9,0,0,6,4,0,11,12,13,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e21061e58841842082102),(1666,p 0x21081a2108)] ?_
  decide +kernel

theorem step85988 : Forces 14 118 13 [1,7,9,0,0,6,4,0,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step132530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132531⟩, step132532⟩, True.intro⟩, True.intro⟩, step132533⟩, True.intro⟩, True.intro⟩, step132534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85989 : Forces 14 118 13 [1,7,9,0,0,6,4,0,11,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47604 : Forces 14 118 12 [1,7,9,0,0,6,4,0,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step85984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85985⟩, step85986⟩, True.intro⟩, True.intro⟩, step85987⟩, True.intro⟩, step85988⟩, step85989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47605 : Forces 14 118 12 [1,7,9,0,0,6,4,0,0,11,0,2,3] [] Required := by
  refine priced 9999 [(377,p 0x6cd5a8daa520e29062278e41852082902),(189,p 0x6cd5a8caa520e25062278a41842082102),(566,p 0x6cd5a8aa64a0e21061e58841842082102),(566,p 0x356b2a89083884187922106)] ?_
  decide +kernel

theorem step47606 : Forces 14 118 12 [1,7,9,0,0,6,4,0,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25717 : Forces 14 118 11 [1,7,9,0,0,6,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47601⟩, step47602⟩, True.intro⟩, True.intro⟩, step47603⟩, step47604⟩, step47605⟩, step47606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13450 : Forces 14 118 10 [1,7,9,0,0,6,4,0,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step25717
  decide +kernel

theorem step13451 : Forces 14 118 10 [1,7,0,9,0,6,4,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(159,p 0xdb6daa4a0e250622394834518828c2),(317,p 0xdb6caa4a0e25062239482c418820c2),(159,p 0xdb6caa4a0e25061e39482c418820c2),(317,p 0xdb6aaa4a0e25061e39482c418820c2),(477,p 0xdb6aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13452 : Forces 14 118 10 [1,7,0,0,9,6,4,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(217,p 0xdb6db2520e29061282913c618830c2),(435,p 0xdb6daa520e250612828f34518828c2),(218,p 0x6db553210710830d24318818c2),(217,p 0x6d9553210710830d1c318818c2),(435,p 0x36aaa89083891c318818c2)] ?_
  decide +kernel

theorem step13453 : Forces 14 118 10 [1,7,0,0,0,6,4,9,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step47607 : Forces 14 118 12 [1,7,0,0,0,6,4,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step85990 : Forces 14 118 13 [1,7,11,0,0,6,4,0,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step85991 : Forces 14 118 13 [1,7,11,12,0,6,4,0,9,0,0,2,3] [] Required := by
  refine priced 10002 [(476,p 0x36d9aa49529071283111ca40c51852882942),(953,p 0x6db2949264a0e25061e3148)] ?_
  decide +kernel

theorem step85992 : Forces 14 118 13 [1,7,11,0,12,6,4,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step85993 : Forces 14 118 13 [1,7,11,0,0,6,4,12,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x1b54a5247922106)] ?_
  decide +kernel

theorem step85994 : Forces 14 118 13 [1,7,11,0,0,6,4,0,9,12,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e25062278e41852082902),(833,p 0x366ad435692a520e25062278a41842082102)] ?_
  decide +kernel

theorem step85995 : Forces 14 118 13 [1,7,11,0,0,6,4,0,9,0,12,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x1b3149264a0e25061e68841842082102),(556,p 0x14a51321071a2108),(1666,p 0x529421081a2108)] ?_
  decide +kernel

theorem step47608 : Forces 14 118 12 [1,7,11,0,0,6,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step85990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85991⟩, step85992⟩, True.intro⟩, True.intro⟩, step85993⟩, True.intro⟩, step85994⟩, step85995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47609 : Forces 14 118 12 [1,7,0,11,0,6,4,0,9,0,0,2,3] [] Required := by
  refine priced 9998 [(104,p 0x6db35492a520e29062641483c618830c2),(104,p 0x6db35492a520e290622394834518828c2),(104,p 0x6db31492a520e250622394834418820c2),(521,p 0x6db31492a4a0e25061e39482c418820c2),(521,p 0x6db2949264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step47610 : Forces 14 118 12 [1,7,0,0,11,6,4,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(171,p 0x6db35492a520e29061282913c618830c2),(855,p 0x6db35492a4a0e250610828f2c418820c2),(171,p 0x36a94a493250710830b24318818c2),(85,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step47611 : Forces 14 118 12 [1,7,0,0,0,6,4,11,9,0,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x36d94a48a520528e44f24418820c2),(666,p 0x1b6ca52452903cd24418820c2),(667,p 0xdaa52923c91c318818c2)] ?_
  decide +kernel

theorem step47612 : Forces 14 118 12 [1,7,0,0,0,6,4,0,9,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step47613 : Forces 14 118 12 [1,7,0,0,0,6,4,0,9,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50842059218c6)] ?_
  decide +kernel

theorem step25718 : Forces 14 118 11 [1,7,0,0,0,6,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47608⟩, step47609⟩, step47610⟩, True.intro⟩, True.intro⟩, step47611⟩, True.intro⟩, step47612⟩, step47613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13454 : Forces 14 118 10 [1,7,0,0,0,6,4,0,9,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step25718
  decide +kernel

theorem step13455 : Forces 14 118 10 [1,7,0,0,0,6,4,0,0,9,0,2,3] [] Required := by
  refine priced 10002 [(357,p 0xd9ab51b54a41c520c44f34518828c2),(119,p 0xd9ab51b54a41c4a0c44f34418820c2),(357,p 0xd9ab51954a41c4a0c44f2c418820c2),(238,p 0xd9ab5154c941c420c3cd24418820c2),(239,p 0xd9ab5154c841c420c3cb24318818c2),(595,p 0x18c6)] ?_
  decide +kernel

theorem step13456 : Forces 14 118 10 [1,7,0,0,0,6,4,0,0,0,9,2,3] [] Required := by
  refine priced 10002 [(435,p 0x6db54941c4a0c3cf24418820c2),(652,p 0x36aa2420e3cb24318818c2),(2826,p 0x55344841c59218c6),(1957,p 0x94a459218c6)] ?_
  decide +kernel

theorem step6387 : Forces 14 118 9 [1,7,0,0,0,6,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13450⟩, step13451⟩, step13452⟩, True.intro⟩, True.intro⟩, step13453⟩, step13454⟩, step13455⟩, step13456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2776 : Forces 14 118 8 [1,7,0,0,0,6,4,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6387
  decide +kernel

theorem step2777 : Forces 14 118 8 [1,0,7,0,0,6,4,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(503,p 0x1b6db54a41c520c44f1c83162882),(67,p 0x1b6db54a41c4a0c44f1883122082),(336,p 0x1b6d54c941c420c3cb1083122082),(336,p 0x1b5d54c841c420c3c910830e1882),(335,p 0xdaaaa6420e34910830e1882),(168,p 0xdaaaa2420e34910830e1882),(101,p 0x1525290a1082)] ?_
  decide +kernel

theorem step2778 : Forces 14 118 8 [1,0,0,7,0,6,4,0,0,0,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x1b6db5ca41c4a0c4472906962882),(454,p 0x1b6d554941c4a0c3c72904922082),(455,p 0x1b6d54c941c420c3c62904922082)] ?_
  decide +kernel

theorem step2779 : Forces 14 118 8 [1,0,0,0,7,6,4,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(31,p 0x1b6db54a41c520c25052279a3082),(719,p 0x1b6db54a41c4a0c25051e6962882),(313,p 0x1b6d54c841c420c21051a48e1882),(124,p 0x6d755321071238e1882),(126,p 0x6d755121071238e1882),(124,p 0x6d54d121071238e1882),(32,p 0x5494a438a1082)] ?_
  decide +kernel

theorem step2780 : Forces 14 118 8 [1,0,0,0,0,6,4,7,0,0,0,2,3] [] Required := by
  refine priced 9999 [(85,p 0x1b6db35281a938d498daa9a64882),(86,p 0x1b6db35281a938d498aaa8a24082),(940,p 0xdb6a94940949c79a4922082),(342,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step2781 : Forces 14 118 8 [1,0,0,0,0,6,4,0,7,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b6cd524a94838941889e6922082),(454,p 0x1b6cd524a92838941889e6922082),(227,p 0x1b64a524992838941879a4922082),(228,p 0x1b54a524990838841879248e1882),(454,p 0x38a1082)] ?_
  decide +kernel

theorem step2782 : Forces 14 118 8 [1,0,0,0,0,6,4,0,0,7,0,2,3] [] Required := by
  refine priced 10001 [(235,p 0x1b356a36a94838941889e6922082),(589,p 0x1b356a32a94838941889e6922082),(117,p 0x1b356a32a92838941889e6922082),(59,p 0x1b356a32a92838941879a4922082),(59,p 0x1b356a2aa92838841879a4922082),(59,p 0x1b356a2aa9283884187964922082),(176,p 0x1b356a2a890838841879648e1882),(706,p 0x38a1082)] ?_
  decide +kernel

theorem step2783 : Forces 14 118 8 [1,0,0,0,0,6,4,0,0,0,7,2,3] [] Required := by
  refine priced 10001 [(238,p 0xdb6a94838941889e5962882),(238,p 0xdb6a94838941889e5922082),(476,p 0xdae992838841879a5922082),(477,p 0x6d54c941c79648e1882),(476,p 0x1344841c59238a1082),(476,p 0x4c842059238a1082)] ?_
  decide +kernel

theorem step1415 : Forces 14 118 7 [1,0,0,0,0,6,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step2775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2776⟩, step2777⟩, step2778⟩, step2779⟩, True.intro⟩, True.intro⟩, step2780⟩, step2781⟩, step2782⟩, step2783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2784 : Forces 14 118 8 [1,0,0,0,0,0,4,6,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5029272689e6962882),(2,p 0x36daa525025272279a4922082),(2,p 0x1b55325281e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13457 : Forces 14 118 10 [1,7,0,0,0,0,4,6,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step13458 : Forces 14 118 10 [1,7,9,0,0,0,4,6,0,0,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0xdb6a94940a49c9a258a41842082102),(527,p 0xdb6a94940949c89e58a41842082102),(526,p 0xdb2a94940949c89e58a41842082102),(526,p 0x6554c94a07962108)] ?_
  decide +kernel

theorem step47614 : Forces 14 118 12 [1,7,0,9,0,0,4,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step47615 : Forces 14 118 12 [1,7,11,9,0,0,4,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4d11ca40a51852882942),(715,p 0xdb2a92940949c89e2948)] ?_
  decide +kernel

theorem step85996 : Forces 14 118 13 [1,7,0,9,11,0,4,6,0,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step85997 : Forces 14 118 13 [1,7,12,9,11,0,4,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step85998 : Forces 14 118 13 [1,7,0,9,11,12,4,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step85999 : Forces 14 118 13 [1,7,0,9,11,0,4,6,12,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x36d98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step86000 : Forces 14 118 13 [1,7,0,9,11,0,4,6,0,12,0,2,3] [] Required := by
  refine priced 9998 [(361,p 0x366ad46cc4a0524e4c831441882c518828c2),(844,p 0x366ad454a4a0524e44831431882c418820c2),(120,p 0x1b356a2a5250252722318a2c418820c2)] ?_
  decide +kernel

theorem step132535 : Forces 14 118 14 [1,7,0,9,11,0,4,6,0,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step132536 : Forces 14 118 14 [1,7,13,9,11,0,4,6,0,0,12,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step132537 : Forces 14 118 14 [1,7,0,9,11,13,4,6,0,0,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step132538 : Forces 14 118 14 [1,7,0,9,11,0,4,6,13,0,12,2,3] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e4c831441882c518828c2),(556,p 0xa528398c24318818c2),(278,p 0x14a50731818c6)] ?_
  decide +kernel

theorem step132539 : Forces 14 118 14 [1,7,0,9,11,0,4,6,0,13,12,2,3] [] Required := by
  refine priced 10001 [(667,p 0x6cb4a0524e4c831441882c518828c2),(666,p 0x2a4a50252722398a24418820c2)] ?_
  decide +kernel

theorem step86001 : Forces 14 118 13 [1,7,0,9,11,0,4,6,0,0,12,2,3] [] Required := by
  refine splitGap ?_ step132535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132536⟩, True.intro⟩, True.intro⟩, step132537⟩, True.intro⟩, True.intro⟩, step132538⟩, step132539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47616 : Forces 14 118 12 [1,7,0,9,11,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step85996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85997⟩, True.intro⟩, True.intro⟩, step85998⟩, True.intro⟩, True.intro⟩, step85999⟩, step86000⟩, step86001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47617 : Forces 14 118 12 [1,7,0,9,0,11,4,6,0,0,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x6db54a4a0524e25262239482c418820c2),(833,p 0x36daa525025271e314824418820c2),(83,p 0x36aa64a5025271a294824318818c2),(250,p 0x6d54c94a0294a)] ?_
  decide +kernel

theorem step47618 : Forces 14 118 12 [1,7,0,9,0,0,4,6,11,0,0,2,3] [] Required := by
  refine priced 10001 [(213,p 0x6db35491aa40c51caa641483c518828c2),(319,p 0x6db314914a40a51c9a239482c518828c2),(319,p 0x6db314914a40a51c9a239482c418820c2),(213,p 0x1b54a524796294824318818c2),(425,p 0x6ca528796294824318818c2)] ?_
  decide +kernel

theorem step47619 : Forces 14 118 12 [1,7,0,9,0,0,4,6,0,11,0,2,3] [] Required := by
  refine priced 10004 [(110,p 0x6cd5a8d9a940d49caa6414834518828c2),(385,p 0x6cd5a8c94940a49c9a239482c518828c2),(164,p 0x6cd5a8a94940a49c89e31482c418820c2),(550,p 0x6cd5a8a94940949c89e314824418820c2),(165,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step47620 : Forces 14 118 12 [1,7,0,9,0,0,4,6,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step25719 : Forces 14 118 11 [1,7,0,9,0,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47615⟩, True.intro⟩, step47616⟩, step47617⟩, True.intro⟩, True.intro⟩, step47618⟩, step47619⟩, step47620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13459 : Forces 14 118 10 [1,7,0,9,0,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step25719
  decide +kernel

theorem step47621 : Forces 14 118 12 [1,7,0,0,9,0,4,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step47622 : Forces 14 118 12 [1,7,11,0,9,0,4,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(263,p 0x6db64a4a0524e4c831478a41852082902),(790,p 0x6db54a4a0524e44831458a41842082102),(263,p 0x6db54a4a04a4e44731458a41842082102),(263,p 0x1b553252812939118c5162106),(263,p 0x1b55325281293873182108)] ?_
  decide +kernel

theorem step86002 : Forces 14 118 13 [1,7,0,11,9,0,4,6,0,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step86003 : Forces 14 118 13 [1,7,12,11,9,0,4,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step86004 : Forces 14 118 13 [1,7,0,11,9,12,4,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step86005 : Forces 14 118 13 [1,7,0,11,9,0,4,6,12,0,0,2,3] [] Required := by
  refine priced 10000 [(118,p 0x36d9aa48d520628e4c9314418834518828c2),(117,p 0x36d9aa48c520528e4c931441882c518828c2),(706,p 0x36d98a48a520528e4c831439882c518828c2),(471,p 0x6ca528398c1c318818c2)] ?_
  decide +kernel

theorem step86006 : Forces 14 118 13 [1,7,0,11,9,0,4,6,0,12,0,2,3] [] Required := by
  refine priced 9998 [(361,p 0x366ad46cc4a0524e4c831441882c518828c2),(844,p 0x366ad454a4a0524e44831431882c418820c2),(120,p 0x1b356a2a5250252722318a2c418820c2)] ?_
  decide +kernel

theorem step132540 : Forces 14 118 14 [1,7,0,11,9,0,4,6,0,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step132541 : Forces 14 118 14 [1,7,13,11,9,0,4,6,0,0,12,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step132542 : Forces 14 118 14 [1,7,0,11,9,13,4,6,0,0,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step132543 : Forces 14 118 14 [1,7,0,11,9,0,4,6,13,0,12,2,3] [] Required := by
  refine priced 9999 [(323,p 0xd9aa48d520628e4c9314418834518828c2),(322,p 0xd9aa48c520528e4c931441882c518828c2),(1290,p 0xa528398c1c318818c2)] ?_
  decide +kernel

theorem step173644 : Forces 14 118 16 [1,7,0,11,9,0,4,6,0,13,12,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step180664 : Forces 14 118 17 [1,7,15,11,9,0,4,6,0,13,12,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c99062873103186),(2,p 0x54a4a04a4e4473143188),(2,p 0x1325281e318a)] ?_
  decide +kernel

theorem step180665 : Forces 14 118 17 [1,7,15,11,9,16,4,6,0,13,12,2,3] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step180666 : Forces 14 118 17 [1,7,15,11,9,0,4,6,16,13,12,2,3] [] Required := by
  refine collision 0 5 8 12 43 ?_
  decide +kernel

theorem step173645 : Forces 14 118 16 [1,7,15,11,9,0,4,6,0,13,12,2,3] [] Required := by
  refine splitGap ?_ step180664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180665⟩, True.intro⟩, True.intro⟩, step180666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173646 : Forces 14 118 16 [1,7,0,11,9,15,4,6,0,13,12,2,3] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step173647 : Forces 14 118 16 [1,7,0,11,9,0,4,6,15,13,12,2,3] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step160531 : Forces 14 118 15 [1,7,0,11,9,0,4,6,0,13,12,2,3] [] Required := by
  refine splitGap ?_ step173644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173645⟩, True.intro⟩, True.intro⟩, step173646⟩, True.intro⟩, True.intro⟩, step173647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132544 : Forces 14 118 14 [1,7,0,11,9,0,4,6,0,13,12,2,3] [] Required := by
  refine advance 10 12 ?_ step160531
  decide +kernel

theorem step86007 : Forces 14 118 13 [1,7,0,11,9,0,4,6,0,0,12,2,3] [] Required := by
  refine splitGap ?_ step132540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132541⟩, True.intro⟩, True.intro⟩, step132542⟩, True.intro⟩, True.intro⟩, step132543⟩, step132544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47623 : Forces 14 118 12 [1,7,0,11,9,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step86002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86003⟩, True.intro⟩, True.intro⟩, step86004⟩, True.intro⟩, True.intro⟩, step86005⟩, step86006⟩, step86007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47624 : Forces 14 118 12 [1,7,0,0,9,11,4,6,0,0,0,2,3] [] Required := by
  refine priced 10000 [(189,p 0x36db65250292712930f2c518828c2),(377,p 0x36db25250292712930f2c518828c2),(189,p 0x36db25250292712930f2c418820c2),(94,p 0x1b6d5252812938b24418820c2),(189,p 0x1b655252812938b24418820c2),(377,p 0x1b655252812938b24318818c2),(94,p 0x1b5d5252812938b24318818c2)] ?_
  decide +kernel

theorem step47625 : Forces 14 118 12 [1,7,0,0,9,0,4,6,11,0,0,2,3] [] Required := by
  refine priced 10004 [(255,p 0x6db35491aa40c51ca92629134518828c2),(446,p 0x6db314914a40a51c990628f2c518828c2),(191,p 0x6db294914a40a51c990628d2c418820c2),(573,p 0x1b294a0e630b1c318818c2)] ?_
  decide +kernel

theorem step47626 : Forces 14 118 12 [1,7,0,0,9,0,4,6,0,11,0,2,3] [] Required := by
  refine priced 4999 [(156,p 0x6cd5a8d98940a49c990628f2c518828c2),(391,p 0x6cd5a8a94940a49c890628d2c418820c2),(78,p 0x6cd5a8a94940a49c890628b2c418820c2),(78,p 0x6cd5a8a92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step47627 : Forces 14 118 12 [1,7,0,0,9,0,4,6,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step25720 : Forces 14 118 11 [1,7,0,0,9,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47622⟩, step47623⟩, True.intro⟩, step47624⟩, True.intro⟩, True.intro⟩, step47625⟩, step47626⟩, step47627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13460 : Forces 14 118 10 [1,7,0,0,9,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step25720
  decide +kernel

theorem step13461 : Forces 14 118 10 [1,7,0,0,0,9,4,6,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step13462 : Forces 14 118 10 [1,7,0,0,0,0,4,6,9,0,0,2,3] [] Required := by
  refine priced 9998 [(513,p 0xdb66a92314814a39344f2c518828c2),(256,p 0xdb66292294814a39344f2c518828c2),(769,p 0x36a94a49134b24318818c2)] ?_
  decide +kernel

theorem step13463 : Forces 14 118 10 [1,7,0,0,0,0,4,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(357,p 0xd9ab519292814939344f2c518828c2),(357,p 0xd9ab519292814939344d2c418820c2),(357,p 0xd9ab51529281293913cd24418820c2),(358,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step13464 : Forces 14 118 10 [1,7,0,0,0,0,4,6,0,0,9,2,3] [] Required := by
  refine priced 9999 [(166,p 0x6db35281a93954d12c518828c2),(760,p 0x6d529281293913cd24418820c2),(24,p 0x6d529281293913cb24318818c2),(285,p 0x6d525281293913cb1c318818c2),(24,p 0x6d5252812938f2cb1c318818c2),(926,p 0x55325281e59218c6),(1996,p 0x59218c6)] ?_
  decide +kernel

theorem step6388 : Forces 14 118 9 [1,7,0,0,0,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13458⟩, step13459⟩, step13460⟩, step13461⟩, True.intro⟩, True.intro⟩, step13462⟩, step13463⟩, step13464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2785 : Forces 14 118 8 [1,7,0,0,0,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6388
  decide +kernel

theorem step2786 : Forces 14 118 8 [1,0,7,0,0,0,4,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(146,p 0x1b6db2d2814939344f1883162882),(97,p 0x1b6d9292814939344d1483162882),(437,p 0x1b6d5292814939344d1483122082),(97,p 0x1b6d5292814939344b1483122082),(485,p 0x1b6d529281293913cb1483122082),(194,p 0x1b5d5252812938f34910830e1882),(292,p 0xdaa992940f2c910830e1882)] ?_
  decide +kernel

theorem step2787 : Forces 14 118 8 [1,0,0,7,0,0,4,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(571,p 0x1b6db2d281493934482905962882),(286,p 0x1b6d529281293913c62905922082),(286,p 0x1b6d529281293913c62904922082),(286,p 0x1b55325281293912c529048e1882)] ?_
  decide +kernel

theorem step6389 : Forces 14 118 9 [1,0,0,0,7,0,4,6,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step47628 : Forces 14 118 12 [1,8,0,0,7,0,4,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step47629 : Forces 14 118 12 [1,8,11,0,7,0,4,6,0,0,0,2,3] [] Required := by
  refine priced 9997 [(194,p 0x6db6cd4a06a4e54931488e41852082902),(194,p 0x6db64a4a0524e4c831478a41852082902),(777,p 0x6db54a4a04a4e44831458a41842082102),(291,p 0x1b553252812938f18c5162106)] ?_
  decide +kernel

theorem step47630 : Forces 14 118 12 [1,8,0,11,7,0,4,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831439882c518828c2),(741,p 0x6db5ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step47631 : Forces 14 118 12 [1,8,0,0,7,11,4,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x36db65250292712930f2c518828c2),(357,p 0x1b655252812938b24418820c2),(358,p 0x1b655252812938b24318818c2)] ?_
  decide +kernel

theorem step47632 : Forces 14 118 12 [1,8,0,0,7,0,4,6,11,0,0,2,3] [] Required := by
  refine priced 10004 [(255,p 0x6db35491aa40c51ca92629134518828c2),(446,p 0x6db314914a40a51c990628f2c518828c2),(191,p 0x6db294914a40a51c990628d2c418820c2),(573,p 0x1b294a0e630b1c318818c2)] ?_
  decide +kernel

theorem step47633 : Forces 14 118 12 [1,8,0,0,7,0,4,6,0,11,0,2,3] [] Required := by
  refine priced 4999 [(156,p 0x6cd5a8d98940a49c990628f2c518828c2),(391,p 0x6cd5a8a94940a49c890628d2c418820c2),(78,p 0x6cd5a8a94940a49c890628b2c418820c2),(78,p 0x6cd5a8a92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step47634 : Forces 14 118 12 [1,8,0,0,7,0,4,6,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step25721 : Forces 14 118 11 [1,8,0,0,7,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47629⟩, step47630⟩, True.intro⟩, step47631⟩, True.intro⟩, True.intro⟩, step47632⟩, step47633⟩, step47634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13465 : Forces 14 118 10 [1,8,0,0,7,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step25721
  decide +kernel

theorem step6390 : Forces 14 118 9 [1,8,0,0,7,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13465
  decide +kernel

theorem step6391 : Forces 14 118 9 [1,0,8,0,7,0,4,6,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0xdb6d94940a49c990628d1483162882),(833,p 0xdb6a94940949c890628b1483122082),(208,p 0xdaaa92940949c88e628b10830e1882),(209,p 0xdaaa92940949c78c628b10830e1882)] ?_
  decide +kernel

theorem step6392 : Forces 14 118 9 [1,0,0,8,7,0,4,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(132,p 0xdb6d96940a49c99262883106962882),(41,p 0xdb6d96940a49c99062883106962882),(568,p 0xdb6d96940a49c99062873106962882),(132,p 0xdb6c94940a49c99062873106962882),(41,p 0xdb6a92940949c89062873105962882),(50,p 0xdb6a92940949c89062863105962882),(41,p 0xdb6a92940949c890628631058e1882),(247,p 0xd5ac38a1082),(816,p 0xa1082)] ?_
  decide +kernel

theorem step6393 : Forces 14 118 9 [1,0,0,0,7,8,4,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e25261e6962882),(2,p 0x36daa525025271a4922082),(2,p 0x1b55325281238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6394 : Forces 14 118 9 [1,0,0,0,7,0,4,6,8,0,0,2,3] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a39320c51e6962882),(217,p 0xd94a50f18c51238e1882)] ?_
  decide +kernel

theorem step6395 : Forces 14 118 9 [1,0,0,0,7,0,4,6,0,8,0,2,3] [] Required := by
  refine priced 10001 [(208,p 0xd9ab51b35281a939528c52279a3082),(296,p 0xd9ab51b2d2814939120c51a5962882),(564,p 0xd9ab515292812939120c51a5922082),(89,p 0x6cd5a8a9294111cc51648e1882),(327,p 0x38a1082)] ?_
  decide +kernel

theorem step6396 : Forces 14 118 9 [1,0,0,0,7,0,4,6,0,0,8,2,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step2788 : Forces 14 118 8 [1,0,0,0,7,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6390⟩, step6391⟩, step6392⟩, True.intro⟩, step6393⟩, True.intro⟩, True.intro⟩, step6394⟩, step6395⟩, step6396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2789 : Forces 14 118 8 [1,0,0,0,0,7,4,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(85,p 0x1b6db35281a938d498daa9a64882),(86,p 0x1b6db35281a938d498aaa8a24082),(940,p 0xdb6a94940949c79a4922082),(342,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step2790 : Forces 14 118 8 [1,0,0,0,0,0,4,6,7,0,0,2,3] [] Required := by
  refine priced 10001 [(41,p 0x1b6cd5246a90354736baa9a64882),(163,p 0x1b6cd5246a9035472a9a26962882),(245,p 0x1b6cd5245a9029472689e6962882),(163,p 0x1b6cd5245a9029472689e5962882),(898,p 0x6d529492259648e1882)] ?_
  decide +kernel

theorem step2791 : Forces 14 118 8 [1,0,0,0,0,0,4,6,0,7,0,2,3] [] Required := by
  refine priced 9998 [(276,p 0x1b356a36625029272689e5962882),(304,p 0x1b356a2a525029272689a5922082),(55,p 0x1b356a2a525029272289a5922082),(166,p 0x1b356a2a525029272289a4922082),(55,p 0x1b356a2a525029272279a4922082),(304,p 0x1b356a2a525025272279a4922082),(55,p 0x1b356a2a52502527227964922082),(221,p 0x1b356a2a525025272279648e1882),(636,p 0x59238a1082)] ?_
  decide +kernel

theorem step2792 : Forces 14 118 8 [1,0,0,0,0,0,4,6,0,0,7,2,3] [] Required := by
  refine priced 9998 [(395,p 0xdb66a502927268a26962882),(131,p 0xdb66a5025272689e6962882),(527,p 0x6d325282269648e1882),(394,p 0x5d325281e69648e1882),(395,p 0x55325281a59238a1082),(658,p 0x25291a59238a1082)] ?_
  decide +kernel

theorem step1416 : Forces 14 118 7 [1,0,0,0,0,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step2784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2785⟩, step2786⟩, step2787⟩, step2788⟩, step2789⟩, True.intro⟩, True.intro⟩, step2790⟩, step2791⟩, step2792⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
