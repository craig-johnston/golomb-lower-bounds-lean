import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19319 : Forces 14 118 10 [1,7,0,5,0,0,0,0,3,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step19320 : Forces 14 118 10 [1,7,9,5,0,0,0,0,3,0,0,4,2] [] Required := by
  refine priced 10001 [(196,p 0xdb66a925554d31ca40e51862883142),(502,p 0xdb66a925534cf18a40a51852882942),(391,p 0x36a94a4934cf3452902946),(531,p 0x6d529492679e294a),(391,p 0x65529492679e294a),(168,p 0x5d529492679a294a),(391,p 0x294a2679a294a),(167,p 0x294a1e318c)] ?_
  decide +kernel

theorem step19321 : Forces 14 118 10 [1,7,0,5,9,0,0,0,3,0,0,4,2] [] Required := by
  refine priced 10001 [(268,p 0xdb66a925d54c9314398834618830c2),(625,p 0xdb66a925d54c8314398834518828c2),(89,p 0x6d529492699e318a24418820c2),(447,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step36446 : Forces 14 118 11 [1,7,0,5,0,9,0,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step36447 : Forces 14 118 11 [1,7,10,5,0,9,0,0,3,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492ea92730f1ca40c51852882942),(1,p 0xdaa52924d31ce61a2948)] ?_
  decide +kernel

theorem step36448 : Forces 14 118 11 [1,7,0,5,10,9,0,0,3,0,0,4,2] [] Required := by
  refine priced 10002 [(103,p 0x6db35492ea92730939449c83c618830c2),(103,p 0x6db35492ea92730939449c834618830c2),(103,p 0x6db35492ea92730939439c834618830c2),(516,p 0x6db35492ea92730839439c834518828c2),(103,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step69127 : Forces 14 118 12 [1,7,0,5,0,9,10,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step69128 : Forces 14 118 12 [1,7,11,5,0,9,10,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step69129 : Forces 14 118 12 [1,7,0,5,11,9,10,0,3,0,0,4,2] [] Required := by
  refine priced 9993 [(169,p 0x36d9aa49b2d071483094144a083c718838c2),(339,p 0x1b6cd524b9483894184a0a34618830c2),(339,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step115518 : Forces 14 118 13 [1,7,0,5,0,9,10,11,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step115519 : Forces 14 118 13 [1,7,12,5,0,9,10,11,3,0,0,4,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step115520 : Forces 14 118 13 [1,7,0,5,12,9,10,11,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step115521 : Forces 14 118 13 [1,7,0,5,0,9,10,11,3,12,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad2356826394834518828c2)] ?_
  decide +kernel

theorem step151473 : Forces 14 118 14 [1,7,0,5,0,9,10,11,3,0,12,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151474 : Forces 14 118 14 [1,7,13,5,0,9,10,11,3,0,12,4,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step151475 : Forces 14 118 14 [1,7,0,5,13,9,10,11,3,0,12,4,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step151476 : Forces 14 118 14 [1,7,0,5,0,9,10,11,3,13,12,4,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115522 : Forces 14 118 13 [1,7,0,5,0,9,10,11,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step151473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151474⟩, True.intro⟩, step151475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69130 : Forces 14 118 12 [1,7,0,5,0,9,10,11,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115519⟩, True.intro⟩, step115520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115521⟩, step115522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69131 : Forces 14 118 12 [1,7,0,5,0,9,10,0,3,11,0,4,2] [] Required := by
  refine priced 10002 [(156,p 0x366ad435692e520e290626394834518828c2),(625,p 0x366ad435692a520e29061e394834518828c2),(313,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step115523 : Forces 14 118 13 [1,7,0,5,0,9,10,0,3,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115524 : Forces 14 118 13 [1,7,12,5,0,9,10,0,3,0,11,4,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step115525 : Forces 14 118 13 [1,7,0,5,12,9,10,0,3,0,11,4,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step115526 : Forces 14 118 13 [1,7,0,5,0,9,10,12,3,0,11,4,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115527 : Forces 14 118 13 [1,7,0,5,0,9,10,0,3,12,11,4,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step69132 : Forces 14 118 12 [1,7,0,5,0,9,10,0,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step115523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115524⟩, True.intro⟩, step115525⟩, True.intro⟩, True.intro⟩, step115526⟩, True.intro⟩, step115527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36449 : Forces 14 118 11 [1,7,0,5,0,9,10,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69128⟩, True.intro⟩, step69129⟩, True.intro⟩, True.intro⟩, step69130⟩, True.intro⟩, step69131⟩, step69132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69133 : Forces 14 118 12 [1,7,0,5,0,9,0,10,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step69134 : Forces 14 118 12 [1,7,11,5,0,9,0,10,3,0,0,4,2] [] Required := by
  refine priced 10000 [(500,p 0x36d9aa48d520a9473131ca40c51862883142),(333,p 0x6d72d4914a4131ce61a2948),(667,p 0x36a94a4931ce61a2948),(333,p 0x5ad6)] ?_
  decide +kernel

theorem step69135 : Forces 14 118 12 [1,7,0,5,11,9,0,10,3,0,0,4,2] [] Required := by
  refine priced 10000 [(154,p 0x36d9aa48d520a92730939441c834618830c2),(615,p 0x36d9aa48c520a92730939439c834518828c2),(308,p 0x6d529492639cc24418820c2),(154,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step115528 : Forces 14 118 13 [1,7,0,5,0,9,11,10,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step115529 : Forces 14 118 13 [1,7,12,5,0,9,11,10,3,0,0,4,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step115530 : Forces 14 118 13 [1,7,0,5,12,9,11,10,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step115531 : Forces 14 118 13 [1,7,0,5,0,9,11,10,3,12,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad2356826394834518828c2)] ?_
  decide +kernel

theorem step168952 : Forces 14 118 15 [1,7,0,5,0,9,11,10,3,0,12,4,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168953 : Forces 14 118 15 [1,7,14,5,0,9,11,10,3,0,12,4,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step168954 : Forces 14 118 15 [1,7,0,5,14,9,11,10,3,0,12,4,2] [] Required := by
  refine priced 10001 [(893,p 0xd9aa48b520528e34518828c2),(178,p 0x529424418820c2)] ?_
  decide +kernel

theorem step168955 : Forces 14 118 15 [1,7,0,5,0,9,11,10,3,14,12,4,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step151477 : Forces 14 118 14 [1,7,0,5,0,9,11,10,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step168952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168953⟩, True.intro⟩, step168954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115532 : Forces 14 118 13 [1,7,0,5,0,9,11,10,3,0,12,4,2] [] Required := by
  refine advance 7 9 ?_ step151477
  decide +kernel

theorem step69136 : Forces 14 118 12 [1,7,0,5,0,9,11,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115529⟩, True.intro⟩, step115530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115531⟩, step115532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69137 : Forces 14 118 12 [1,7,0,5,0,9,0,10,3,11,0,4,2] [] Required := by
  refine priced 10000 [(159,p 0x366ad435691ab41528e622394834518828c2),(555,p 0x366ad4356916b41524e622394834518828c2),(159,p 0x366ad4356916b41524e62231482c518828c2),(79,p 0xd96b51520e61a294824418820c2),(159,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step115533 : Forces 14 118 13 [1,7,0,5,0,9,0,10,3,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115534 : Forces 14 118 13 [1,7,12,5,0,9,0,10,3,0,11,4,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step115535 : Forces 14 118 13 [1,7,0,5,12,9,0,10,3,0,11,4,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step168956 : Forces 14 118 15 [1,7,0,5,0,9,12,10,3,0,11,4,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168957 : Forces 14 118 15 [1,7,14,5,0,9,12,10,3,0,11,4,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step168958 : Forces 14 118 15 [1,7,0,5,14,9,12,10,3,0,11,4,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520528e34618830c2),(416,p 0xd9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step168959 : Forces 14 118 15 [1,7,0,5,0,9,12,10,3,14,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151478 : Forces 14 118 14 [1,7,0,5,0,9,12,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step168956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168957⟩, True.intro⟩, step168958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115536 : Forces 14 118 13 [1,7,0,5,0,9,12,10,3,0,11,4,2] [] Required := by
  refine advance 7 9 ?_ step151478
  decide +kernel

theorem step115537 : Forces 14 118 13 [1,7,0,5,0,9,0,10,3,12,11,4,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step69138 : Forces 14 118 12 [1,7,0,5,0,9,0,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step115533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115534⟩, True.intro⟩, step115535⟩, True.intro⟩, step115536⟩, True.intro⟩, True.intro⟩, step115537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36450 : Forces 14 118 11 [1,7,0,5,0,9,0,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69134⟩, True.intro⟩, step69135⟩, True.intro⟩, step69136⟩, True.intro⟩, True.intro⟩, step69137⟩, step69138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36451 : Forces 14 118 11 [1,7,0,5,0,9,0,0,3,10,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x6cd5a86ad25d524e622394834518828c2),(167,p 0x6cd5a86ad25d524e61e314824418820c2)] ?_
  decide +kernel

theorem step69139 : Forces 14 118 12 [1,7,0,5,0,9,0,0,3,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step69140 : Forces 14 118 12 [1,7,11,5,0,9,0,0,3,0,10,4,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step69141 : Forces 14 118 12 [1,7,0,5,11,9,0,0,3,0,10,4,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step115538 : Forces 14 118 13 [1,7,0,5,0,9,11,0,3,0,10,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115539 : Forces 14 118 13 [1,7,12,5,0,9,11,0,3,0,10,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step115540 : Forces 14 118 13 [1,7,0,5,12,9,11,0,3,0,10,4,2] [] Required := by
  refine priced 9998 [(635,p 0x6cd524b9483894184a0a34518828c2),(317,p 0x6cd524a928389418420a34518828c2),(159,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151479 : Forces 14 118 14 [1,7,0,5,0,9,11,12,3,0,10,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151480 : Forces 14 118 14 [1,7,13,5,0,9,11,12,3,0,10,4,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step151481 : Forces 14 118 14 [1,7,0,5,13,9,11,12,3,0,10,4,2] [] Required := by
  refine priced 5002 [(345,p 0x1b35491aa40a51c528c3c618830c2),(86,p 0x2a529224418820c2)] ?_
  decide +kernel

theorem step151482 : Forces 14 118 14 [1,7,0,5,0,9,11,12,3,13,10,4,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step115541 : Forces 14 118 13 [1,7,0,5,0,9,11,12,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step151479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151480⟩, True.intro⟩, step151481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115542 : Forces 14 118 13 [1,7,0,5,0,9,11,0,3,12,10,4,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step69142 : Forces 14 118 12 [1,7,0,5,0,9,11,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step115538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115539⟩, True.intro⟩, step115540⟩, True.intro⟩, True.intro⟩, step115541⟩, True.intro⟩, step115542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69143 : Forces 14 118 12 [1,7,0,5,0,9,0,11,3,0,10,4,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step69144 : Forces 14 118 12 [1,7,0,5,0,9,0,0,3,11,10,4,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step36452 : Forces 14 118 11 [1,7,0,5,0,9,0,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step69139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69140⟩, True.intro⟩, step69141⟩, True.intro⟩, step69142⟩, step69143⟩, True.intro⟩, step69144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19322 : Forces 14 118 10 [1,7,0,5,0,9,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36447⟩, True.intro⟩, step36448⟩, True.intro⟩, step36449⟩, step36450⟩, True.intro⟩, step36451⟩, step36452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36453 : Forces 14 118 11 [1,7,0,5,0,0,9,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36454 : Forces 14 118 11 [1,7,10,5,0,0,9,0,3,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x6db35492a520e4cf1ca40c51862883142),(454,p 0x6db35492a4a0e44f18a40a51852882942),(1515,p 0xdaa52924c941c79a2948),(1061,p 0x318c)] ?_
  decide +kernel

theorem step36455 : Forces 14 118 11 [1,7,0,5,10,0,9,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(536,p 0x6db35492e520e4c9314398834518828c2),(178,p 0x6db35492e520e4c8314398834518828c2),(179,p 0x6db35492a520e4c8314398834518828c2),(178,p 0x36a94a49325071e318a24418820c2)] ?_
  decide +kernel

theorem step69145 : Forces 14 118 12 [1,7,0,5,0,10,9,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step69146 : Forces 14 118 12 [1,7,11,5,0,10,9,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step69147 : Forces 14 118 12 [1,7,0,5,11,10,9,0,3,0,0,4,2] [] Required := by
  refine priced 9993 [(169,p 0x36d9aa49b2d071483094144a083c718838c2),(339,p 0x1b6cd524b9483894184a0a34618830c2),(339,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step115543 : Forces 14 118 13 [1,7,0,5,0,10,9,11,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step115544 : Forces 14 118 13 [1,7,12,5,0,10,9,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step115545 : Forces 14 118 13 [1,7,0,5,12,10,9,11,3,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step115546 : Forces 14 118 13 [1,7,0,5,0,10,9,11,3,12,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad2356826394834518828c2)] ?_
  decide +kernel

theorem step151483 : Forces 14 118 14 [1,7,0,5,0,10,9,11,3,0,12,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151484 : Forces 14 118 14 [1,7,13,5,0,10,9,11,3,0,12,4,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step151485 : Forces 14 118 14 [1,7,0,5,13,10,9,11,3,0,12,4,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step151486 : Forces 14 118 14 [1,7,0,5,0,10,9,11,3,13,12,4,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115547 : Forces 14 118 13 [1,7,0,5,0,10,9,11,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step151483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151484⟩, True.intro⟩, step151485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69148 : Forces 14 118 12 [1,7,0,5,0,10,9,11,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115544⟩, True.intro⟩, step115545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115546⟩, step115547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69149 : Forces 14 118 12 [1,7,0,5,0,10,9,0,3,11,0,4,2] [] Required := by
  refine priced 10002 [(156,p 0x366ad435692e520e290626394834518828c2),(625,p 0x366ad435692a520e29061e394834518828c2),(313,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step115548 : Forces 14 118 13 [1,7,0,5,0,10,9,0,3,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115549 : Forces 14 118 13 [1,7,12,5,0,10,9,0,3,0,11,4,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step115550 : Forces 14 118 13 [1,7,0,5,12,10,9,0,3,0,11,4,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step115551 : Forces 14 118 13 [1,7,0,5,0,10,9,12,3,0,11,4,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115552 : Forces 14 118 13 [1,7,0,5,0,10,9,0,3,12,11,4,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step69150 : Forces 14 118 12 [1,7,0,5,0,10,9,0,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step115548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115549⟩, True.intro⟩, step115550⟩, True.intro⟩, True.intro⟩, step115551⟩, True.intro⟩, step115552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36456 : Forces 14 118 11 [1,7,0,5,0,10,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69146⟩, True.intro⟩, step69147⟩, True.intro⟩, True.intro⟩, step69148⟩, True.intro⟩, step69149⟩, step69150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69151 : Forces 14 118 12 [1,7,0,5,0,0,9,10,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step69152 : Forces 14 118 12 [1,7,11,5,0,0,9,10,3,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step69153 : Forces 14 118 12 [1,7,0,5,11,0,9,10,3,0,0,4,2] [] Required := by
  refine priced 10000 [(154,p 0x36d9aa48d520528e4c9314418834618830c2),(615,p 0x36d9aa48c520528e4c9314398834518828c2),(308,p 0x6d529491e318a24418820c2),(154,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step115553 : Forces 14 118 13 [1,7,0,5,0,11,9,10,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step115554 : Forces 14 118 13 [1,7,12,5,0,11,9,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step115555 : Forces 14 118 13 [1,7,0,5,12,11,9,10,3,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step115556 : Forces 14 118 13 [1,7,0,5,0,11,9,10,3,12,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad2356826394834518828c2)] ?_
  decide +kernel

theorem step168960 : Forces 14 118 15 [1,7,0,5,0,11,9,10,3,0,12,4,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168961 : Forces 14 118 15 [1,7,14,5,0,11,9,10,3,0,12,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step168962 : Forces 14 118 15 [1,7,0,5,14,11,9,10,3,0,12,4,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step168963 : Forces 14 118 15 [1,7,0,5,0,11,9,10,3,14,12,4,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step151487 : Forces 14 118 14 [1,7,0,5,0,11,9,10,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step168960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168961⟩, True.intro⟩, step168962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115557 : Forces 14 118 13 [1,7,0,5,0,11,9,10,3,0,12,4,2] [] Required := by
  refine advance 7 9 ?_ step151487
  decide +kernel

theorem step69154 : Forces 14 118 12 [1,7,0,5,0,11,9,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115554⟩, True.intro⟩, step115555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115556⟩, step115557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69155 : Forces 14 118 12 [1,7,0,5,0,0,9,10,3,11,0,4,2] [] Required := by
  refine priced 10000 [(159,p 0x1b356a1ab48d5a0aa2394834518828c2),(555,p 0x1b356a1ab48b5a09a2394834518828c2),(159,p 0x1b356a1ab48b5a09a231482c518828c2),(238,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step115558 : Forces 14 118 13 [1,7,0,5,0,0,9,10,3,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step115559 : Forces 14 118 13 [1,7,12,5,0,0,9,10,3,0,11,4,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step115560 : Forces 14 118 13 [1,7,0,5,12,0,9,10,3,0,11,4,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step168964 : Forces 14 118 15 [1,7,0,5,0,12,9,10,3,0,11,4,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168965 : Forces 14 118 15 [1,7,14,5,0,12,9,10,3,0,11,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step168966 : Forces 14 118 15 [1,7,0,5,14,12,9,10,3,0,11,4,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step168967 : Forces 14 118 15 [1,7,0,5,0,12,9,10,3,14,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151488 : Forces 14 118 14 [1,7,0,5,0,12,9,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step168964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168965⟩, True.intro⟩, step168966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115561 : Forces 14 118 13 [1,7,0,5,0,12,9,10,3,0,11,4,2] [] Required := by
  refine advance 7 9 ?_ step151488
  decide +kernel

theorem step115562 : Forces 14 118 13 [1,7,0,5,0,0,9,10,3,12,11,4,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step69156 : Forces 14 118 12 [1,7,0,5,0,0,9,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step115558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115559⟩, True.intro⟩, step115560⟩, step115561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36457 : Forces 14 118 11 [1,7,0,5,0,0,9,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69152⟩, True.intro⟩, step69153⟩, step69154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69155⟩, step69156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36458 : Forces 14 118 11 [1,7,0,5,0,0,9,0,3,10,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41caa2394834518828c2),(527,p 0x6cd5a86ad254a41c99e31482c518828c2)] ?_
  decide +kernel

theorem step69157 : Forces 14 118 12 [1,7,0,5,0,0,9,0,3,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step69158 : Forces 14 118 12 [1,7,11,5,0,0,9,0,3,0,10,4,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step69159 : Forces 14 118 12 [1,7,0,5,11,0,9,0,3,0,10,4,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step115563 : Forces 14 118 13 [1,7,0,5,0,11,9,0,3,0,10,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115564 : Forces 14 118 13 [1,7,12,5,0,11,9,0,3,0,10,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step115565 : Forces 14 118 13 [1,7,0,5,12,11,9,0,3,0,10,4,2] [] Required := by
  refine priced 10002 [(658,p 0x6cd524b9483894184a0a34518828c2),(263,p 0x6cd524a928389418420a34518828c2),(132,p 0x2e52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step151489 : Forces 14 118 14 [1,7,0,5,0,11,9,12,3,0,10,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151490 : Forces 14 118 14 [1,7,13,5,0,11,9,12,3,0,10,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step151491 : Forces 14 118 14 [1,7,0,5,13,11,9,12,3,0,10,4,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step151492 : Forces 14 118 14 [1,7,0,5,0,11,9,12,3,13,10,4,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step115566 : Forces 14 118 13 [1,7,0,5,0,11,9,12,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step151489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151490⟩, True.intro⟩, step151491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115567 : Forces 14 118 13 [1,7,0,5,0,11,9,0,3,12,10,4,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step69160 : Forces 14 118 12 [1,7,0,5,0,11,9,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step115563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115564⟩, True.intro⟩, step115565⟩, True.intro⟩, True.intro⟩, step115566⟩, True.intro⟩, step115567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69161 : Forces 14 118 12 [1,7,0,5,0,0,9,11,3,0,10,4,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step69162 : Forces 14 118 12 [1,7,0,5,0,0,9,0,3,11,10,4,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step36459 : Forces 14 118 11 [1,7,0,5,0,0,9,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step69157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69158⟩, True.intro⟩, step69159⟩, step69160⟩, True.intro⟩, step69161⟩, True.intro⟩, step69162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19323 : Forces 14 118 10 [1,7,0,5,0,0,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36454⟩, True.intro⟩, step36455⟩, step36456⟩, True.intro⟩, step36457⟩, True.intro⟩, step36458⟩, step36459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36460 : Forces 14 118 11 [1,7,0,5,0,0,0,9,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step36461 : Forces 14 118 11 [1,7,10,5,0,0,0,9,3,0,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0x6d529492269a2948)] ?_
  decide +kernel

theorem step36462 : Forces 14 118 11 [1,7,0,5,10,0,0,9,3,0,0,4,2] [] Required := by
  refine priced 10004 [(435,p 0x6db354916a4154c9314398834518828c2),(435,p 0x6db354916a4154c8314398834518828c2),(217,p 0x36a94a4933c6314318824418820c2)] ?_
  decide +kernel

theorem step69163 : Forces 14 118 12 [1,7,0,5,0,10,0,9,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step69164 : Forces 14 118 12 [1,7,11,5,0,10,0,9,3,0,0,4,2] [] Required := by
  refine priced 10000 [(500,p 0x36d9aa48d520a9473131ca40c51862883142),(333,p 0x6d72d4914a4131ce61a2948),(667,p 0x36a94a4931ce61a2948),(333,p 0x5ad6)] ?_
  decide +kernel

theorem step69165 : Forces 14 118 12 [1,7,0,5,11,10,0,9,3,0,0,4,2] [] Required := by
  refine priced 10000 [(154,p 0x36d9aa48d520a92730939441c834618830c2),(615,p 0x36d9aa48c520a92730939439c834518828c2),(308,p 0x6d529492639cc24418820c2),(154,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step151493 : Forces 14 118 14 [1,7,0,5,0,10,11,9,3,0,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step151494 : Forces 14 118 14 [1,7,13,5,0,10,11,9,3,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step151495 : Forces 14 118 14 [1,7,0,5,13,10,11,9,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step151496 : Forces 14 118 14 [1,7,0,5,0,10,11,9,3,13,0,4,2] [] Required := by
  refine priced 125 [(10,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x6cd5a86ad22d681e31482c418820c2),(3,p 0x365ad42d691a294824418820c2)] ?_
  decide +kernel

theorem step168968 : Forces 14 118 15 [1,7,0,5,0,10,11,9,3,0,13,4,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168969 : Forces 14 118 15 [1,7,14,5,0,10,11,9,3,0,13,4,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step168970 : Forces 14 118 15 [1,7,0,5,14,10,11,9,3,0,13,4,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step168971 : Forces 14 118 15 [1,7,0,5,0,10,11,9,3,14,13,4,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step151497 : Forces 14 118 14 [1,7,0,5,0,10,11,9,3,0,13,4,2] [] Required := by
  refine splitGap ?_ step168968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168969⟩, True.intro⟩, step168970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115568 : Forces 14 118 13 [1,7,0,5,0,10,11,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step151493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151494⟩, True.intro⟩, step151495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151496⟩, step151497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69166 : Forces 14 118 12 [1,7,0,5,0,10,11,9,3,0,0,4,2] [] Required := by
  refine advance 7 9 ?_ step115568
  decide +kernel

theorem step69167 : Forces 14 118 12 [1,7,0,5,0,10,0,9,3,11,0,4,2] [] Required := by
  refine priced 10000 [(159,p 0x366ad435691ab41528e622394834518828c2),(555,p 0x366ad4356916b41524e622394834518828c2),(159,p 0x366ad4356916b41524e62231482c518828c2),(79,p 0xd96b51520e61a294824418820c2),(159,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step151498 : Forces 14 118 14 [1,7,0,5,0,10,0,9,3,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151499 : Forces 14 118 14 [1,7,13,5,0,10,0,9,3,0,11,4,2] [] Required := by
  refine priced 10000 [(588,p 0xd9aa48d520a92730f1ca40c51852882942),(588,p 0xa94a4931ce61a3148),(589,p 0xa94a4931ce61a2948)] ?_
  decide +kernel

theorem step151500 : Forces 14 118 14 [1,7,0,5,13,10,0,9,3,0,11,4,2] [] Required := by
  refine priced 9997 [(714,p 0xd9aa48d520a94730939441c834618830c2),(715,p 0x739c18c6)] ?_
  decide +kernel

theorem step168972 : Forces 14 118 15 [1,7,0,5,0,10,13,9,3,0,11,4,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168973 : Forces 14 118 15 [1,7,14,5,0,10,13,9,3,0,11,4,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step168974 : Forces 14 118 15 [1,7,0,5,14,10,13,9,3,0,11,4,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520528e34618830c2),(416,p 0xd9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step168975 : Forces 14 118 15 [1,7,0,5,0,10,13,9,3,14,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151501 : Forces 14 118 14 [1,7,0,5,0,10,13,9,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step168972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168973⟩, True.intro⟩, step168974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151502 : Forces 14 118 14 [1,7,0,5,0,10,0,9,3,13,11,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step115569 : Forces 14 118 13 [1,7,0,5,0,10,0,9,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step151498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151499⟩, True.intro⟩, step151500⟩, True.intro⟩, step151501⟩, True.intro⟩, True.intro⟩, step151502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69168 : Forces 14 118 12 [1,7,0,5,0,10,0,9,3,0,11,4,2] [] Required := by
  refine advance 7 9 ?_ step115569
  decide +kernel

theorem step36463 : Forces 14 118 11 [1,7,0,5,0,10,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69164⟩, True.intro⟩, step69165⟩, True.intro⟩, step69166⟩, True.intro⟩, True.intro⟩, step69167⟩, step69168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69169 : Forces 14 118 12 [1,7,0,5,0,0,10,9,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step69170 : Forces 14 118 12 [1,7,11,5,0,0,10,9,3,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step69171 : Forces 14 118 12 [1,7,0,5,11,0,10,9,3,0,0,4,2] [] Required := by
  refine priced 10000 [(154,p 0x36d9aa48d520528e4c9314418834618830c2),(615,p 0x36d9aa48c520528e4c9314398834518828c2),(308,p 0x6d529491e318a24418820c2),(154,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step151503 : Forces 14 118 14 [1,7,0,5,0,11,10,9,3,0,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step151504 : Forces 14 118 14 [1,7,13,5,0,11,10,9,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step151505 : Forces 14 118 14 [1,7,0,5,13,11,10,9,3,0,0,4,2] [] Required := by
  refine priced 5002 [(345,p 0x6db35491aa40a51c528c3c618830c2),(86,p 0xdaa529224418820c2)] ?_
  decide +kernel

theorem step151506 : Forces 14 118 14 [1,7,0,5,0,11,10,9,3,13,0,4,2] [] Required := by
  refine priced 125 [(10,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x6cd5a86ad22d681e31482c418820c2),(3,p 0x365ad42d691a294824418820c2)] ?_
  decide +kernel

theorem step151507 : Forces 14 118 14 [1,7,0,5,0,11,10,9,3,0,13,4,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step115570 : Forces 14 118 13 [1,7,0,5,0,11,10,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step151503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151504⟩, True.intro⟩, step151505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151506⟩, step151507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69172 : Forces 14 118 12 [1,7,0,5,0,11,10,9,3,0,0,4,2] [] Required := by
  refine advance 7 9 ?_ step115570
  decide +kernel

theorem step69173 : Forces 14 118 12 [1,7,0,5,0,0,10,9,3,11,0,4,2] [] Required := by
  refine priced 10000 [(159,p 0x1b356a1ab48d5a0aa2394834518828c2),(555,p 0x1b356a1ab48b5a09a2394834518828c2),(159,p 0x1b356a1ab48b5a09a231482c518828c2),(238,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step69174 : Forces 14 118 12 [1,7,0,5,0,0,10,9,3,0,11,4,2] [] Required := by
  refine priced 9999 [(625,p 0x1b35491aa40a51c9a6414834518828c2),(937,p 0x54a524796294824318818c2),(625,p 0x318c)] ?_
  decide +kernel

theorem step36464 : Forces 14 118 11 [1,7,0,5,0,0,10,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69170⟩, True.intro⟩, step69171⟩, step69172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69173⟩, step69174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36465 : Forces 14 118 11 [1,7,0,5,0,0,0,9,3,10,0,4,2] [] Required := by
  refine priced 10001 [(523,p 0x6cd5a86ad235682eaa6414834618830c2),(163,p 0x6cd5a86ad235682a99a31482c518828c2),(115,p 0x1b2d6a2689a294824418820c2),(147,p 0x356b2689a294824418820c2),(114,p 0x356b22696294824418820c2)] ?_
  decide +kernel

theorem step36466 : Forces 14 118 11 [1,7,0,5,0,0,0,9,3,0,10,4,2] [] Required := by
  refine priced 10003 [(455,p 0x366a9235482a9a6394834518828c2),(454,p 0x366a9229482699a31482c418820c2),(2273,p 0xf34529418c6)] ?_
  decide +kernel

theorem step19324 : Forces 14 118 10 [1,7,0,5,0,0,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36461⟩, True.intro⟩, step36462⟩, step36463⟩, step36464⟩, True.intro⟩, True.intro⟩, step36465⟩, step36466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19325 : Forces 14 118 10 [1,7,0,5,0,0,0,0,3,9,0,4,2] [] Required := by
  refine priced 10001 [(333,p 0xd9ab50d5a4baaaa2394834518828c2),(334,p 0xd9ab50d5a4baa9a2394834518828c2),(333,p 0xd9ab50d5a4baa99e31482c518828c2)] ?_
  decide +kernel

theorem step19326 : Forces 14 118 10 [1,7,0,5,0,0,0,0,3,0,9,4,2] [] Required := by
  refine priced 10000 [(556,p 0x6cd524aa699e39482c518828c2),(555,p 0x6cd524aa699e39482c418820c2),(1111,p 0x4cf34529418c6)] ?_
  decide +kernel

theorem step10137 : Forces 14 118 9 [1,7,0,5,0,0,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step19319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19320⟩, True.intro⟩, step19321⟩, step19322⟩, step19323⟩, step19324⟩, True.intro⟩, step19325⟩, step19326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4321 : Forces 14 118 8 [1,7,0,5,0,0,0,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step10137
  decide +kernel

theorem step4322 : Forces 14 118 8 [1,0,7,5,0,0,0,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(592,p 0x1b6cd524baa9a2394818a3162882),(66,p 0x1b6cd524aa699e394818a3162882),(131,p 0x1b6cd524aa699e314814a3122082),(66,p 0x1b6cc524aa699e314814a3122082),(263,p 0x1b54a5249a679a314814a3122082),(264,p 0x36a94a4934cf14a5122082),(65,p 0x36a94a4933cd14a5122082)] ?_
  decide +kernel

theorem step4323 : Forces 14 118 8 [1,0,0,5,7,0,0,0,3,0,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0x1b6cd524baa99062873106962882),(217,p 0x3652944d13c631438e1882)] ?_
  decide +kernel

end Pure14L118
