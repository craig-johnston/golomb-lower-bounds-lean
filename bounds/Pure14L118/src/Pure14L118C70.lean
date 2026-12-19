import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12996 : Forces 14 118 10 [1,3,0,0,0,0,0,8,6,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step12997 : Forces 14 118 10 [1,3,9,0,0,0,0,8,6,0,0,2,5] [] Required := by
  refine priced 9998 [(294,p 0xdb66a9235482aaa688c41862083102),(294,p 0xdb66a9235482a9a668c41862083102),(294,p 0xdae529229482689a58841842082102),(883,p 0x19294a226962108)] ?_
  decide +kernel

theorem step24372 : Forces 14 118 11 [1,3,0,9,0,0,0,8,6,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step24373 : Forces 14 118 11 [1,3,10,9,0,0,0,8,6,0,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step24374 : Forces 14 118 11 [1,3,0,9,10,0,0,8,6,0,0,2,5] [] Required := by
  refine priced 9997 [(208,p 0x6db35491aa4154c9314418834618830c2),(625,p 0x6db354916a4154c8314398834518828c2),(417,p 0x6ca52889a318a1c318818c2)] ?_
  decide +kernel

theorem step45158 : Forces 14 118 12 [1,3,0,9,0,10,0,8,6,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45159 : Forces 14 118 12 [1,3,11,9,0,10,0,8,6,0,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step45160 : Forces 14 118 12 [1,3,0,9,11,10,0,8,6,0,0,2,5] [] Required := by
  refine priced 5002 [(230,p 0x36d9aa48d520a94730939441c834618830c2),(115,p 0x36d9aa48d520a92730839439c834618830c2),(287,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83722 : Forces 14 118 13 [1,3,0,9,0,10,11,8,6,0,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83723 : Forces 14 118 13 [1,3,12,9,0,10,11,8,6,0,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step83724 : Forces 14 118 13 [1,3,0,9,12,10,11,8,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step83725 : Forces 14 118 13 [1,3,0,9,0,10,11,8,6,12,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step83726 : Forces 14 118 13 [1,3,0,9,0,10,11,8,6,0,12,2,5] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step45161 : Forces 14 118 12 [1,3,0,9,0,10,11,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step83722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83723⟩, True.intro⟩, step83724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83725⟩, step83726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45162 : Forces 14 118 12 [1,3,0,9,0,10,0,8,6,11,0,2,5] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step45163 : Forces 14 118 12 [1,3,0,9,0,10,0,8,6,0,11,2,5] [] Required := by
  refine priced 10000 [(263,p 0x1b354918a41524e622394834518828c2),(526,p 0x1b354918a41524e62239482c518828c2),(264,p 0xa94a4931ce61a294824418820c2),(1052,p 0xe738529418c6)] ?_
  decide +kernel

theorem step24375 : Forces 14 118 11 [1,3,0,9,0,10,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step45158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45159⟩, True.intro⟩, step45160⟩, True.intro⟩, step45161⟩, True.intro⟩, True.intro⟩, step45162⟩, step45163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24376 : Forces 14 118 11 [1,3,0,9,0,0,10,8,6,0,0,2,5] [] Required := by
  refine priced 10000 [(714,p 0x6db354918a40a51c9a639482c518828c2),(357,p 0x1b54a52479a294824418820c2),(358,p 0x1b54a52479a294824318818c2)] ?_
  decide +kernel

theorem step24377 : Forces 14 118 11 [1,3,0,9,0,0,0,8,6,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d682a9a2394834518828c2),(1,p 0x1b356a2689e314824418820c2)] ?_
  decide +kernel

theorem step24378 : Forces 14 118 11 [1,3,0,9,0,0,0,8,6,0,10,2,5] [] Required := by
  refine priced 10000 [(278,p 0x366a9231482a9a239482c518828c2),(833,p 0x36629229482699e31482c518828c2),(556,p 0x79a294a),(833,p 0x1e318c)] ?_
  decide +kernel

theorem step12998 : Forces 14 118 10 [1,3,0,9,0,0,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step24372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24373⟩, True.intro⟩, step24374⟩, step24375⟩, step24376⟩, True.intro⟩, True.intro⟩, step24377⟩, step24378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12999 : Forces 14 118 10 [1,3,0,0,9,0,0,8,6,0,0,2,5] [] Required := by
  refine priced 10002 [(216,p 0xdb66a9235482a992629134618830c2),(541,p 0xdb66a9231482a992628f34518828c2),(108,p 0x6d529492678c628b24318818c2),(54,p 0x1b294a2278c628b24318818c2),(54,p 0x1b294a2268c628b24318818c2),(54,p 0x1b294a2268c62891c318818c2),(324,p 0x64a52888c63091c318818c2)] ?_
  decide +kernel

theorem step24379 : Forces 14 118 11 [1,3,0,0,0,9,0,8,6,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step24380 : Forces 14 118 11 [1,3,10,0,0,9,0,8,6,0,0,2,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step45164 : Forces 14 118 12 [1,3,0,10,0,9,0,8,6,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45165 : Forces 14 118 12 [1,3,11,10,0,9,0,8,6,0,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step45166 : Forces 14 118 12 [1,3,0,10,11,9,0,8,6,0,0,2,5] [] Required := by
  refine priced 5002 [(230,p 0x36d9aa48d520a94730939441c834618830c2),(115,p 0x36d9aa48d520a92730839439c834618830c2),(287,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step45167 : Forces 14 118 12 [1,3,0,10,0,9,11,8,6,0,0,2,5] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48d520528e294626414834618830c2),(334,p 0xdb6529229481e314824418820c2),(666,p 0xdb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step45168 : Forces 14 118 12 [1,3,0,10,0,9,0,8,6,11,0,2,5] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83727 : Forces 14 118 13 [1,3,0,10,0,9,0,8,6,0,11,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83728 : Forces 14 118 13 [1,3,12,10,0,9,0,8,6,0,11,2,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step83729 : Forces 14 118 13 [1,3,0,10,12,9,0,8,6,0,11,2,5] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83730 : Forces 14 118 13 [1,3,0,10,0,9,12,8,6,0,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x36629229481e314824418820c2),(1,p 0xa528314a1c318818c2),(2,p 0x294a)] ?_
  decide +kernel

theorem step83731 : Forces 14 118 13 [1,3,0,10,0,9,0,8,6,12,11,2,5] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step45169 : Forces 14 118 12 [1,3,0,10,0,9,0,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step83727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83728⟩, True.intro⟩, step83729⟩, True.intro⟩, step83730⟩, True.intro⟩, True.intro⟩, step83731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24381 : Forces 14 118 11 [1,3,0,10,0,9,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step45164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45165⟩, True.intro⟩, step45166⟩, True.intro⟩, step45167⟩, True.intro⟩, True.intro⟩, step45168⟩, step45169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24382 : Forces 14 118 11 [1,3,0,0,10,9,0,8,6,0,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612728f34618830c2),(666,p 0x6ca52888e730b1c318818c2)] ?_
  decide +kernel

theorem step24383 : Forces 14 118 11 [1,3,0,0,0,9,10,8,6,0,0,2,5] [] Required := by
  refine priced 10003 [(278,p 0x6db35491aa40b51c528c4d134618830c2),(185,p 0x1b6cc52452903cd24418820c2),(648,p 0x1b64a52452903cd24418820c2),(556,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step24384 : Forces 14 118 11 [1,3,0,0,0,9,0,8,6,10,0,2,5] [] Required := by
  refine priced 10000 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(263,p 0x366ad431692649cc3cd24418820c2),(264,p 0x1b356a2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step24385 : Forces 14 118 11 [1,3,0,0,0,9,0,8,6,0,10,2,5] [] Required := by
  refine priced 10004 [(414,p 0x366a9235482a49cc4cf34618830c2),(552,p 0x36629229482649cc3cd24418820c2),(137,p 0x294a2239cc3491c318818c2),(69,p 0xa52839ce2c91c318818c2),(1104,p 0x739c59218c6)] ?_
  decide +kernel

theorem step13000 : Forces 14 118 10 [1,3,0,0,0,9,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step24379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24380⟩, step24381⟩, step24382⟩, True.intro⟩, step24383⟩, True.intro⟩, True.intro⟩, step24384⟩, step24385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13001 : Forces 14 118 10 [1,3,0,0,0,0,9,8,6,0,0,2,5] [] Required := by
  refine priced 9998 [(513,p 0xdb66a92314814a39344f2c518828c2),(256,p 0xdb66292294814a39344f2c518828c2),(769,p 0x36a94a49134b24318818c2)] ?_
  decide +kernel

theorem step13002 : Forces 14 118 10 [1,3,0,0,0,0,0,8,6,9,0,2,5] [] Required := by
  refine priced 10005 [(385,p 0xd9ab50d5a462d055544f34518828c2),(192,p 0xd9ab50d5a45ad055344f34518828c2),(385,p 0xd9ab50d5a45ad055344d2c518828c2),(192,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step13003 : Forces 14 118 10 [1,3,0,0,0,0,0,8,6,0,9,2,5] [] Required := by
  refine priced 10003 [(351,p 0x6cd5246a905534cf2c518828c2),(351,p 0x6cd52462905533cd2c518828c2),(1228,p 0x52943cd2c91c318818c2),(2105,p 0x1e6962108)] ?_
  decide +kernel

theorem step6137 : Forces 14 118 9 [1,3,0,0,0,0,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step12996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12997⟩, step12998⟩, step12999⟩, step13000⟩, step13001⟩, True.intro⟩, True.intro⟩, step13002⟩, step13003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6138 : Forces 14 118 9 [1,3,0,0,0,0,0,0,6,8,0,2,5] [] Required := by
  refine priced 10001 [(135,p 0x1b356a1ab49955544f34518828c2),(676,p 0x1b356a1ab49755344f34518828c2),(135,p 0x1b356a1ab4975533cd2c418820c2),(135,p 0x1ab59344f3491c318818c2)] ?_
  decide +kernel

theorem step6139 : Forces 14 118 9 [1,3,0,0,0,0,0,0,6,0,8,2,5] [] Required := by
  refine priced 9999 [(294,p 0xd9aa4995534cf34518828c2),(441,p 0xd9aa4954d33cd2c518828c2),(294,p 0xd98a4934d13cd24418820c2),(442,p 0x14a51344f3491c318818c2),(588,p 0x89e6962108)] ?_
  decide +kernel

end Pure14L118
