import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39500 : Forces 14 118 11 [1,7,9,0,0,0,4,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step39501 : Forces 14 118 11 [1,7,9,10,0,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step75473 : Forces 14 118 12 [1,7,9,0,10,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75474 : Forces 14 118 12 [1,7,9,11,10,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4c83143988),(1,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step123156 : Forces 14 118 13 [1,7,9,0,10,11,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step123157 : Forces 14 118 13 [1,7,9,12,10,11,4,0,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step123158 : Forces 14 118 13 [1,7,9,0,10,11,4,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step155806 : Forces 14 118 14 [1,7,9,0,10,11,4,0,6,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155807 : Forces 14 118 14 [1,7,9,13,10,11,4,0,6,12,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xd9ab50d5a4a94838a418420a),(312,p 0x6cd5a86ad254a41c4a0c),(625,p 0x6cd5a85ad254941c4a0c)] ?_
  decide +kernel

theorem step155808 : Forces 14 118 14 [1,7,9,0,10,11,4,13,6,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step155809 : Forces 14 118 14 [1,7,9,0,10,11,4,0,6,12,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step123159 : Forces 14 118 13 [1,7,9,0,10,11,4,0,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step155806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155808⟩, True.intro⟩, True.intro⟩, step155809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123160 : Forces 14 118 13 [1,7,9,0,10,11,4,0,6,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75475 : Forces 14 118 12 [1,7,9,0,10,11,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123158⟩, True.intro⟩, step123159⟩, step123160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75476 : Forces 14 118 12 [1,7,9,0,10,0,4,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step75477 : Forces 14 118 12 [1,7,9,0,10,0,4,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step75478 : Forces 14 118 12 [1,7,9,0,10,0,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39502 : Forces 14 118 11 [1,7,9,0,10,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75474⟩, True.intro⟩, step75475⟩, True.intro⟩, step75476⟩, True.intro⟩, step75477⟩, step75478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75479 : Forces 14 118 12 [1,7,9,0,0,10,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step123161 : Forces 14 118 13 [1,7,9,11,0,10,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step123162 : Forces 14 118 13 [1,7,9,11,12,10,4,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b6cd524a9483894184a0a),(476,p 0x1b6cd524a928389418420a),(477,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step123163 : Forces 14 118 13 [1,7,9,11,0,10,4,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step123164 : Forces 14 118 13 [1,7,9,11,0,10,4,0,6,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step123165 : Forces 14 118 13 [1,7,9,11,0,10,4,0,6,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75480 : Forces 14 118 12 [1,7,9,11,0,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123162⟩, True.intro⟩, True.intro⟩, step123163⟩, True.intro⟩, step123164⟩, step123165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123166 : Forces 14 118 13 [1,7,9,0,11,10,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step123167 : Forces 14 118 13 [1,7,9,12,11,10,4,0,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step123168 : Forces 14 118 13 [1,7,9,0,11,10,4,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step155810 : Forces 14 118 14 [1,7,9,0,11,10,4,0,6,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155811 : Forces 14 118 14 [1,7,9,13,11,10,4,0,6,12,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xd9ab50d5a4a94838a418420a),(312,p 0x6cd5a86ad254a41c4a0c),(625,p 0x6cd5a85ad254941c4a0c)] ?_
  decide +kernel

theorem step155812 : Forces 14 118 14 [1,7,9,0,11,10,4,13,6,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step155813 : Forces 14 118 14 [1,7,9,0,11,10,4,0,6,12,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step123169 : Forces 14 118 13 [1,7,9,0,11,10,4,0,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step155810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155812⟩, True.intro⟩, True.intro⟩, step155813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123170 : Forces 14 118 13 [1,7,9,0,11,10,4,0,6,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75481 : Forces 14 118 12 [1,7,9,0,11,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123168⟩, True.intro⟩, step123169⟩, step123170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75482 : Forces 14 118 12 [1,7,9,0,0,10,4,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step75483 : Forces 14 118 12 [1,7,9,0,0,10,4,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step75484 : Forces 14 118 12 [1,7,9,0,0,10,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39503 : Forces 14 118 11 [1,7,9,0,0,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75480⟩, step75481⟩, True.intro⟩, True.intro⟩, step75482⟩, True.intro⟩, step75483⟩, step75484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39504 : Forces 14 118 11 [1,7,9,0,0,0,4,10,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step39505 : Forces 14 118 11 [1,7,9,0,0,0,4,0,6,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step75485 : Forces 14 118 12 [1,7,9,0,0,0,4,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a278c41852082902),(2,p 0x36529254941c89e68841842082102),(2,p 0x52944c841c79a2108)] ?_
  decide +kernel

theorem step75486 : Forces 14 118 12 [1,7,9,11,0,0,4,0,6,0,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x3252924c941c79e2948)] ?_
  decide +kernel

theorem step123171 : Forces 14 118 13 [1,7,9,0,11,0,4,0,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step123172 : Forces 14 118 13 [1,7,9,12,11,0,4,0,6,0,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xd94a49325071e398a),(1666,p 0x529444841c398c)] ?_
  decide +kernel

theorem step123173 : Forces 14 118 13 [1,7,9,0,11,12,4,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step123174 : Forces 14 118 13 [1,7,9,0,11,0,4,12,6,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step123175 : Forces 14 118 13 [1,7,9,0,11,0,4,0,6,12,10,3,2] [] Required := by
  refine priced 5001 [(278,p 0x2a4a0e44731468a41852082902),(833,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step75487 : Forces 14 118 12 [1,7,9,0,11,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step123171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123172⟩, True.intro⟩, step123173⟩, True.intro⟩, step123174⟩, True.intro⟩, step123175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75488 : Forces 14 118 12 [1,7,9,0,0,11,4,0,6,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step75489 : Forces 14 118 12 [1,7,9,0,0,0,4,11,6,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75490 : Forces 14 118 12 [1,7,9,0,0,0,4,0,6,11,10,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step39506 : Forces 14 118 11 [1,7,9,0,0,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step75485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75486⟩, step75487⟩, step75488⟩, True.intro⟩, step75489⟩, True.intro⟩, step75490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21244 : Forces 14 118 10 [1,7,9,0,0,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step39500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39501⟩, step39502⟩, step39503⟩, True.intro⟩, step39504⟩, True.intro⟩, step39505⟩, step39506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39507 : Forces 14 118 11 [1,7,0,9,0,0,4,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step39508 : Forces 14 118 11 [1,7,10,9,0,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step75491 : Forces 14 118 12 [1,7,0,9,10,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step75492 : Forces 14 118 12 [1,7,11,9,10,0,4,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step75493 : Forces 14 118 12 [1,7,0,9,10,11,4,0,6,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step75494 : Forces 14 118 12 [1,7,0,9,10,0,4,11,6,0,0,3,2] [] Required := by
  refine priced 10002 [(161,p 0x36d9aa48a520528e4c931441882c518828c2),(807,p 0x36d9aa48a520528e4c831439882c518828c2),(322,p 0x1b294a1e318a24318818c2)] ?_
  decide +kernel

theorem step75495 : Forces 14 118 12 [1,7,0,9,10,0,4,0,6,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step123176 : Forces 14 118 13 [1,7,0,9,10,0,4,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123177 : Forces 14 118 13 [1,7,12,9,10,0,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step123178 : Forces 14 118 13 [1,7,0,9,10,12,4,0,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step123179 : Forces 14 118 13 [1,7,0,9,10,0,4,12,6,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123180 : Forces 14 118 13 [1,7,0,9,10,0,4,0,6,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step75496 : Forces 14 118 12 [1,7,0,9,10,0,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step123176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123177⟩, True.intro⟩, True.intro⟩, step123178⟩, True.intro⟩, step123179⟩, True.intro⟩, step123180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39509 : Forces 14 118 11 [1,7,0,9,10,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75492⟩, True.intro⟩, True.intro⟩, step75493⟩, True.intro⟩, step75494⟩, True.intro⟩, step75495⟩, step75496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75497 : Forces 14 118 12 [1,7,0,9,0,10,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step123181 : Forces 14 118 13 [1,7,11,9,0,10,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step123182 : Forces 14 118 13 [1,7,11,9,12,10,4,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b6cd524a9483894184a0a),(476,p 0x1b6cd524a928389418420a),(477,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step123183 : Forces 14 118 13 [1,7,11,9,0,10,4,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step123184 : Forces 14 118 13 [1,7,11,9,0,10,4,0,6,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step155814 : Forces 14 118 14 [1,7,11,9,0,10,4,0,6,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step155815 : Forces 14 118 14 [1,7,11,9,13,10,4,0,6,0,12,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step155816 : Forces 14 118 14 [1,7,11,9,0,10,4,13,6,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step155817 : Forces 14 118 14 [1,7,11,9,0,10,4,0,6,13,12,3,2] [] Required := by
  refine collision 0 4 9 12 28 ?_
  decide +kernel

theorem step123185 : Forces 14 118 13 [1,7,11,9,0,10,4,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step155814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155815⟩, True.intro⟩, True.intro⟩, step155816⟩, True.intro⟩, step155817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75498 : Forces 14 118 12 [1,7,11,9,0,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123182⟩, True.intro⟩, True.intro⟩, step123183⟩, True.intro⟩, step123184⟩, step123185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75499 : Forces 14 118 12 [1,7,0,9,11,10,4,0,6,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step75500 : Forces 14 118 12 [1,7,0,9,0,10,4,11,6,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step75501 : Forces 14 118 12 [1,7,0,9,0,10,4,0,6,11,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e25062239483c518828c2),(833,p 0x366ad435692a520e25062239482c418820c2)] ?_
  decide +kernel

theorem step75502 : Forces 14 118 12 [1,7,0,9,0,10,4,0,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39510 : Forces 14 118 11 [1,7,0,9,0,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75498⟩, True.intro⟩, step75499⟩, True.intro⟩, True.intro⟩, step75500⟩, True.intro⟩, step75501⟩, step75502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75503 : Forces 14 118 12 [1,7,0,9,0,0,4,10,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step75504 : Forces 14 118 12 [1,7,11,9,0,0,4,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step75505 : Forces 14 118 12 [1,7,0,9,11,0,4,10,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step75506 : Forces 14 118 12 [1,7,0,9,0,11,4,10,6,0,0,3,2] [] Required := by
  refine priced 9999 [(95,p 0x36d9aa48d5206a8e294626494844718838c2),(667,p 0x1b6cd524529029472239482c418820c2),(190,p 0x6d529491e294824418820c2),(667,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step75507 : Forces 14 118 12 [1,7,0,9,0,0,4,10,6,11,0,3,2] [] Required := by
  refine priced 9997 [(263,p 0x366ad435691ab40d59caa641483c518828c2),(395,p 0xd9ab50c5a49a239482c518828c2),(131,p 0xd9ab50b5a49a239482c418820c2),(264,p 0xd5ac896294824318818c2),(394,p 0xd5ac796294824318818c2)] ?_
  decide +kernel

theorem step75508 : Forces 14 118 12 [1,7,0,9,0,0,4,10,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step39511 : Forces 14 118 11 [1,7,0,9,0,0,4,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75504⟩, True.intro⟩, step75505⟩, step75506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75507⟩, step75508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39512 : Forces 14 118 11 [1,7,0,9,0,0,4,0,6,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step75509 : Forces 14 118 12 [1,7,0,9,0,0,4,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step75510 : Forces 14 118 12 [1,7,11,9,0,0,4,0,6,0,10,3,2] [] Required := by
  refine priced 10002 [(667,p 0x1b35492a4a0e4cf1ca40a51852882942),(1333,p 0x2e52924c941c79a2948)] ?_
  decide +kernel

theorem step123186 : Forces 14 118 13 [1,7,0,9,11,0,4,0,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123187 : Forces 14 118 13 [1,7,12,9,11,0,4,0,6,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step171346 : Forces 14 118 15 [1,7,0,9,11,12,4,0,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171347 : Forces 14 118 15 [1,7,14,9,11,12,4,0,6,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step171348 : Forces 14 118 15 [1,7,0,9,11,12,4,14,6,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step171349 : Forces 14 118 15 [1,7,0,9,11,12,4,0,6,14,10,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step155818 : Forces 14 118 14 [1,7,0,9,11,12,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step171346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171348⟩, True.intro⟩, step171349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123188 : Forces 14 118 13 [1,7,0,9,11,12,4,0,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155818
  decide +kernel

theorem step171350 : Forces 14 118 15 [1,7,0,9,11,0,4,12,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step171351 : Forces 14 118 15 [1,7,14,9,11,0,4,12,6,0,10,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step171352 : Forces 14 118 15 [1,7,0,9,11,14,4,12,6,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step171353 : Forces 14 118 15 [1,7,0,9,11,0,4,12,6,14,10,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step155819 : Forces 14 118 14 [1,7,0,9,11,0,4,12,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step171350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171351⟩, True.intro⟩, True.intro⟩, step171352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123189 : Forces 14 118 13 [1,7,0,9,11,0,4,12,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155819
  decide +kernel

theorem step123190 : Forces 14 118 13 [1,7,0,9,11,0,4,0,6,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step75511 : Forces 14 118 12 [1,7,0,9,11,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step123186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123187⟩, True.intro⟩, True.intro⟩, step123188⟩, True.intro⟩, step123189⟩, True.intro⟩, step123190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75512 : Forces 14 118 12 [1,7,0,9,0,11,4,0,6,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step75513 : Forces 14 118 12 [1,7,0,9,0,0,4,11,6,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75514 : Forces 14 118 12 [1,7,0,9,0,0,4,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step39513 : Forces 14 118 11 [1,7,0,9,0,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step75509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75510⟩, True.intro⟩, step75511⟩, step75512⟩, True.intro⟩, step75513⟩, True.intro⟩, step75514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21245 : Forces 14 118 10 [1,7,0,9,0,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step39507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39508⟩, True.intro⟩, step39509⟩, step39510⟩, True.intro⟩, step39511⟩, True.intro⟩, step39512⟩, step39513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39514 : Forces 14 118 11 [1,7,0,0,9,0,4,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75515 : Forces 14 118 12 [1,7,10,0,9,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75516 : Forces 14 118 12 [1,7,10,11,9,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4c83143988),(1,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step123191 : Forces 14 118 13 [1,7,10,0,9,11,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step123192 : Forces 14 118 13 [1,7,10,12,9,11,4,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b6cd524a9483894184a0a),(476,p 0x1b6cd524a928389418420a),(477,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step123193 : Forces 14 118 13 [1,7,10,0,9,11,4,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step123194 : Forces 14 118 13 [1,7,10,0,9,11,4,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step123195 : Forces 14 118 13 [1,7,10,0,9,11,4,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75517 : Forces 14 118 12 [1,7,10,0,9,11,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123193⟩, True.intro⟩, step123194⟩, step123195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75518 : Forces 14 118 12 [1,7,10,0,9,0,4,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step75519 : Forces 14 118 12 [1,7,10,0,9,0,4,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step123196 : Forces 14 118 13 [1,7,10,0,9,0,4,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step155820 : Forces 14 118 14 [1,7,10,12,9,0,4,0,6,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step155821 : Forces 14 118 14 [1,7,10,12,9,13,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step155822 : Forces 14 118 14 [1,7,10,12,9,0,4,13,6,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step155823 : Forces 14 118 14 [1,7,10,12,9,0,4,0,6,13,11,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step123197 : Forces 14 118 13 [1,7,10,12,9,0,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step155820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155821⟩, True.intro⟩, step155822⟩, True.intro⟩, step155823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123198 : Forces 14 118 13 [1,7,10,0,9,12,4,0,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step123199 : Forces 14 118 13 [1,7,10,0,9,0,4,12,6,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123200 : Forces 14 118 13 [1,7,10,0,9,0,4,0,6,12,11,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step75520 : Forces 14 118 12 [1,7,10,0,9,0,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step123196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123197⟩, True.intro⟩, step123198⟩, True.intro⟩, step123199⟩, True.intro⟩, step123200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39515 : Forces 14 118 11 [1,7,10,0,9,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75516⟩, True.intro⟩, step75517⟩, True.intro⟩, step75518⟩, True.intro⟩, step75519⟩, step75520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75521 : Forces 14 118 12 [1,7,0,10,9,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step75522 : Forces 14 118 12 [1,7,11,10,9,0,4,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step75523 : Forces 14 118 12 [1,7,0,10,9,11,4,0,6,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step75524 : Forces 14 118 12 [1,7,0,10,9,0,4,11,6,0,0,3,2] [] Required := by
  refine priced 10002 [(161,p 0x36d9aa48a520528e4c931441882c518828c2),(807,p 0x36d9aa48a520528e4c831439882c518828c2),(322,p 0x1b294a1e318a24318818c2)] ?_
  decide +kernel

theorem step75525 : Forces 14 118 12 [1,7,0,10,9,0,4,0,6,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step123201 : Forces 14 118 13 [1,7,0,10,9,0,4,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123202 : Forces 14 118 13 [1,7,12,10,9,0,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step123203 : Forces 14 118 13 [1,7,0,10,9,12,4,0,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step123204 : Forces 14 118 13 [1,7,0,10,9,0,4,12,6,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123205 : Forces 14 118 13 [1,7,0,10,9,0,4,0,6,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step75526 : Forces 14 118 12 [1,7,0,10,9,0,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step123201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123202⟩, True.intro⟩, True.intro⟩, step123203⟩, True.intro⟩, step123204⟩, True.intro⟩, step123205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39516 : Forces 14 118 11 [1,7,0,10,9,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75522⟩, True.intro⟩, True.intro⟩, step75523⟩, True.intro⟩, step75524⟩, True.intro⟩, step75525⟩, step75526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75527 : Forces 14 118 12 [1,7,0,0,9,10,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step75528 : Forces 14 118 12 [1,7,11,0,9,10,4,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step75529 : Forces 14 118 12 [1,7,0,11,9,10,4,0,6,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step75530 : Forces 14 118 12 [1,7,0,0,9,10,4,11,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step75531 : Forces 14 118 12 [1,7,0,0,9,10,4,0,6,11,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e250610828f3c518828c2),(833,p 0x366ad435692a520e250610828f2c418820c2)] ?_
  decide +kernel

theorem step75532 : Forces 14 118 12 [1,7,0,0,9,10,4,0,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39517 : Forces 14 118 11 [1,7,0,0,9,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75528⟩, step75529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75530⟩, True.intro⟩, step75531⟩, step75532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39518 : Forces 14 118 11 [1,7,0,0,9,0,4,10,6,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628f2c518828c2),(1,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step39519 : Forces 14 118 11 [1,7,0,0,9,0,4,0,6,10,0,3,2] [] Required := by
  refine priced 5002 [(156,p 0x6cd5a86ad254a41c992628f2c518828c2),(313,p 0x6cd5a86ad254a41c990628f2c518828c2),(156,p 0x3662d44c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step75533 : Forces 14 118 12 [1,7,0,0,9,0,4,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step123206 : Forces 14 118 13 [1,7,11,0,9,0,4,0,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step171354 : Forces 14 118 15 [1,7,11,12,9,0,4,0,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step171355 : Forces 14 118 15 [1,7,11,12,9,14,4,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step171356 : Forces 14 118 15 [1,7,11,12,9,0,4,14,6,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step171357 : Forces 14 118 15 [1,7,11,12,9,0,4,0,6,14,10,3,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step155824 : Forces 14 118 14 [1,7,11,12,9,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step171354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171355⟩, True.intro⟩, step171356⟩, True.intro⟩, step171357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123207 : Forces 14 118 13 [1,7,11,12,9,0,4,0,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155824
  decide +kernel

theorem step171358 : Forces 14 118 15 [1,7,11,0,9,12,4,0,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step171359 : Forces 14 118 15 [1,7,11,14,9,12,4,0,6,0,10,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step171360 : Forces 14 118 15 [1,7,11,0,9,12,4,14,6,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step171361 : Forces 14 118 15 [1,7,11,0,9,12,4,0,6,14,10,3,2] [] Required := by
  refine priced 6 [(1,p 0xa92838841858a41842082102)] ?_
  decide +kernel

theorem step155825 : Forces 14 118 14 [1,7,11,0,9,12,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step171358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171360⟩, True.intro⟩, step171361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123208 : Forces 14 118 13 [1,7,11,0,9,12,4,0,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155825
  decide +kernel

theorem step123209 : Forces 14 118 13 [1,7,11,0,9,0,4,12,6,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step123210 : Forces 14 118 13 [1,7,11,0,9,0,4,0,6,12,10,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step75534 : Forces 14 118 12 [1,7,11,0,9,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step123206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123207⟩, True.intro⟩, step123208⟩, True.intro⟩, step123209⟩, True.intro⟩, step123210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123211 : Forces 14 118 13 [1,7,0,11,9,0,4,0,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123212 : Forces 14 118 13 [1,7,12,11,9,0,4,0,6,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step171362 : Forces 14 118 15 [1,7,0,11,9,12,4,0,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171363 : Forces 14 118 15 [1,7,14,11,9,12,4,0,6,0,10,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step171364 : Forces 14 118 15 [1,7,0,11,9,12,4,14,6,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step171365 : Forces 14 118 15 [1,7,0,11,9,12,4,0,6,14,10,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step155826 : Forces 14 118 14 [1,7,0,11,9,12,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step171362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171364⟩, True.intro⟩, step171365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123213 : Forces 14 118 13 [1,7,0,11,9,12,4,0,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155826
  decide +kernel

theorem step171366 : Forces 14 118 15 [1,7,0,11,9,0,4,12,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step171367 : Forces 14 118 15 [1,7,14,11,9,0,4,12,6,0,10,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step171368 : Forces 14 118 15 [1,7,0,11,9,14,4,12,6,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step171369 : Forces 14 118 15 [1,7,0,11,9,0,4,12,6,14,10,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step155827 : Forces 14 118 14 [1,7,0,11,9,0,4,12,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step171366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171367⟩, True.intro⟩, True.intro⟩, step171368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123214 : Forces 14 118 13 [1,7,0,11,9,0,4,12,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155827
  decide +kernel

theorem step123215 : Forces 14 118 13 [1,7,0,11,9,0,4,0,6,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step75535 : Forces 14 118 12 [1,7,0,11,9,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step123211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123212⟩, True.intro⟩, True.intro⟩, step123213⟩, True.intro⟩, step123214⟩, True.intro⟩, step123215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75536 : Forces 14 118 12 [1,7,0,0,9,11,4,0,6,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step75537 : Forces 14 118 12 [1,7,0,0,9,0,4,11,6,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75538 : Forces 14 118 12 [1,7,0,0,9,0,4,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39520 : Forces 14 118 11 [1,7,0,0,9,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step75533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75534⟩, step75535⟩, True.intro⟩, step75536⟩, True.intro⟩, step75537⟩, True.intro⟩, step75538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21246 : Forces 14 118 10 [1,7,0,0,9,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step39514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39515⟩, step39516⟩, True.intro⟩, step39517⟩, True.intro⟩, step39518⟩, True.intro⟩, step39519⟩, step39520⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
