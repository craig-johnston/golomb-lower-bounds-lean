import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25078 : Forces 14 118 11 [1,6,9,0,0,4,8,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step25079 : Forces 14 118 11 [1,6,9,10,0,4,8,0,0,0,0,2,3] [] Required := by
  refine priced 10004 [(267,p 0x6db6d529071283111ca40e51862883142),(1200,p 0xdb6aaa4a0e21061e3148),(133,p 0x1b5534c841c314a)] ?_
  decide +kernel

theorem step25080 : Forces 14 118 11 [1,6,9,0,10,4,8,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x6db6d5250712830841478e41862083102),(1389,p 0x1b5534c841c2108),(1111,p 0x6d54c84202108),(2500,p 0x154c84202108),(1111,p 0x5494a42108)] ?_
  decide +kernel

theorem step25081 : Forces 14 118 11 [1,6,9,0,0,4,8,10,0,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6db54a4a04a4e25262268a41842082102),(1,p 0x6d55494a06922106)] ?_
  decide +kernel

theorem step46521 : Forces 14 118 12 [1,6,9,0,0,4,8,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step46522 : Forces 14 118 12 [1,6,9,11,0,4,8,0,10,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x6d92949264a0e21061e3148)] ?_
  decide +kernel

theorem step46523 : Forces 14 118 12 [1,6,9,0,11,4,8,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46524 : Forces 14 118 12 [1,6,9,0,0,4,8,11,10,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229481e68841842082102),(667,p 0x1b54a5247922106),(667,p 0x294a1a2108)] ?_
  decide +kernel

theorem step132107 : Forces 14 118 14 [1,6,9,0,0,4,8,0,10,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step160260 : Forces 14 118 15 [1,6,9,13,0,4,8,0,10,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160261 : Forces 14 118 15 [1,6,9,13,14,4,8,0,10,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step160262 : Forces 14 118 15 [1,6,9,13,0,4,8,14,10,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step160263 : Forces 14 118 15 [1,6,9,13,0,4,8,0,10,11,14,2,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step132108 : Forces 14 118 14 [1,6,9,13,0,4,8,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step160260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160261⟩, True.intro⟩, True.intro⟩, step160262⟩, True.intro⟩, True.intro⟩, step160263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132109 : Forces 14 118 14 [1,6,9,0,13,4,8,0,10,11,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step132110 : Forces 14 118 14 [1,6,9,0,0,4,8,13,10,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step132111 : Forces 14 118 14 [1,6,9,0,0,4,8,0,10,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85053 : Forces 14 118 13 [1,6,9,0,0,4,8,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step132107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132108⟩, step132109⟩, True.intro⟩, True.intro⟩, step132110⟩, True.intro⟩, True.intro⟩, step132111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46525 : Forces 14 118 12 [1,6,9,0,0,4,8,0,10,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85053
  decide +kernel

theorem step46526 : Forces 14 118 12 [1,6,9,0,0,4,8,0,10,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25082 : Forces 14 118 11 [1,6,9,0,0,4,8,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46522⟩, step46523⟩, True.intro⟩, True.intro⟩, step46524⟩, True.intro⟩, step46525⟩, step46526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46527 : Forces 14 118 12 [1,6,9,0,0,4,8,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step46528 : Forces 14 118 12 [1,6,9,11,0,4,8,0,0,10,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step46529 : Forces 14 118 12 [1,6,9,0,11,4,8,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46530 : Forces 14 118 12 [1,6,9,0,0,4,8,11,0,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b356a2a525025271e68841842082102),(1,p 0x6ad65494a07922106),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step132112 : Forces 14 118 14 [1,6,9,0,0,4,8,0,11,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step160264 : Forces 14 118 15 [1,6,9,13,0,4,8,0,11,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160265 : Forces 14 118 15 [1,6,9,13,14,4,8,0,11,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step160266 : Forces 14 118 15 [1,6,9,13,0,4,8,14,11,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step160267 : Forces 14 118 15 [1,6,9,13,0,4,8,0,11,10,14,2,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step132113 : Forces 14 118 14 [1,6,9,13,0,4,8,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step160264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160265⟩, True.intro⟩, True.intro⟩, step160266⟩, True.intro⟩, True.intro⟩, step160267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132114 : Forces 14 118 14 [1,6,9,0,13,4,8,0,11,10,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step132115 : Forces 14 118 14 [1,6,9,0,0,4,8,13,11,10,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step132116 : Forces 14 118 14 [1,6,9,0,0,4,8,0,11,10,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85054 : Forces 14 118 13 [1,6,9,0,0,4,8,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step132112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132113⟩, step132114⟩, True.intro⟩, True.intro⟩, step132115⟩, True.intro⟩, True.intro⟩, step132116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46531 : Forces 14 118 12 [1,6,9,0,0,4,8,0,11,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85054
  decide +kernel

theorem step46532 : Forces 14 118 12 [1,6,9,0,0,4,8,0,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25083 : Forces 14 118 11 [1,6,9,0,0,4,8,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46528⟩, step46529⟩, True.intro⟩, True.intro⟩, step46530⟩, step46531⟩, True.intro⟩, step46532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25084 : Forces 14 118 11 [1,6,9,0,0,4,8,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13274 : Forces 14 118 10 [1,6,9,0,0,4,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25079⟩, step25080⟩, True.intro⟩, True.intro⟩, step25081⟩, step25082⟩, step25083⟩, step25084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25085 : Forces 14 118 11 [1,6,0,9,0,4,8,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25086 : Forces 14 118 11 [1,6,10,9,0,4,8,0,0,0,0,2,3] [] Required := by
  refine priced 10004 [(267,p 0x6db6d529071283111ca40e51862883142),(1200,p 0xdb6aaa4a0e21061e3148),(133,p 0x1b5534c841c314a)] ?_
  decide +kernel

theorem step25087 : Forces 14 118 11 [1,6,0,9,10,4,8,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(380,p 0x6db6d5290712830941442083c618830c2),(126,p 0x6db6d52907128309414420834518828c2),(380,p 0x6db6d52507128308414420834518828c2),(1013,p 0x32aa64210)] ?_
  decide +kernel

theorem step25088 : Forces 14 118 11 [1,6,0,9,0,4,8,10,0,0,0,2,3] [] Required := by
  refine priced 10002 [(108,p 0x6db6cd4a0524e29262641483c618830c2),(215,p 0x6db5ca4a04a4e25262239482c418820c2),(107,p 0x6db5ca4a04a4e252622394824418820c2),(215,p 0x6db54a4a04a4e252622394824418820c2),(645,p 0x6db54a4a04a4e25261e314824418820c2),(108,p 0x6db5494a04a4e25261e314824418820c2),(107,p 0x36daa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step46533 : Forces 14 118 12 [1,6,0,9,0,4,8,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step46534 : Forces 14 118 12 [1,6,11,9,0,4,8,0,10,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x6d92949264a0e21061e3148)] ?_
  decide +kernel

theorem step46535 : Forces 14 118 12 [1,6,0,9,11,4,8,0,10,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step46536 : Forces 14 118 12 [1,6,0,9,0,4,8,11,10,0,0,2,3] [] Required := by
  refine priced 73 [(1,p 0x36d9aa48c520528e29462649483c618830c2),(2,p 0xdb65a92294822394824418820c2),(2,p 0xdb6529229481e394824418820c2),(4,p 0xdb6529229481e314824418820c2),(2,p 0x6db29491e314824418820c2)] ?_
  decide +kernel

theorem step46537 : Forces 14 118 12 [1,6,0,9,0,4,8,0,10,11,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x366ad435692a520e290622394834518828c2),(625,p 0x366ad431692a4a0e25061e39482c418820c2),(208,p 0x1b356a2a4a0e25061e314824418820c2),(208,p 0x18c6)] ?_
  decide +kernel

theorem step46538 : Forces 14 118 12 [1,6,0,9,0,4,8,0,10,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0x1b31492a4a0e25061e39482c418820c2),(1,p 0x1b2949264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step25089 : Forces 14 118 11 [1,6,0,9,0,4,8,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46534⟩, True.intro⟩, step46535⟩, True.intro⟩, True.intro⟩, step46536⟩, True.intro⟩, step46537⟩, step46538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46539 : Forces 14 118 12 [1,6,0,9,0,4,8,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step46540 : Forces 14 118 12 [1,6,11,9,0,4,8,0,0,10,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step46541 : Forces 14 118 12 [1,6,0,9,11,4,8,0,0,10,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x1b356a36a928389418420a34518828c2),(555,p 0x1b356a36a928389418420a34418820c2)] ?_
  decide +kernel

theorem step46542 : Forces 14 118 12 [1,6,0,9,0,4,8,11,0,10,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step46543 : Forces 14 118 12 [1,6,0,9,0,4,8,0,11,10,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x366ad435692a520e290622394834518828c2),(625,p 0x366ad431692a4a0e25061e39482c418820c2),(208,p 0x1b356a2a4a0e25061e314824418820c2),(208,p 0x18c6)] ?_
  decide +kernel

theorem step46544 : Forces 14 118 12 [1,6,0,9,0,4,8,0,0,10,11,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xaaa4a0e21061e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step25090 : Forces 14 118 11 [1,6,0,9,0,4,8,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46540⟩, True.intro⟩, step46541⟩, True.intro⟩, True.intro⟩, step46542⟩, step46543⟩, True.intro⟩, step46544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25091 : Forces 14 118 11 [1,6,0,9,0,4,8,0,0,0,10,2,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step13275 : Forces 14 118 10 [1,6,0,9,0,4,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25086⟩, True.intro⟩, step25087⟩, True.intro⟩, True.intro⟩, step25088⟩, step25089⟩, step25090⟩, step25091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13276 : Forces 14 118 10 [1,6,0,0,9,4,8,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(217,p 0xdb6db2520e29061282913c618830c2),(435,p 0xdb6daa520e250612828f34518828c2),(218,p 0x6db553210710830d24318818c2),(217,p 0x6d9553210710830d1c318818c2),(435,p 0x36aaa89083891c318818c2)] ?_
  decide +kernel

theorem step13277 : Forces 14 118 10 [1,6,0,0,0,4,8,9,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step25092 : Forces 14 118 11 [1,6,0,0,0,4,8,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step46545 : Forces 14 118 12 [1,6,10,0,0,4,8,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step132117 : Forces 14 118 14 [1,6,10,11,0,4,8,0,9,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step132118 : Forces 14 118 14 [1,6,10,11,13,4,8,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step132119 : Forces 14 118 14 [1,6,10,11,0,4,8,13,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step160268 : Forces 14 118 15 [1,6,10,11,0,4,8,0,9,13,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160269 : Forces 14 118 15 [1,6,10,11,14,4,8,0,9,13,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step160270 : Forces 14 118 15 [1,6,10,11,0,4,8,14,9,13,0,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step160271 : Forces 14 118 15 [1,6,10,11,0,4,8,0,9,13,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132120 : Forces 14 118 14 [1,6,10,11,0,4,8,0,9,13,0,2,3] [] Required := by
  refine splitGap ?_ step160268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160269⟩, True.intro⟩, True.intro⟩, step160270⟩, True.intro⟩, True.intro⟩, step160271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132121 : Forces 14 118 14 [1,6,10,11,0,4,8,0,9,0,13,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x1b29492a4a0e21061e3148),(1428,p 0x14a508420314a)] ?_
  decide +kernel

theorem step85055 : Forces 14 118 13 [1,6,10,11,0,4,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step132117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132118⟩, True.intro⟩, True.intro⟩, step132119⟩, True.intro⟩, step132120⟩, step132121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46546 : Forces 14 118 12 [1,6,10,11,0,4,8,0,9,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85055
  decide +kernel

theorem step46547 : Forces 14 118 12 [1,6,10,0,11,4,8,0,9,0,0,2,3] [] Required := by
  refine priced 33 [(2,p 0x36d9aa495290714830941478e41862083102),(2,p 0x1b54a52499083884182108),(3,p 0x36a94a4884202108)] ?_
  decide +kernel

theorem step46548 : Forces 14 118 12 [1,6,10,0,0,4,8,11,9,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229481e68841842082102),(667,p 0x1b54a5247922106),(667,p 0x294a1a2108)] ?_
  decide +kernel

theorem step132122 : Forces 14 118 14 [1,6,10,0,0,4,8,0,9,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step160272 : Forces 14 118 15 [1,6,10,13,0,4,8,0,9,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160273 : Forces 14 118 15 [1,6,10,13,14,4,8,0,9,11,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a94838a418420a),(715,p 0x3662d44c841c420c)] ?_
  decide +kernel

theorem step160274 : Forces 14 118 15 [1,6,10,13,0,4,8,14,9,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step160275 : Forces 14 118 15 [1,6,10,13,0,4,8,0,9,11,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132123 : Forces 14 118 14 [1,6,10,13,0,4,8,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step160272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160273⟩, True.intro⟩, True.intro⟩, step160274⟩, True.intro⟩, True.intro⟩, step160275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132124 : Forces 14 118 14 [1,6,10,0,13,4,8,0,9,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step160276 : Forces 14 118 15 [1,6,10,0,0,4,8,13,9,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step160277 : Forces 14 118 15 [1,6,10,14,0,4,8,13,9,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step173503 : Forces 14 118 16 [1,6,10,0,14,4,8,13,9,11,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173504 : Forces 14 118 16 [1,6,10,15,14,4,8,13,9,11,0,2,3] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step173505 : Forces 14 118 16 [1,6,10,0,14,4,8,13,9,11,15,2,3] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step160278 : Forces 14 118 15 [1,6,10,0,14,4,8,13,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step173503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160279 : Forces 14 118 15 [1,6,10,0,0,4,8,13,9,11,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132125 : Forces 14 118 14 [1,6,10,0,0,4,8,13,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step160276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160277⟩, step160278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132126 : Forces 14 118 14 [1,6,10,0,0,4,8,0,9,11,13,2,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e68841842082102)] ?_
  decide +kernel

theorem step85056 : Forces 14 118 13 [1,6,10,0,0,4,8,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step132122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132123⟩, step132124⟩, True.intro⟩, True.intro⟩, step132125⟩, True.intro⟩, True.intro⟩, step132126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46549 : Forces 14 118 12 [1,6,10,0,0,4,8,0,9,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85056
  decide +kernel

theorem step46550 : Forces 14 118 12 [1,6,10,0,0,4,8,0,9,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25093 : Forces 14 118 11 [1,6,10,0,0,4,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46546⟩, step46547⟩, True.intro⟩, True.intro⟩, step46548⟩, True.intro⟩, step46549⟩, step46550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46551 : Forces 14 118 12 [1,6,0,10,0,4,8,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step132127 : Forces 14 118 14 [1,6,11,10,0,4,8,0,9,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step132128 : Forces 14 118 14 [1,6,11,10,13,4,8,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step132129 : Forces 14 118 14 [1,6,11,10,0,4,8,13,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step160280 : Forces 14 118 15 [1,6,11,10,0,4,8,0,9,13,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160281 : Forces 14 118 15 [1,6,11,10,14,4,8,0,9,13,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step160282 : Forces 14 118 15 [1,6,11,10,0,4,8,14,9,13,0,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step160283 : Forces 14 118 15 [1,6,11,10,0,4,8,0,9,13,14,2,3] [] Required := by
  refine collision 1 4 9 11 27 ?_
  decide +kernel

theorem step132130 : Forces 14 118 14 [1,6,11,10,0,4,8,0,9,13,0,2,3] [] Required := by
  refine splitGap ?_ step160280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160281⟩, True.intro⟩, True.intro⟩, step160282⟩, True.intro⟩, True.intro⟩, step160283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132131 : Forces 14 118 14 [1,6,11,10,0,4,8,0,9,0,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85057 : Forces 14 118 13 [1,6,11,10,0,4,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step132127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132128⟩, True.intro⟩, True.intro⟩, step132129⟩, True.intro⟩, step132130⟩, step132131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46552 : Forces 14 118 12 [1,6,11,10,0,4,8,0,9,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85057
  decide +kernel

theorem step46553 : Forces 14 118 12 [1,6,0,10,11,4,8,0,9,0,0,2,3] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(454,p 0x1b6cd524a928389418420a34418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step46554 : Forces 14 118 12 [1,6,0,10,0,4,8,11,9,0,0,2,3] [] Required := by
  refine priced 73 [(1,p 0x36d9aa48c520528e29462649483c618830c2),(2,p 0xdb65a92294822394824418820c2),(2,p 0xdb6529229481e394824418820c2),(4,p 0xdb6529229481e314824418820c2),(2,p 0x6db29491e314824418820c2)] ?_
  decide +kernel

theorem step46555 : Forces 14 118 12 [1,6,0,10,0,4,8,0,9,11,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x366ad435692a520e290622394834518828c2),(625,p 0x366ad431692a4a0e25061e39482c418820c2),(208,p 0x1b356a2a4a0e25061e314824418820c2),(208,p 0x18c6)] ?_
  decide +kernel

theorem step46556 : Forces 14 118 12 [1,6,0,10,0,4,8,0,9,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step25094 : Forces 14 118 11 [1,6,0,10,0,4,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46552⟩, True.intro⟩, step46553⟩, True.intro⟩, True.intro⟩, step46554⟩, True.intro⟩, step46555⟩, step46556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46557 : Forces 14 118 12 [1,6,0,0,10,4,8,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step46558 : Forces 14 118 12 [1,6,11,0,10,4,8,0,9,0,0,2,3] [] Required := by
  refine priced 33 [(2,p 0x36d9aa495290714830941478e41862083102),(2,p 0x1b54a52499083884182108),(3,p 0x36a94a4884202108)] ?_
  decide +kernel

theorem step46559 : Forces 14 118 12 [1,6,0,11,10,4,8,0,9,0,0,2,3] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(454,p 0x1b6cd524a928389418420a34418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step46560 : Forces 14 118 12 [1,6,0,0,10,4,8,11,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step46561 : Forces 14 118 12 [1,6,0,0,10,4,8,0,9,11,0,2,3] [] Required := by
  refine priced 10000 [(635,p 0x366ad435692a520e290612828f34518828c2),(317,p 0x366ad435692a4a0e250610828f2c418820c2),(477,p 0x356b1084091c318818c2)] ?_
  decide +kernel

theorem step46562 : Forces 14 118 12 [1,6,0,0,10,4,8,0,9,0,11,2,3] [] Required := by
  refine priced 10003 [(1053,p 0x1b35492a4a0e250610828f34418820c2),(526,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step25095 : Forces 14 118 11 [1,6,0,0,10,4,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46558⟩, step46559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46560⟩, True.intro⟩, step46561⟩, step46562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25096 : Forces 14 118 11 [1,6,0,0,0,4,8,10,9,0,0,2,3] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa40b51c528c4d134618830c2),(1,p 0x1b6ca524529044d24418820c2),(1,p 0x1b6ca52452903cd24418820c2),(1,p 0x1b64a52452903cd24418820c2),(1,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step46563 : Forces 14 118 12 [1,6,0,0,0,4,8,0,9,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step132132 : Forces 14 118 14 [1,6,11,0,0,4,8,0,9,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step160284 : Forces 14 118 15 [1,6,11,13,0,4,8,0,9,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160285 : Forces 14 118 15 [1,6,11,13,14,4,8,0,9,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step160286 : Forces 14 118 15 [1,6,11,13,0,4,8,14,9,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step160287 : Forces 14 118 15 [1,6,11,13,0,4,8,0,9,10,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step132133 : Forces 14 118 14 [1,6,11,13,0,4,8,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step160284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160285⟩, True.intro⟩, True.intro⟩, step160286⟩, True.intro⟩, True.intro⟩, step160287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132134 : Forces 14 118 14 [1,6,11,0,13,4,8,0,9,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step132135 : Forces 14 118 14 [1,6,11,0,0,4,8,13,9,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435692278c41842082102)] ?_
  decide +kernel

theorem step132136 : Forces 14 118 14 [1,6,11,0,0,4,8,0,9,10,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85058 : Forces 14 118 13 [1,6,11,0,0,4,8,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step132132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132133⟩, step132134⟩, True.intro⟩, True.intro⟩, step132135⟩, True.intro⟩, True.intro⟩, step132136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46564 : Forces 14 118 12 [1,6,11,0,0,4,8,0,9,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85058
  decide +kernel

theorem step46565 : Forces 14 118 12 [1,6,0,11,0,4,8,0,9,10,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x366ad435692a520e290622394834518828c2),(625,p 0x366ad431692a4a0e25061e39482c418820c2),(208,p 0x1b356a2a4a0e25061e314824418820c2),(208,p 0x18c6)] ?_
  decide +kernel

theorem step46566 : Forces 14 118 12 [1,6,0,0,11,4,8,0,9,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250610828f34418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step46567 : Forces 14 118 12 [1,6,0,0,0,4,8,11,9,10,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step46568 : Forces 14 118 12 [1,6,0,0,0,4,8,0,9,10,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step25097 : Forces 14 118 11 [1,6,0,0,0,4,8,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step46563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46564⟩, step46565⟩, step46566⟩, True.intro⟩, True.intro⟩, step46567⟩, True.intro⟩, True.intro⟩, step46568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25098 : Forces 14 118 11 [1,6,0,0,0,4,8,0,9,0,10,2,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step13278 : Forces 14 118 10 [1,6,0,0,0,4,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25093⟩, step25094⟩, step25095⟩, True.intro⟩, True.intro⟩, step25096⟩, True.intro⟩, step25097⟩, step25098⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
