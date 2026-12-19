import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40690 : Forces 14 118 11 [1,7,0,0,0,9,6,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step78189 : Forces 14 118 12 [1,7,10,0,0,9,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step126212 : Forces 14 118 13 [1,7,10,11,0,9,6,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126213 : Forces 14 118 13 [1,7,10,11,12,9,6,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step126214 : Forces 14 118 13 [1,7,10,11,0,9,6,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step126215 : Forces 14 118 13 [1,7,10,11,0,9,6,0,4,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step126216 : Forces 14 118 13 [1,7,10,11,0,9,6,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78190 : Forces 14 118 12 [1,7,10,11,0,9,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126213⟩, True.intro⟩, True.intro⟩, step126214⟩, True.intro⟩, step126215⟩, step126216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126217 : Forces 14 118 13 [1,7,10,0,11,9,6,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step126218 : Forces 14 118 13 [1,7,10,12,11,9,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(76,p 0x1b6cd524c9483894184a0a),(382,p 0x1b6cd524b9483894184a0a),(305,p 0xdb66a9254941c4a0c),(153,p 0xdb6629254941c4a0c),(382,p 0x6d52949264a0e),(76,p 0x1b54a5244a10)] ?_
  decide +kernel

theorem step126219 : Forces 14 118 13 [1,7,10,0,11,9,6,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step157394 : Forces 14 118 14 [1,7,10,0,11,9,6,0,4,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157395 : Forces 14 118 14 [1,7,10,13,11,9,6,0,4,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step157396 : Forces 14 118 14 [1,7,10,0,11,9,6,13,4,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step157397 : Forces 14 118 14 [1,7,10,0,11,9,6,0,4,12,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step126220 : Forces 14 118 13 [1,7,10,0,11,9,6,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step157394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157396⟩, True.intro⟩, True.intro⟩, step157397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126221 : Forces 14 118 13 [1,7,10,0,11,9,6,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78191 : Forces 14 118 12 [1,7,10,0,11,9,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126219⟩, True.intro⟩, step126220⟩, step126221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78192 : Forces 14 118 12 [1,7,10,0,0,9,6,11,4,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step78193 : Forces 14 118 12 [1,7,10,0,0,9,6,0,4,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126222 : Forces 14 118 13 [1,7,10,0,0,9,6,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e25062278c41852082902),(2,p 0x1b29492a4a0e21061e68841842082102),(2,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step157398 : Forces 14 118 14 [1,7,10,12,0,9,6,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step157399 : Forces 14 118 14 [1,7,10,12,13,9,6,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step157400 : Forces 14 118 14 [1,7,10,12,0,9,6,13,4,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step157401 : Forces 14 118 14 [1,7,10,12,0,9,6,0,4,13,11,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step126223 : Forces 14 118 13 [1,7,10,12,0,9,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157399⟩, True.intro⟩, True.intro⟩, step157400⟩, True.intro⟩, step157401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157402 : Forces 14 118 14 [1,7,10,0,12,9,6,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step186831 : Forces 14 118 20 [1,7,10,13,12,9,6,0,4,0,11,3,2] [19] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step186832 : Forces 14 118 20 [1,7,10,13,12,9,6,19,4,0,11,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step186833 : Forces 14 118 20 [1,7,10,13,12,9,6,0,4,19,11,3,2] [] Required := by
  refine collision 2 5 9 13 35 ?_
  decide +kernel

theorem step186759 : Forces 14 118 19 [1,7,10,13,12,9,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step186831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186832⟩, True.intro⟩, step186833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186271 : Forces 14 118 18 [1,7,10,13,12,9,6,0,4,0,11,3,2] [] Required := by
  refine advance 0 3 ?_ step186759
  decide +kernel

theorem step184515 : Forces 14 118 17 [1,7,10,13,12,9,6,0,4,0,11,3,2] [] Required := by
  refine advance 1 3 ?_ step186271
  decide +kernel

theorem step180125 : Forces 14 118 16 [1,7,10,13,12,9,6,0,4,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184515
  decide +kernel

theorem step172247 : Forces 14 118 15 [1,7,10,13,12,9,6,0,4,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step180125
  decide +kernel

theorem step157403 : Forces 14 118 14 [1,7,10,13,12,9,6,0,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step172247
  decide +kernel

theorem step157404 : Forces 14 118 14 [1,7,10,0,12,9,6,13,4,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step157405 : Forces 14 118 14 [1,7,10,0,12,9,6,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step126224 : Forces 14 118 13 [1,7,10,0,12,9,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157404⟩, True.intro⟩, step157405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126225 : Forces 14 118 13 [1,7,10,0,0,9,6,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step126226 : Forces 14 118 13 [1,7,10,0,0,9,6,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78194 : Forces 14 118 12 [1,7,10,0,0,9,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126223⟩, step126224⟩, True.intro⟩, True.intro⟩, step126225⟩, True.intro⟩, step126226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40691 : Forces 14 118 11 [1,7,10,0,0,9,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78190⟩, step78191⟩, True.intro⟩, True.intro⟩, step78192⟩, True.intro⟩, step78193⟩, step78194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78195 : Forces 14 118 12 [1,7,0,10,0,9,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step126227 : Forces 14 118 13 [1,7,11,10,0,9,6,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126228 : Forces 14 118 13 [1,7,11,10,12,9,6,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step126229 : Forces 14 118 13 [1,7,11,10,0,9,6,12,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step126230 : Forces 14 118 13 [1,7,11,10,0,9,6,0,4,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step126231 : Forces 14 118 13 [1,7,11,10,0,9,6,0,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step78196 : Forces 14 118 12 [1,7,11,10,0,9,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126228⟩, True.intro⟩, True.intro⟩, step126229⟩, True.intro⟩, step126230⟩, step126231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78197 : Forces 14 118 12 [1,7,0,10,11,9,6,0,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step78198 : Forces 14 118 12 [1,7,0,10,0,9,6,11,4,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step78199 : Forces 14 118 12 [1,7,0,10,0,9,6,0,4,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126232 : Forces 14 118 13 [1,7,0,10,0,9,6,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step157406 : Forces 14 118 14 [1,7,12,10,0,9,6,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step157407 : Forces 14 118 14 [1,7,12,10,13,9,6,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step157408 : Forces 14 118 14 [1,7,12,10,0,9,6,13,4,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step157409 : Forces 14 118 14 [1,7,12,10,0,9,6,0,4,13,11,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step126233 : Forces 14 118 13 [1,7,12,10,0,9,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157407⟩, True.intro⟩, True.intro⟩, step157408⟩, True.intro⟩, step157409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157410 : Forces 14 118 14 [1,7,0,10,12,9,6,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157411 : Forces 14 118 14 [1,7,13,10,12,9,6,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step157412 : Forces 14 118 14 [1,7,0,10,12,9,6,13,4,0,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452902c418820c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step157413 : Forces 14 118 14 [1,7,0,10,12,9,6,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step126234 : Forces 14 118 13 [1,7,0,10,12,9,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157412⟩, True.intro⟩, step157413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126235 : Forces 14 118 13 [1,7,0,10,0,9,6,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step126236 : Forces 14 118 13 [1,7,0,10,0,9,6,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78200 : Forces 14 118 12 [1,7,0,10,0,9,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126233⟩, True.intro⟩, step126234⟩, True.intro⟩, True.intro⟩, step126235⟩, True.intro⟩, step126236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40692 : Forces 14 118 11 [1,7,0,10,0,9,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78196⟩, True.intro⟩, step78197⟩, True.intro⟩, True.intro⟩, step78198⟩, True.intro⟩, step78199⟩, step78200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78201 : Forces 14 118 12 [1,7,0,0,10,9,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step78202 : Forces 14 118 12 [1,7,11,0,10,9,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step78203 : Forces 14 118 12 [1,7,0,11,10,9,6,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step78204 : Forces 14 118 12 [1,7,0,0,10,9,6,11,4,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step78205 : Forces 14 118 12 [1,7,0,0,10,9,6,0,4,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126237 : Forces 14 118 13 [1,7,0,0,10,9,6,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step126238 : Forces 14 118 13 [1,7,12,0,10,9,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step126239 : Forces 14 118 13 [1,7,0,12,10,9,6,0,4,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step126240 : Forces 14 118 13 [1,7,0,0,10,9,6,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step126241 : Forces 14 118 13 [1,7,0,0,10,9,6,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78206 : Forces 14 118 12 [1,7,0,0,10,9,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126238⟩, step126239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126240⟩, True.intro⟩, step126241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40693 : Forces 14 118 11 [1,7,0,0,10,9,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78202⟩, step78203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78204⟩, True.intro⟩, step78205⟩, step78206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40694 : Forces 14 118 11 [1,7,0,0,0,9,6,10,4,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x6db35491aa40a51c528c4cf34518828c2),(285,p 0x6db354918a40a51c528c4cf2c518828c2),(1143,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step40695 : Forces 14 118 11 [1,7,0,0,0,9,6,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a86ad254a41c520c44f34518828c2),(555,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step40696 : Forces 14 118 11 [1,7,0,0,0,9,6,0,4,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step21755 : Forces 14 118 10 [1,7,0,0,0,9,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40691⟩, step40692⟩, step40693⟩, True.intro⟩, True.intro⟩, step40694⟩, True.intro⟩, step40695⟩, step40696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21756 : Forces 14 118 10 [1,7,0,0,0,0,6,9,4,0,0,3,2] [] Required := by
  refine priced 10001 [(175,p 0xdb66a92354818a3954d134518828c2),(176,p 0xdb66a922d4814a3934cf2c518828c2),(351,p 0xdb66a92294814a39344f2c518828c2),(526,p 0x36a94a49134b24318818c2),(351,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step21757 : Forces 14 118 10 [1,7,0,0,0,0,6,0,4,9,0,3,2] [] Required := by
  refine priced 10002 [(244,p 0xd9ab50d5a4c9483954cf34518828c2),(163,p 0xd9ab50d5a4a94839544f34518828c2),(325,p 0xd9ab50d5a4a9483933cf2c518828c2),(325,p 0xd9ab50d5a4a9483933cd2c418820c2),(406,p 0x34529418c6)] ?_
  decide +kernel

theorem step40697 : Forces 14 118 11 [1,7,0,0,0,0,6,0,4,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step78207 : Forces 14 118 12 [1,7,10,0,0,0,6,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a278c41852082902),(2,p 0x36529254941c89e68841842082102),(2,p 0x52944c841c79a2108)] ?_
  decide +kernel

theorem step78208 : Forces 14 118 12 [1,7,10,11,0,0,6,0,4,0,9,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b35492a4a0e4cf1ca40c51852882942),(334,p 0x1b35492a4a0e4cf18a40a51852882942),(1333,p 0x2e52924c941c79a2948)] ?_
  decide +kernel

theorem step157414 : Forces 14 118 14 [1,7,10,0,11,0,6,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step157415 : Forces 14 118 14 [1,7,10,13,11,0,6,0,4,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143188),(1,p 0xa94a49325071e318a),(1,p 0x318c)] ?_
  decide +kernel

theorem step180126 : Forces 14 118 16 [1,7,10,0,11,13,6,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step184516 : Forces 14 118 17 [1,7,10,15,11,13,6,0,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184517 : Forces 14 118 17 [1,7,10,15,11,13,6,16,4,0,9,3,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step184518 : Forces 14 118 17 [1,7,10,15,11,13,6,0,4,16,9,3,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step180127 : Forces 14 118 16 [1,7,10,15,11,13,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184517⟩, True.intro⟩, step184518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180128 : Forces 14 118 16 [1,7,10,0,11,13,6,15,4,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step180129 : Forces 14 118 16 [1,7,10,0,11,13,6,0,4,15,9,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step172248 : Forces 14 118 15 [1,7,10,0,11,13,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180128⟩, True.intro⟩, step180129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157416 : Forces 14 118 14 [1,7,10,0,11,13,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172248
  decide +kernel

theorem step157417 : Forces 14 118 14 [1,7,10,0,11,0,6,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step157418 : Forces 14 118 14 [1,7,10,0,11,0,6,0,4,13,9,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step126242 : Forces 14 118 13 [1,7,10,0,11,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157415⟩, True.intro⟩, step157416⟩, True.intro⟩, step157417⟩, True.intro⟩, step157418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78209 : Forces 14 118 12 [1,7,10,0,11,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step126242
  decide +kernel

theorem step78210 : Forces 14 118 12 [1,7,10,0,0,11,6,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step78211 : Forces 14 118 12 [1,7,10,0,0,0,6,11,4,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step78212 : Forces 14 118 12 [1,7,10,0,0,0,6,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a278c41852082902),(2,p 0x54941c89e68841842082102),(2,p 0x4c841c79a2108)] ?_
  decide +kernel

theorem step40698 : Forces 14 118 11 [1,7,10,0,0,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step78207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78208⟩, step78209⟩, step78210⟩, True.intro⟩, step78211⟩, True.intro⟩, step78212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78213 : Forces 14 118 12 [1,7,0,10,0,0,6,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step78214 : Forces 14 118 12 [1,7,11,10,0,0,6,0,4,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x1b35492a4a0e4cf1ca40a51852882942),(1,p 0x6cd52499283933c62902946),(4,p 0x2a52924c841c7962948),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step157419 : Forces 14 118 14 [1,7,0,10,11,0,6,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step157420 : Forces 14 118 14 [1,7,13,10,11,0,6,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step180130 : Forces 14 118 16 [1,7,0,10,11,13,6,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step184519 : Forces 14 118 17 [1,7,15,10,11,13,6,0,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184520 : Forces 14 118 17 [1,7,15,10,11,13,6,16,4,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step184521 : Forces 14 118 17 [1,7,15,10,11,13,6,0,4,16,9,3,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step180131 : Forces 14 118 16 [1,7,15,10,11,13,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184520⟩, True.intro⟩, step184521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180132 : Forces 14 118 16 [1,7,0,10,11,13,6,15,4,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step180133 : Forces 14 118 16 [1,7,0,10,11,13,6,0,4,15,9,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step172249 : Forces 14 118 15 [1,7,0,10,11,13,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180132⟩, True.intro⟩, step180133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157421 : Forces 14 118 14 [1,7,0,10,11,13,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172249
  decide +kernel

theorem step180134 : Forces 14 118 16 [1,7,0,10,11,0,6,13,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step180135 : Forces 14 118 16 [1,7,15,10,11,0,6,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step180136 : Forces 14 118 16 [1,7,0,10,11,15,6,13,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step180137 : Forces 14 118 16 [1,7,0,10,11,0,6,13,4,15,9,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step172250 : Forces 14 118 15 [1,7,0,10,11,0,6,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180135⟩, True.intro⟩, True.intro⟩, step180136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157422 : Forces 14 118 14 [1,7,0,10,11,0,6,13,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172250
  decide +kernel

theorem step157423 : Forces 14 118 14 [1,7,0,10,11,0,6,0,4,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126243 : Forces 14 118 13 [1,7,0,10,11,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157420⟩, True.intro⟩, True.intro⟩, step157421⟩, True.intro⟩, step157422⟩, True.intro⟩, step157423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78215 : Forces 14 118 12 [1,7,0,10,11,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step126243
  decide +kernel

theorem step78216 : Forces 14 118 12 [1,7,0,10,0,11,6,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step78217 : Forces 14 118 12 [1,7,0,10,0,0,6,11,4,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa40a51c9a239482c518828c2),(1,p 0x1b354918a40a51c99e31482c418820c2),(9,p 0x34529418c6)] ?_
  decide +kernel

theorem step78218 : Forces 14 118 12 [1,7,0,10,0,0,6,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step40699 : Forces 14 118 11 [1,7,0,10,0,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step78213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78214⟩, True.intro⟩, step78215⟩, step78216⟩, True.intro⟩, step78217⟩, True.intro⟩, step78218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78219 : Forces 14 118 12 [1,7,0,0,10,0,6,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step157424 : Forces 14 118 14 [1,7,11,0,10,0,6,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step180138 : Forces 14 118 16 [1,7,11,13,10,0,6,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step180139 : Forces 14 118 16 [1,7,11,13,10,15,6,0,4,0,9,3,2] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step180140 : Forces 14 118 16 [1,7,11,13,10,0,6,15,4,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step180141 : Forces 14 118 16 [1,7,11,13,10,0,6,0,4,15,9,3,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step172251 : Forces 14 118 15 [1,7,11,13,10,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180139⟩, True.intro⟩, step180140⟩, True.intro⟩, step180141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157425 : Forces 14 118 14 [1,7,11,13,10,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172251
  decide +kernel

theorem step157426 : Forces 14 118 14 [1,7,11,0,10,13,6,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step157427 : Forces 14 118 14 [1,7,11,0,10,0,6,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step157428 : Forces 14 118 14 [1,7,11,0,10,0,6,0,4,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step126244 : Forces 14 118 13 [1,7,11,0,10,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157425⟩, True.intro⟩, step157426⟩, True.intro⟩, step157427⟩, True.intro⟩, step157428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78220 : Forces 14 118 12 [1,7,11,0,10,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step126244
  decide +kernel

theorem step157429 : Forces 14 118 14 [1,7,0,11,10,0,6,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step157430 : Forces 14 118 14 [1,7,13,11,10,0,6,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step180142 : Forces 14 118 16 [1,7,0,11,10,13,6,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step180143 : Forces 14 118 16 [1,7,15,11,10,13,6,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 23 ?_
  decide +kernel

theorem step180144 : Forces 14 118 16 [1,7,0,11,10,13,6,15,4,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step180145 : Forces 14 118 16 [1,7,0,11,10,13,6,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step172252 : Forces 14 118 15 [1,7,0,11,10,13,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180144⟩, True.intro⟩, step180145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157431 : Forces 14 118 14 [1,7,0,11,10,13,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172252
  decide +kernel

theorem step180146 : Forces 14 118 16 [1,7,0,11,10,0,6,13,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step180147 : Forces 14 118 16 [1,7,15,11,10,0,6,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step180148 : Forces 14 118 16 [1,7,0,11,10,15,6,13,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step180149 : Forces 14 118 16 [1,7,0,11,10,0,6,13,4,15,9,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step172253 : Forces 14 118 15 [1,7,0,11,10,0,6,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180147⟩, True.intro⟩, True.intro⟩, step180148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157432 : Forces 14 118 14 [1,7,0,11,10,0,6,13,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172253
  decide +kernel

theorem step157433 : Forces 14 118 14 [1,7,0,11,10,0,6,0,4,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126245 : Forces 14 118 13 [1,7,0,11,10,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157430⟩, True.intro⟩, True.intro⟩, step157431⟩, True.intro⟩, step157432⟩, True.intro⟩, step157433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78221 : Forces 14 118 12 [1,7,0,11,10,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step126245
  decide +kernel

theorem step157434 : Forces 14 118 14 [1,7,0,0,10,11,6,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step157435 : Forces 14 118 14 [1,7,13,0,10,11,6,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step180150 : Forces 14 118 16 [1,7,0,13,10,11,6,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step180151 : Forces 14 118 16 [1,7,15,13,10,11,6,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 23 ?_
  decide +kernel

theorem step180152 : Forces 14 118 16 [1,7,0,13,10,11,6,15,4,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step180153 : Forces 14 118 16 [1,7,0,13,10,11,6,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step172254 : Forces 14 118 15 [1,7,0,13,10,11,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180152⟩, True.intro⟩, step180153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157436 : Forces 14 118 14 [1,7,0,13,10,11,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172254
  decide +kernel

theorem step157437 : Forces 14 118 14 [1,7,0,0,10,11,6,13,4,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step157438 : Forces 14 118 14 [1,7,0,0,10,11,6,0,4,13,9,3,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step126246 : Forces 14 118 13 [1,7,0,0,10,11,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157435⟩, step157436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157437⟩, True.intro⟩, step157438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78222 : Forces 14 118 12 [1,7,0,0,10,11,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step126246
  decide +kernel

theorem step78223 : Forces 14 118 12 [1,7,0,0,10,0,6,11,4,0,9,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35491aa40a51c992628f2c518828c2),(666,p 0x54a52468c628b1c318818c2),(2000,p 0x18c61218c6)] ?_
  decide +kernel

theorem step78224 : Forces 14 118 12 [1,7,0,0,10,0,6,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step40700 : Forces 14 118 11 [1,7,0,0,10,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step78219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78220⟩, step78221⟩, True.intro⟩, step78222⟩, True.intro⟩, step78223⟩, True.intro⟩, step78224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78225 : Forces 14 118 12 [1,7,0,0,0,10,6,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step78226 : Forces 14 118 12 [1,7,11,0,0,10,6,0,4,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492a4a0e25061e68a41842082102),(1,p 0x14a51321071a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step78227 : Forces 14 118 12 [1,7,0,11,0,10,6,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e31482c418820c2),(2,p 0x10840529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step157439 : Forces 14 118 14 [1,7,0,0,11,10,6,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step157440 : Forces 14 118 14 [1,7,13,0,11,10,6,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step157441 : Forces 14 118 14 [1,7,0,13,11,10,6,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c418820c2),(2,p 0x842018c6)] ?_
  decide +kernel

theorem step157442 : Forces 14 118 14 [1,7,0,0,11,10,6,13,4,0,9,3,2] [] Required := by
  refine priced 9997 [(714,p 0x366a92354814a38f34518828c2),(715,p 0x294a1218c6),(1428,p 0x1218c6),(714,p 0x18c6)] ?_
  decide +kernel

theorem step157443 : Forces 14 118 14 [1,7,0,0,11,10,6,0,4,13,9,3,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step126247 : Forces 14 118 13 [1,7,0,0,11,10,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157440⟩, step157441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157442⟩, True.intro⟩, step157443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78228 : Forces 14 118 12 [1,7,0,0,11,10,6,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step126247
  decide +kernel

theorem step78229 : Forces 14 118 12 [1,7,0,0,0,10,6,11,4,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x2a52923491c318818c2),(1,p 0x54a52459218c6),(1,p 0xa52859218c6)] ?_
  decide +kernel

theorem step78230 : Forces 14 118 12 [1,7,0,0,0,10,6,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step40701 : Forces 14 118 11 [1,7,0,0,0,10,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step78225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78226⟩, step78227⟩, step78228⟩, True.intro⟩, True.intro⟩, step78229⟩, True.intro⟩, step78230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40702 : Forces 14 118 11 [1,7,0,0,0,0,6,10,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40703 : Forces 14 118 11 [1,7,0,0,0,0,6,0,4,10,9,3,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

theorem step21758 : Forces 14 118 10 [1,7,0,0,0,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step40697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40698⟩, step40699⟩, step40700⟩, step40701⟩, True.intro⟩, step40702⟩, True.intro⟩, step40703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
