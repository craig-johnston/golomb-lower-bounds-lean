import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25169 : Forces 14 118 11 [1,6,0,0,0,4,9,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step46715 : Forces 14 118 12 [1,6,10,0,0,4,9,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step85202 : Forces 14 118 13 [1,6,10,11,0,4,9,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85203 : Forces 14 118 13 [1,6,10,11,12,4,9,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step85204 : Forces 14 118 13 [1,6,10,11,0,4,9,12,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step160334 : Forces 14 118 15 [1,6,10,11,0,4,9,0,8,12,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160335 : Forces 14 118 15 [1,6,10,11,14,4,9,0,8,12,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step160336 : Forces 14 118 15 [1,6,10,11,0,4,9,14,8,12,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step160337 : Forces 14 118 15 [1,6,10,11,0,4,9,0,8,12,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132216 : Forces 14 118 14 [1,6,10,11,0,4,9,0,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step160334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160335⟩, True.intro⟩, True.intro⟩, step160336⟩, True.intro⟩, True.intro⟩, step160337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85205 : Forces 14 118 13 [1,6,10,11,0,4,9,0,8,12,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132216
  decide +kernel

theorem step85206 : Forces 14 118 13 [1,6,10,11,0,4,9,0,8,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46716 : Forces 14 118 12 [1,6,10,11,0,4,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85203⟩, True.intro⟩, True.intro⟩, step85204⟩, True.intro⟩, step85205⟩, step85206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46717 : Forces 14 118 12 [1,6,10,0,11,4,9,0,8,0,0,2,3] [] Required := by
  refine priced 33 [(2,p 0x36d9aa495290714830941478e41862083102),(2,p 0x1b54a52499083884182108),(3,p 0x36a94a4884202108)] ?_
  decide +kernel

theorem step46718 : Forces 14 118 12 [1,6,10,0,0,4,9,11,8,0,0,2,3] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa48c520528e29462678e41862083102),(357,p 0xdb2529229481e68841842082102),(1429,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step85207 : Forces 14 118 13 [1,6,10,0,0,4,9,0,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step160338 : Forces 14 118 15 [1,6,10,12,0,4,9,0,8,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160339 : Forces 14 118 15 [1,6,10,12,14,4,9,0,8,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step160340 : Forces 14 118 15 [1,6,10,12,0,4,9,14,8,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step160341 : Forces 14 118 15 [1,6,10,12,0,4,9,0,8,11,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step132217 : Forces 14 118 14 [1,6,10,12,0,4,9,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step160338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160339⟩, True.intro⟩, True.intro⟩, step160340⟩, True.intro⟩, True.intro⟩, step160341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85208 : Forces 14 118 13 [1,6,10,12,0,4,9,0,8,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132217
  decide +kernel

theorem step85209 : Forces 14 118 13 [1,6,10,0,12,4,9,0,8,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step160342 : Forces 14 118 15 [1,6,10,0,0,4,9,12,8,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step160343 : Forces 14 118 15 [1,6,10,14,0,4,9,12,8,11,0,2,3] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step160344 : Forces 14 118 15 [1,6,10,0,14,4,9,12,8,11,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0xd9ab50d5a478c41852082902),(1539,p 0xc5ac2108)] ?_
  decide +kernel

theorem step160345 : Forces 14 118 15 [1,6,10,0,0,4,9,12,8,11,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step132218 : Forces 14 118 14 [1,6,10,0,0,4,9,12,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step160342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160343⟩, step160344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85210 : Forces 14 118 13 [1,6,10,0,0,4,9,12,8,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132218
  decide +kernel

theorem step85211 : Forces 14 118 13 [1,6,10,0,0,4,9,0,8,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46719 : Forces 14 118 12 [1,6,10,0,0,4,9,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step85207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85208⟩, step85209⟩, True.intro⟩, True.intro⟩, step85210⟩, True.intro⟩, True.intro⟩, step85211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46720 : Forces 14 118 12 [1,6,10,0,0,4,9,0,8,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25170 : Forces 14 118 11 [1,6,10,0,0,4,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step46715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46716⟩, step46717⟩, True.intro⟩, True.intro⟩, step46718⟩, True.intro⟩, step46719⟩, step46720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46721 : Forces 14 118 12 [1,6,0,10,0,4,9,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85212 : Forces 14 118 13 [1,6,11,10,0,4,9,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85213 : Forces 14 118 13 [1,6,11,10,12,4,9,0,8,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step85214 : Forces 14 118 13 [1,6,11,10,0,4,9,12,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step160346 : Forces 14 118 15 [1,6,11,10,0,4,9,0,8,12,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160347 : Forces 14 118 15 [1,6,11,10,14,4,9,0,8,12,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step160348 : Forces 14 118 15 [1,6,11,10,0,4,9,14,8,12,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step160349 : Forces 14 118 15 [1,6,11,10,0,4,9,0,8,12,14,2,3] [] Required := by
  refine collision 0 4 9 12 28 ?_
  decide +kernel

theorem step132219 : Forces 14 118 14 [1,6,11,10,0,4,9,0,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step160346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160347⟩, True.intro⟩, True.intro⟩, step160348⟩, True.intro⟩, True.intro⟩, step160349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85215 : Forces 14 118 13 [1,6,11,10,0,4,9,0,8,12,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132219
  decide +kernel

theorem step85216 : Forces 14 118 13 [1,6,11,10,0,4,9,0,8,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46722 : Forces 14 118 12 [1,6,11,10,0,4,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85213⟩, True.intro⟩, True.intro⟩, step85214⟩, True.intro⟩, step85215⟩, step85216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46723 : Forces 14 118 12 [1,6,0,10,11,4,9,0,8,0,0,2,3] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(454,p 0x1b6cd524a928389418420a34418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step46724 : Forces 14 118 12 [1,6,0,10,0,4,9,11,8,0,0,2,3] [] Required := by
  refine priced 10001 [(132,p 0x36d9aa48d520528e29462649483c618830c2),(394,p 0xdb6629229482239482c418820c2),(658,p 0xdb6529229481e314824418820c2),(263,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step85217 : Forces 14 118 13 [1,6,0,10,0,4,9,0,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85218 : Forces 14 118 13 [1,6,12,10,0,4,9,0,8,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step85219 : Forces 14 118 13 [1,6,0,10,12,4,9,0,8,11,0,2,3] [] Required := by
  refine priced 82 [(3,p 0xd9ab50d5a4a94838a418420a34618830c2),(1,p 0xd9ab50d5a4a94838a418420a34418820c2),(2,p 0x6cd5a86ad254941c4a0c2c418820c2),(4,p 0x6cd5a85ad254941c4a0c24418820c2)] ?_
  decide +kernel

theorem step85220 : Forces 14 118 13 [1,6,0,10,0,4,9,12,8,11,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step85221 : Forces 14 118 13 [1,6,0,10,0,4,9,0,8,11,12,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x264a0e21061e314824418820c2),(1428,p 0x10840629418c6)] ?_
  decide +kernel

theorem step46725 : Forces 14 118 12 [1,6,0,10,0,4,9,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step85217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85218⟩, True.intro⟩, step85219⟩, True.intro⟩, True.intro⟩, step85220⟩, True.intro⟩, True.intro⟩, step85221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46726 : Forces 14 118 12 [1,6,0,10,0,4,9,0,8,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25171 : Forces 14 118 11 [1,6,0,10,0,4,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step46721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46722⟩, True.intro⟩, step46723⟩, True.intro⟩, True.intro⟩, step46724⟩, True.intro⟩, step46725⟩, step46726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46727 : Forces 14 118 12 [1,6,0,0,10,4,9,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step46728 : Forces 14 118 12 [1,6,11,0,10,4,9,0,8,0,0,2,3] [] Required := by
  refine priced 33 [(2,p 0x36d9aa495290714830941478e41862083102),(2,p 0x1b54a52499083884182108),(3,p 0x36a94a4884202108)] ?_
  decide +kernel

theorem step46729 : Forces 14 118 12 [1,6,0,11,10,4,9,0,8,0,0,2,3] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(454,p 0x1b6cd524a928389418420a34418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step46730 : Forces 14 118 12 [1,6,0,0,10,4,9,11,8,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x36d9aa48d520528e294614a2913c618830c2),(1,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step85222 : Forces 14 118 13 [1,6,0,0,10,4,9,0,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step85223 : Forces 14 118 13 [1,6,12,0,10,4,9,0,8,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step85224 : Forces 14 118 13 [1,6,0,12,10,4,9,0,8,11,0,2,3] [] Required := by
  refine priced 10002 [(379,p 0xd9ab50d5a4b94838a4184a0a3c618830c2),(530,p 0xd9ab50d5a4a928389418420a2c418820c2),(76,p 0x1b2d6a26420e1c318818c2),(303,p 0x356b26420e1c318818c2),(76,p 0xd5ac42101c318818c2)] ?_
  decide +kernel

theorem step85225 : Forces 14 118 13 [1,6,0,0,10,4,9,12,8,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step85226 : Forces 14 118 13 [1,6,0,0,10,4,9,0,8,11,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46731 : Forces 14 118 12 [1,6,0,0,10,4,9,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step85222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85223⟩, step85224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85225⟩, True.intro⟩, True.intro⟩, step85226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46732 : Forces 14 118 12 [1,6,0,0,10,4,9,0,8,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25172 : Forces 14 118 11 [1,6,0,0,10,4,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step46727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46728⟩, step46729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46730⟩, True.intro⟩, step46731⟩, step46732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25173 : Forces 14 118 11 [1,6,0,0,0,4,9,10,8,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step46733 : Forces 14 118 12 [1,6,0,0,0,4,9,0,8,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step46734 : Forces 14 118 12 [1,6,11,0,0,4,9,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step46735 : Forces 14 118 12 [1,6,0,11,0,4,9,0,8,10,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step85227 : Forces 14 118 13 [1,6,0,0,11,4,9,0,8,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step85228 : Forces 14 118 13 [1,6,12,0,11,4,9,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step85229 : Forces 14 118 13 [1,6,0,12,11,4,9,0,8,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step85230 : Forces 14 118 13 [1,6,0,0,11,4,9,12,8,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step85231 : Forces 14 118 13 [1,6,0,0,11,4,9,0,8,10,12,2,3] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step46736 : Forces 14 118 12 [1,6,0,0,11,4,9,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step85227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85228⟩, step85229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85230⟩, True.intro⟩, True.intro⟩, step85231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46737 : Forces 14 118 12 [1,6,0,0,0,4,9,11,8,10,0,2,3] [] Required := by
  refine priced 49 [(1,p 0x1b356a1ab48d5a05ace5513c618830c2),(4,p 0x6cd5a86ad244f2c418820c2)] ?_
  decide +kernel

theorem step46738 : Forces 14 118 12 [1,6,0,0,0,4,9,0,8,10,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25174 : Forces 14 118 11 [1,6,0,0,0,4,9,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step46733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46734⟩, step46735⟩, step46736⟩, True.intro⟩, True.intro⟩, step46737⟩, True.intro⟩, True.intro⟩, step46738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25175 : Forces 14 118 11 [1,6,0,0,0,4,9,0,8,0,10,2,3] [] Required := by
  refine priced 9999 [(769,p 0x366a9254941c4a0c3cd24418820c2),(769,p 0x294a26420e3491c318818c2),(385,p 0xa52842103491c318818c2),(1923,p 0x14a50842069218c6)] ?_
  decide +kernel

theorem step13293 : Forces 14 118 10 [1,6,0,0,0,4,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25170⟩, step25171⟩, step25172⟩, True.intro⟩, True.intro⟩, step25173⟩, True.intro⟩, step25174⟩, step25175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25176 : Forces 14 118 11 [1,6,0,0,0,4,0,9,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step25177 : Forces 14 118 11 [1,6,10,0,0,4,0,9,8,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step46739 : Forces 14 118 12 [1,6,0,10,0,4,0,9,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step46740 : Forces 14 118 12 [1,6,11,10,0,4,0,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step46741 : Forces 14 118 12 [1,6,0,10,11,4,0,9,8,0,0,2,3] [] Required := by
  refine priced 51 [(2,p 0x36d9aa48d520a94730939449c834618830c2),(2,p 0x36d9aa48c520992730939439c834618830c2),(1,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step85232 : Forces 14 118 13 [1,6,0,10,0,4,11,9,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step85233 : Forces 14 118 13 [1,6,12,10,0,4,11,9,8,0,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step85234 : Forces 14 118 13 [1,6,0,10,12,4,11,9,8,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step85235 : Forces 14 118 13 [1,6,0,10,0,4,11,9,8,12,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step85236 : Forces 14 118 13 [1,6,0,10,0,4,11,9,8,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step46742 : Forces 14 118 12 [1,6,0,10,0,4,11,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85233⟩, True.intro⟩, step85234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85235⟩, step85236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46743 : Forces 14 118 12 [1,6,0,10,0,4,0,9,8,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x366ad435691ab41528e626414834618830c2),(1,p 0x1b356a18b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step85237 : Forces 14 118 13 [1,6,0,10,0,4,0,9,8,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step160350 : Forces 14 118 15 [1,6,12,10,0,4,0,9,8,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step160351 : Forces 14 118 15 [1,6,12,10,14,4,0,9,8,0,11,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step160352 : Forces 14 118 15 [1,6,12,10,0,4,14,9,8,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step160353 : Forces 14 118 15 [1,6,12,10,0,4,0,9,8,14,11,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step132220 : Forces 14 118 14 [1,6,12,10,0,4,0,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step160350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160351⟩, True.intro⟩, step160352⟩, True.intro⟩, True.intro⟩, step160353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85238 : Forces 14 118 13 [1,6,12,10,0,4,0,9,8,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132220
  decide +kernel

theorem step85239 : Forces 14 118 13 [1,6,0,10,12,4,0,9,8,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step85240 : Forces 14 118 13 [1,6,0,10,0,4,12,9,8,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step85241 : Forces 14 118 13 [1,6,0,10,0,4,0,9,8,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step46744 : Forces 14 118 12 [1,6,0,10,0,4,0,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step85237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85238⟩, True.intro⟩, step85239⟩, True.intro⟩, step85240⟩, True.intro⟩, True.intro⟩, step85241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25178 : Forces 14 118 11 [1,6,0,10,0,4,0,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step46739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46740⟩, True.intro⟩, step46741⟩, True.intro⟩, step46742⟩, True.intro⟩, True.intro⟩, step46743⟩, step46744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25179 : Forces 14 118 11 [1,6,0,0,10,4,0,9,8,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step25180 : Forces 14 118 11 [1,6,0,0,0,4,10,9,8,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step25181 : Forces 14 118 11 [1,6,0,0,0,4,0,9,8,10,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step46745 : Forces 14 118 12 [1,6,0,0,0,4,0,9,8,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step46746 : Forces 14 118 12 [1,6,11,0,0,4,0,9,8,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step132221 : Forces 14 118 14 [1,6,0,11,0,4,0,9,8,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step160354 : Forces 14 118 15 [1,6,13,11,0,4,0,9,8,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step160355 : Forces 14 118 15 [1,6,13,11,14,4,0,9,8,0,10,2,3] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step160356 : Forces 14 118 15 [1,6,13,11,0,4,14,9,8,0,10,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step160357 : Forces 14 118 15 [1,6,13,11,0,4,0,9,8,14,10,2,3] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step132222 : Forces 14 118 14 [1,6,13,11,0,4,0,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step160354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160355⟩, True.intro⟩, step160356⟩, True.intro⟩, True.intro⟩, step160357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132223 : Forces 14 118 14 [1,6,0,11,13,4,0,9,8,0,10,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step132224 : Forces 14 118 14 [1,6,0,11,0,4,13,9,8,0,10,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step132225 : Forces 14 118 14 [1,6,0,11,0,4,0,9,8,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step85242 : Forces 14 118 13 [1,6,0,11,0,4,0,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step132221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132222⟩, True.intro⟩, step132223⟩, True.intro⟩, step132224⟩, True.intro⟩, True.intro⟩, step132225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46747 : Forces 14 118 12 [1,6,0,11,0,4,0,9,8,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85242
  decide +kernel

theorem step46748 : Forces 14 118 12 [1,6,0,0,11,4,0,9,8,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46749 : Forces 14 118 12 [1,6,0,0,0,4,11,9,8,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step46750 : Forces 14 118 12 [1,6,0,0,0,4,0,9,8,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step25182 : Forces 14 118 11 [1,6,0,0,0,4,0,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step46745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46746⟩, step46747⟩, step46748⟩, True.intro⟩, step46749⟩, True.intro⟩, True.intro⟩, step46750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13294 : Forces 14 118 10 [1,6,0,0,0,4,0,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25177⟩, step25178⟩, step25179⟩, True.intro⟩, step25180⟩, True.intro⟩, True.intro⟩, step25181⟩, step25182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25183 : Forces 14 118 11 [1,6,0,0,0,4,0,0,8,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step25184 : Forces 14 118 11 [1,6,10,0,0,4,0,0,8,9,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step25185 : Forces 14 118 11 [1,6,0,10,0,4,0,0,8,9,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step25186 : Forces 14 118 11 [1,6,0,0,10,4,0,0,8,9,0,2,3] [] Required := by
  refine priced 9998 [(526,p 0x6cd5a86ad265528e612728f34618830c2),(176,p 0x6cd5a86ad255524e610728f34418820c2),(87,p 0x6cd5a86ad255324e610728d2c418820c2),(88,p 0x6cd5a86ad255320e60e728d2c418820c2),(351,p 0x356b2278e73091c318818c2)] ?_
  decide +kernel

theorem step46751 : Forces 14 118 12 [1,6,0,0,0,4,10,0,8,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step46752 : Forces 14 118 12 [1,6,11,0,0,4,10,0,8,9,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step46753 : Forces 14 118 12 [1,6,0,11,0,4,10,0,8,9,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step85243 : Forces 14 118 13 [1,6,0,0,11,4,10,0,8,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step132226 : Forces 14 118 14 [1,6,12,0,11,4,10,0,8,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132227 : Forces 14 118 14 [1,6,12,13,11,4,10,0,8,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step132228 : Forces 14 118 14 [1,6,12,0,11,4,10,13,8,9,0,2,3] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a078c41862083102),(1,p 0x1b356a162106)] ?_
  decide +kernel

theorem step132229 : Forces 14 118 14 [1,6,12,0,11,4,10,0,8,9,13,2,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step85244 : Forces 14 118 13 [1,6,12,0,11,4,10,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step132226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132228⟩, True.intro⟩, True.intro⟩, step132229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85245 : Forces 14 118 13 [1,6,0,12,11,4,10,0,8,9,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step85246 : Forces 14 118 13 [1,6,0,0,11,4,10,12,8,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step85247 : Forces 14 118 13 [1,6,0,0,11,4,10,0,8,9,12,2,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step46754 : Forces 14 118 12 [1,6,0,0,11,4,10,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step85243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85244⟩, step85245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85246⟩, True.intro⟩, True.intro⟩, step85247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46755 : Forces 14 118 12 [1,6,0,0,0,4,10,11,8,9,0,2,3] [] Required := by
  refine priced 49 [(1,p 0x1b356a1ab48d5a05ace5513c618830c2),(4,p 0x6cd5a86ad244f2c418820c2)] ?_
  decide +kernel

theorem step46756 : Forces 14 118 12 [1,6,0,0,0,4,10,0,8,9,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step25187 : Forces 14 118 11 [1,6,0,0,0,4,10,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step46751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46752⟩, step46753⟩, step46754⟩, True.intro⟩, True.intro⟩, step46755⟩, True.intro⟩, True.intro⟩, step46756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25188 : Forces 14 118 11 [1,6,0,0,0,4,0,10,8,9,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25189 : Forces 14 118 11 [1,6,0,0,0,4,0,0,8,9,10,2,3] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step13295 : Forces 14 118 10 [1,6,0,0,0,4,0,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step25183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25184⟩, step25185⟩, step25186⟩, True.intro⟩, step25187⟩, step25188⟩, True.intro⟩, True.intro⟩, step25189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25190 : Forces 14 118 11 [1,6,0,0,0,4,0,0,8,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step25191 : Forces 14 118 11 [1,6,10,0,0,4,0,0,8,0,9,2,3] [] Required := by
  refine priced 9998 [(833,p 0x366a9255320e61e68841842082102),(2500,p 0x14a5113c73986922106)] ?_
  decide +kernel

theorem step85248 : Forces 14 118 13 [1,6,0,10,0,4,0,0,8,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step85249 : Forces 14 118 13 [1,6,12,10,0,4,0,0,8,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x365a924d120e61e3148),(1428,p 0x14a5113c7398314a)] ?_
  decide +kernel

theorem step85250 : Forces 14 118 13 [1,6,0,10,12,4,0,0,8,0,9,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x14a5113c739818c6)] ?_
  decide +kernel

theorem step85251 : Forces 14 118 13 [1,6,0,10,0,4,12,0,8,0,9,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b35492a4a0e25062239482c418820c2),(666,p 0x1b2d49264a0e21061e314824418820c2),(1334,p 0x10840529418c6)] ?_
  decide +kernel

theorem step132230 : Forces 14 118 14 [1,6,0,10,0,4,0,12,8,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132231 : Forces 14 118 14 [1,6,13,10,0,4,0,12,8,0,9,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step173528 : Forces 14 118 16 [1,6,0,10,13,4,0,12,8,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step180601 : Forces 14 118 17 [1,6,15,10,13,4,0,12,8,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step180602 : Forces 14 118 17 [1,6,15,10,13,4,16,12,8,0,9,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step180603 : Forces 14 118 17 [1,6,15,10,13,4,0,12,8,16,9,2,3] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step173529 : Forces 14 118 16 [1,6,15,10,13,4,0,12,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step180601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180602⟩, True.intro⟩, True.intro⟩, step180603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173530 : Forces 14 118 16 [1,6,0,10,13,4,15,12,8,0,9,2,3] [] Required := by
  refine collision 3 6 6 8 27 ?_
  decide +kernel

theorem step173531 : Forces 14 118 16 [1,6,0,10,13,4,0,12,8,15,9,2,3] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step160358 : Forces 14 118 15 [1,6,0,10,13,4,0,12,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step173528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173530⟩, True.intro⟩, True.intro⟩, step173531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132232 : Forces 14 118 14 [1,6,0,10,13,4,0,12,8,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160358
  decide +kernel

theorem step173532 : Forces 14 118 16 [1,6,0,10,0,4,13,12,8,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173533 : Forces 14 118 16 [1,6,15,10,0,4,13,12,8,0,9,2,3] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step173534 : Forces 14 118 16 [1,6,0,10,15,4,13,12,8,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step173535 : Forces 14 118 16 [1,6,0,10,0,4,13,12,8,15,9,2,3] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step160359 : Forces 14 118 15 [1,6,0,10,0,4,13,12,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step173532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173533⟩, True.intro⟩, step173534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132233 : Forces 14 118 14 [1,6,0,10,0,4,13,12,8,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160359
  decide +kernel

theorem step132234 : Forces 14 118 14 [1,6,0,10,0,4,0,12,8,13,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step85252 : Forces 14 118 13 [1,6,0,10,0,4,0,12,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step132230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132231⟩, True.intro⟩, step132232⟩, True.intro⟩, step132233⟩, True.intro⟩, True.intro⟩, step132234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85253 : Forces 14 118 13 [1,6,0,10,0,4,0,0,8,12,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step46757 : Forces 14 118 12 [1,6,0,10,0,4,0,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step85248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85249⟩, True.intro⟩, step85250⟩, True.intro⟩, step85251⟩, step85252⟩, True.intro⟩, step85253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25192 : Forces 14 118 11 [1,6,0,10,0,4,0,0,8,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step46757
  decide +kernel

theorem step25193 : Forces 14 118 11 [1,6,0,0,10,4,0,0,8,0,9,2,3] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step25194 : Forces 14 118 11 [1,6,0,0,0,4,10,0,8,0,9,2,3] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step25195 : Forces 14 118 11 [1,6,0,0,0,4,0,10,8,0,9,2,3] [] Required := by
  refine priced 9999 [(833,p 0x366a9229482649cc3cd2c418820c2),(834,p 0x294a1e39cc3491c318818c2),(833,p 0x52943c739869218c6),(833,p 0x14a50739c69218c6),(1667,p 0x2108)] ?_
  decide +kernel

theorem step25196 : Forces 14 118 11 [1,6,0,0,0,4,0,0,8,10,9,2,3] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step13296 : Forces 14 118 10 [1,6,0,0,0,4,0,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step25190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25191⟩, step25192⟩, step25193⟩, True.intro⟩, step25194⟩, step25195⟩, True.intro⟩, step25196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13297 : Forces 14 118 10 [1,6,0,0,0,4,0,0,0,8,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
