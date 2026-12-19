import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32799 : Forces 14 118 11 [1,3,0,8,0,9,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step32800 : Forces 14 118 11 [1,3,10,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0xcaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step62256 : Forces 14 118 12 [1,3,0,8,10,9,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step62257 : Forces 14 118 12 [1,3,11,8,10,9,0,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step107992 : Forces 14 118 13 [1,3,0,8,10,9,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step107993 : Forces 14 118 13 [1,3,12,8,10,9,11,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step107994 : Forces 14 118 13 [1,3,0,8,10,9,11,12,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step107995 : Forces 14 118 13 [1,3,0,8,10,9,11,0,6,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step107996 : Forces 14 118 13 [1,3,0,8,10,9,11,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62258 : Forces 14 118 12 [1,3,0,8,10,9,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step107992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107994⟩, True.intro⟩, step107995⟩, step107996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107997 : Forces 14 118 13 [1,3,0,8,10,9,0,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step107998 : Forces 14 118 13 [1,3,12,8,10,9,0,11,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step147323 : Forces 14 118 14 [1,3,0,8,10,9,12,11,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147324 : Forces 14 118 14 [1,3,13,8,10,9,12,11,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147325 : Forces 14 118 14 [1,3,0,8,10,9,12,11,6,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step147326 : Forces 14 118 14 [1,3,0,8,10,9,12,11,6,0,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step107999 : Forces 14 118 13 [1,3,0,8,10,9,12,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147325⟩, step147326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108000 : Forces 14 118 13 [1,3,0,8,10,9,0,11,6,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step108001 : Forces 14 118 13 [1,3,0,8,10,9,0,11,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62259 : Forces 14 118 12 [1,3,0,8,10,9,0,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step107997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107999⟩, True.intro⟩, True.intro⟩, step108000⟩, step108001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62260 : Forces 14 118 12 [1,3,0,8,10,9,0,0,6,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step62261 : Forces 14 118 12 [1,3,0,8,10,9,0,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32801 : Forces 14 118 11 [1,3,0,8,10,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62258⟩, step62259⟩, True.intro⟩, step62260⟩, step62261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62262 : Forces 14 118 12 [1,3,0,8,0,9,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step62263 : Forces 14 118 12 [1,3,11,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step62264 : Forces 14 118 12 [1,3,0,8,11,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step108002 : Forces 14 118 13 [1,3,0,8,0,9,10,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108003 : Forces 14 118 13 [1,3,12,8,0,9,10,11,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6d529491a2948)] ?_
  decide +kernel

theorem step108004 : Forces 14 118 13 [1,3,0,8,12,9,10,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147327 : Forces 14 118 14 [1,3,0,8,0,9,10,11,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147328 : Forces 14 118 14 [1,3,13,8,0,9,10,11,6,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147329 : Forces 14 118 14 [1,3,0,8,13,9,10,11,6,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147330 : Forces 14 118 14 [1,3,0,8,0,9,10,11,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step108005 : Forces 14 118 13 [1,3,0,8,0,9,10,11,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147328⟩, True.intro⟩, step147329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108006 : Forces 14 118 13 [1,3,0,8,0,9,10,11,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62265 : Forces 14 118 12 [1,3,0,8,0,9,10,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108003⟩, True.intro⟩, step108004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108005⟩, step108006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108007 : Forces 14 118 13 [1,3,0,8,0,9,10,0,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step147331 : Forces 14 118 14 [1,3,12,8,0,9,10,0,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step147332 : Forces 14 118 14 [1,3,12,8,13,9,10,0,6,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step147333 : Forces 14 118 14 [1,3,12,8,0,9,10,13,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147334 : Forces 14 118 14 [1,3,12,8,0,9,10,0,6,11,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step108008 : Forces 14 118 13 [1,3,12,8,0,9,10,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147332⟩, True.intro⟩, True.intro⟩, step147333⟩, True.intro⟩, True.intro⟩, step147334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108009 : Forces 14 118 13 [1,3,0,8,12,9,10,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step147335 : Forces 14 118 14 [1,3,0,8,0,9,10,12,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147336 : Forces 14 118 14 [1,3,13,8,0,9,10,12,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147337 : Forces 14 118 14 [1,3,0,8,13,9,10,12,6,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step147338 : Forces 14 118 14 [1,3,0,8,0,9,10,12,6,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step108010 : Forces 14 118 13 [1,3,0,8,0,9,10,12,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147336⟩, True.intro⟩, step147337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108011 : Forces 14 118 13 [1,3,0,8,0,9,10,0,6,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62266 : Forces 14 118 12 [1,3,0,8,0,9,10,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108008⟩, True.intro⟩, step108009⟩, True.intro⟩, True.intro⟩, step108010⟩, True.intro⟩, True.intro⟩, step108011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108012 : Forces 14 118 13 [1,3,0,8,0,9,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108013 : Forces 14 118 13 [1,3,12,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147339 : Forces 14 118 14 [1,3,0,8,12,9,10,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147340 : Forces 14 118 14 [1,3,13,8,12,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147341 : Forces 14 118 14 [1,3,0,8,12,9,10,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147342 : Forces 14 118 14 [1,3,0,8,12,9,10,0,6,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step108014 : Forces 14 118 13 [1,3,0,8,12,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147341⟩, True.intro⟩, step147342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108015 : Forces 14 118 13 [1,3,0,8,0,9,10,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step108016 : Forces 14 118 13 [1,3,0,8,0,9,10,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62267 : Forces 14 118 12 [1,3,0,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108013⟩, True.intro⟩, step108014⟩, True.intro⟩, True.intro⟩, step108015⟩, True.intro⟩, step108016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32802 : Forces 14 118 11 [1,3,0,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62263⟩, True.intro⟩, step62264⟩, True.intro⟩, True.intro⟩, step62265⟩, True.intro⟩, step62266⟩, step62267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62268 : Forces 14 118 12 [1,3,0,8,0,9,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step62269 : Forces 14 118 12 [1,3,11,8,0,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step108017 : Forces 14 118 13 [1,3,0,8,11,9,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108018 : Forces 14 118 13 [1,3,12,8,11,9,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108019 : Forces 14 118 13 [1,3,0,8,11,9,12,10,6,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step108020 : Forces 14 118 13 [1,3,0,8,11,9,0,10,6,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step108021 : Forces 14 118 13 [1,3,0,8,11,9,0,10,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step62270 : Forces 14 118 12 [1,3,0,8,11,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108019⟩, True.intro⟩, True.intro⟩, step108020⟩, step108021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108022 : Forces 14 118 13 [1,3,0,8,0,9,11,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108023 : Forces 14 118 13 [1,3,12,8,0,9,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108024 : Forces 14 118 13 [1,3,0,8,12,9,11,10,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147343 : Forces 14 118 14 [1,3,0,8,0,9,11,10,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147344 : Forces 14 118 14 [1,3,13,8,0,9,11,10,6,12,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147345 : Forces 14 118 14 [1,3,0,8,13,9,11,10,6,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147346 : Forces 14 118 14 [1,3,0,8,0,9,11,10,6,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108025 : Forces 14 118 13 [1,3,0,8,0,9,11,10,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147344⟩, True.intro⟩, step147345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147347 : Forces 14 118 14 [1,3,0,8,0,9,11,10,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147348 : Forces 14 118 14 [1,3,13,8,0,9,11,10,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step147349 : Forces 14 118 14 [1,3,0,8,13,9,11,10,6,0,12,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147350 : Forces 14 118 14 [1,3,0,8,0,9,11,10,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step108026 : Forces 14 118 13 [1,3,0,8,0,9,11,10,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step147347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147348⟩, True.intro⟩, step147349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62271 : Forces 14 118 12 [1,3,0,8,0,9,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108023⟩, True.intro⟩, step108024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108025⟩, step108026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108027 : Forces 14 118 13 [1,3,0,8,0,9,0,10,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step108028 : Forces 14 118 13 [1,3,12,8,0,9,0,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108029 : Forces 14 118 13 [1,3,0,8,12,9,0,10,6,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147351 : Forces 14 118 14 [1,3,0,8,0,9,12,10,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147352 : Forces 14 118 14 [1,3,13,8,0,9,12,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147353 : Forces 14 118 14 [1,3,0,8,13,9,12,10,6,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step147354 : Forces 14 118 14 [1,3,0,8,0,9,12,10,6,11,13,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step108030 : Forces 14 118 13 [1,3,0,8,0,9,12,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147352⟩, True.intro⟩, step147353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108031 : Forces 14 118 13 [1,3,0,8,0,9,0,10,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62272 : Forces 14 118 12 [1,3,0,8,0,9,0,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108028⟩, True.intro⟩, step108029⟩, True.intro⟩, step108030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62273 : Forces 14 118 12 [1,3,0,8,0,9,0,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32803 : Forces 14 118 11 [1,3,0,8,0,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62269⟩, True.intro⟩, step62270⟩, True.intro⟩, step62271⟩, True.intro⟩, True.intro⟩, step62272⟩, step62273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62274 : Forces 14 118 12 [1,3,0,8,0,9,0,0,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step62275 : Forces 14 118 12 [1,3,11,8,0,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6ad64d11ce61a2948)] ?_
  decide +kernel

theorem step62276 : Forces 14 118 12 [1,3,0,8,11,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step108032 : Forces 14 118 13 [1,3,0,8,0,9,11,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108033 : Forces 14 118 13 [1,3,12,8,0,9,11,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108034 : Forces 14 118 13 [1,3,0,8,12,9,11,0,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step147355 : Forces 14 118 14 [1,3,0,8,0,9,11,12,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147356 : Forces 14 118 14 [1,3,13,8,0,9,11,12,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147357 : Forces 14 118 14 [1,3,0,8,13,9,11,12,6,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147358 : Forces 14 118 14 [1,3,0,8,0,9,11,12,6,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108035 : Forces 14 118 13 [1,3,0,8,0,9,11,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147356⟩, True.intro⟩, step147357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108036 : Forces 14 118 13 [1,3,0,8,0,9,11,0,6,10,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step62277 : Forces 14 118 12 [1,3,0,8,0,9,11,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108033⟩, True.intro⟩, step108034⟩, True.intro⟩, True.intro⟩, step108035⟩, True.intro⟩, True.intro⟩, step108036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108037 : Forces 14 118 13 [1,3,0,8,0,9,0,11,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step108038 : Forces 14 118 13 [1,3,12,8,0,9,0,11,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108039 : Forces 14 118 13 [1,3,0,8,12,9,0,11,6,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147359 : Forces 14 118 14 [1,3,0,8,0,9,12,11,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147360 : Forces 14 118 14 [1,3,13,8,0,9,12,11,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147361 : Forces 14 118 14 [1,3,0,8,13,9,12,11,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147362 : Forces 14 118 14 [1,3,0,8,0,9,12,11,6,10,13,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step108040 : Forces 14 118 13 [1,3,0,8,0,9,12,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147360⟩, True.intro⟩, step147361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108041 : Forces 14 118 13 [1,3,0,8,0,9,0,11,6,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62278 : Forces 14 118 12 [1,3,0,8,0,9,0,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108038⟩, True.intro⟩, step108039⟩, True.intro⟩, step108040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62279 : Forces 14 118 12 [1,3,0,8,0,9,0,0,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32804 : Forces 14 118 11 [1,3,0,8,0,9,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62275⟩, True.intro⟩, step62276⟩, True.intro⟩, step62277⟩, step62278⟩, True.intro⟩, True.intro⟩, step62279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62280 : Forces 14 118 12 [1,3,0,8,0,9,0,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step62281 : Forces 14 118 12 [1,3,11,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step108042 : Forces 14 118 13 [1,3,0,8,11,9,0,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step108043 : Forces 14 118 13 [1,3,12,8,11,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step147363 : Forces 14 118 14 [1,3,0,8,11,9,12,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147364 : Forces 14 118 14 [1,3,13,8,11,9,12,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step147365 : Forces 14 118 14 [1,3,0,8,11,9,12,13,6,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step147366 : Forces 14 118 14 [1,3,0,8,11,9,12,0,6,13,10,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step108044 : Forces 14 118 13 [1,3,0,8,11,9,12,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147365⟩, True.intro⟩, step147366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147367 : Forces 14 118 14 [1,3,0,8,11,9,0,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147368 : Forces 14 118 14 [1,3,13,8,11,9,0,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step166965 : Forces 14 118 15 [1,3,0,8,11,9,13,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166966 : Forces 14 118 15 [1,3,14,8,11,9,13,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step166967 : Forces 14 118 15 [1,3,0,8,11,9,13,12,6,14,10,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step147369 : Forces 14 118 14 [1,3,0,8,11,9,13,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step166965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147370 : Forces 14 118 14 [1,3,0,8,11,9,0,12,6,13,10,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step108045 : Forces 14 118 13 [1,3,0,8,11,9,0,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147369⟩, True.intro⟩, True.intro⟩, step147370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108046 : Forces 14 118 13 [1,3,0,8,11,9,0,0,6,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step62282 : Forces 14 118 12 [1,3,0,8,11,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108044⟩, step108045⟩, True.intro⟩, step108046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108047 : Forces 14 118 13 [1,3,0,8,0,9,11,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108048 : Forces 14 118 13 [1,3,12,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step108049 : Forces 14 118 13 [1,3,0,8,12,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step147371 : Forces 14 118 14 [1,3,0,8,0,9,11,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147372 : Forces 14 118 14 [1,3,13,8,0,9,11,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step166968 : Forces 14 118 15 [1,3,0,8,13,9,11,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166969 : Forces 14 118 15 [1,3,14,8,13,9,11,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step166970 : Forces 14 118 15 [1,3,0,8,13,9,11,12,6,14,10,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step147373 : Forces 14 118 14 [1,3,0,8,13,9,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step166968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147374 : Forces 14 118 14 [1,3,0,8,0,9,11,12,6,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step108050 : Forces 14 118 13 [1,3,0,8,0,9,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147372⟩, True.intro⟩, step147373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108051 : Forces 14 118 13 [1,3,0,8,0,9,11,0,6,12,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step62283 : Forces 14 118 12 [1,3,0,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108048⟩, True.intro⟩, step108049⟩, True.intro⟩, True.intro⟩, step108050⟩, True.intro⟩, step108051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62284 : Forces 14 118 12 [1,3,0,8,0,9,0,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step62285 : Forces 14 118 12 [1,3,0,8,0,9,0,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step32805 : Forces 14 118 11 [1,3,0,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step62280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62281⟩, True.intro⟩, step62282⟩, True.intro⟩, step62283⟩, step62284⟩, True.intro⟩, step62285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17539 : Forces 14 118 10 [1,3,0,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32800⟩, True.intro⟩, step32801⟩, True.intro⟩, step32802⟩, step32803⟩, True.intro⟩, step32804⟩, step32805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32806 : Forces 14 118 11 [1,3,0,8,0,0,9,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step32807 : Forces 14 118 11 [1,3,10,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6db2d492a520e4cf18a40a51852882942),(1,p 0xdae52924c841c79a2948)] ?_
  decide +kernel

theorem step62286 : Forces 14 118 12 [1,3,0,8,10,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step62287 : Forces 14 118 12 [1,3,11,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step108052 : Forces 14 118 13 [1,3,0,8,10,11,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108053 : Forces 14 118 13 [1,3,12,8,10,11,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step108054 : Forces 14 118 13 [1,3,0,8,10,11,9,12,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step108055 : Forces 14 118 13 [1,3,0,8,10,11,9,0,6,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step147375 : Forces 14 118 14 [1,3,0,8,10,11,9,0,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147376 : Forces 14 118 14 [1,3,13,8,10,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step147377 : Forces 14 118 14 [1,3,0,8,10,11,9,13,6,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step147378 : Forces 14 118 14 [1,3,0,8,10,11,9,0,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step108056 : Forces 14 118 13 [1,3,0,8,10,11,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step147375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147377⟩, True.intro⟩, step147378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62288 : Forces 14 118 12 [1,3,0,8,10,11,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108054⟩, True.intro⟩, step108055⟩, step108056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108057 : Forces 14 118 13 [1,3,0,8,10,0,9,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step108058 : Forces 14 118 13 [1,3,12,8,10,0,9,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step147379 : Forces 14 118 14 [1,3,0,8,10,12,9,11,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147380 : Forces 14 118 14 [1,3,13,8,10,12,9,11,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147381 : Forces 14 118 14 [1,3,0,8,10,12,9,11,6,13,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step147382 : Forces 14 118 14 [1,3,0,8,10,12,9,11,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108059 : Forces 14 118 13 [1,3,0,8,10,12,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147381⟩, step147382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108060 : Forces 14 118 13 [1,3,0,8,10,0,9,11,6,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step108061 : Forces 14 118 13 [1,3,0,8,10,0,9,11,6,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62289 : Forces 14 118 12 [1,3,0,8,10,0,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108058⟩, True.intro⟩, True.intro⟩, step108059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108060⟩, step108061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62290 : Forces 14 118 12 [1,3,0,8,10,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step62291 : Forces 14 118 12 [1,3,0,8,10,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32808 : Forces 14 118 11 [1,3,0,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62287⟩, True.intro⟩, True.intro⟩, step62288⟩, True.intro⟩, step62289⟩, True.intro⟩, step62290⟩, step62291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62292 : Forces 14 118 12 [1,3,0,8,0,10,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step62293 : Forces 14 118 12 [1,3,11,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step62294 : Forces 14 118 12 [1,3,0,8,11,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step108062 : Forces 14 118 13 [1,3,0,8,0,10,9,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108063 : Forces 14 118 13 [1,3,12,8,0,10,9,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step108064 : Forces 14 118 13 [1,3,0,8,12,10,9,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step147383 : Forces 14 118 14 [1,3,0,8,0,10,9,11,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147384 : Forces 14 118 14 [1,3,13,8,0,10,9,11,6,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147385 : Forces 14 118 14 [1,3,0,8,13,10,9,11,6,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147386 : Forces 14 118 14 [1,3,0,8,0,10,9,11,6,12,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108065 : Forces 14 118 13 [1,3,0,8,0,10,9,11,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147384⟩, True.intro⟩, step147385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108066 : Forces 14 118 13 [1,3,0,8,0,10,9,11,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62295 : Forces 14 118 12 [1,3,0,8,0,10,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108063⟩, True.intro⟩, step108064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108065⟩, step108066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108067 : Forces 14 118 13 [1,3,0,8,0,10,9,0,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step147387 : Forces 14 118 14 [1,3,12,8,0,10,9,0,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step147388 : Forces 14 118 14 [1,3,12,8,13,10,9,0,6,11,0,5,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step147389 : Forces 14 118 14 [1,3,12,8,0,10,9,13,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147390 : Forces 14 118 14 [1,3,12,8,0,10,9,0,6,11,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step108068 : Forces 14 118 13 [1,3,12,8,0,10,9,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147388⟩, True.intro⟩, True.intro⟩, step147389⟩, True.intro⟩, True.intro⟩, step147390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108069 : Forces 14 118 13 [1,3,0,8,12,10,9,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step147391 : Forces 14 118 14 [1,3,0,8,0,10,9,12,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147392 : Forces 14 118 14 [1,3,13,8,0,10,9,12,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147393 : Forces 14 118 14 [1,3,0,8,13,10,9,12,6,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147394 : Forces 14 118 14 [1,3,0,8,0,10,9,12,6,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step108070 : Forces 14 118 13 [1,3,0,8,0,10,9,12,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147392⟩, True.intro⟩, step147393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108071 : Forces 14 118 13 [1,3,0,8,0,10,9,0,6,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62296 : Forces 14 118 12 [1,3,0,8,0,10,9,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108068⟩, True.intro⟩, step108069⟩, True.intro⟩, True.intro⟩, step108070⟩, True.intro⟩, True.intro⟩, step108071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108072 : Forces 14 118 13 [1,3,0,8,0,10,9,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108073 : Forces 14 118 13 [1,3,12,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147395 : Forces 14 118 14 [1,3,0,8,12,10,9,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147396 : Forces 14 118 14 [1,3,13,8,12,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147397 : Forces 14 118 14 [1,3,0,8,12,10,9,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147398 : Forces 14 118 14 [1,3,0,8,12,10,9,0,6,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step108074 : Forces 14 118 13 [1,3,0,8,12,10,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147397⟩, True.intro⟩, step147398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108075 : Forces 14 118 13 [1,3,0,8,0,10,9,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step108076 : Forces 14 118 13 [1,3,0,8,0,10,9,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62297 : Forces 14 118 12 [1,3,0,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108073⟩, True.intro⟩, step108074⟩, True.intro⟩, True.intro⟩, step108075⟩, True.intro⟩, step108076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32809 : Forces 14 118 11 [1,3,0,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62293⟩, True.intro⟩, step62294⟩, True.intro⟩, True.intro⟩, step62295⟩, True.intro⟩, step62296⟩, step62297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62298 : Forces 14 118 12 [1,3,0,8,0,0,9,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step62299 : Forces 14 118 12 [1,3,11,8,0,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step62300 : Forces 14 118 12 [1,3,0,8,11,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step108077 : Forces 14 118 13 [1,3,0,8,0,11,9,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108078 : Forces 14 118 13 [1,3,12,8,0,11,9,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108079 : Forces 14 118 13 [1,3,0,8,12,11,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step147399 : Forces 14 118 14 [1,3,0,8,0,11,9,10,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147400 : Forces 14 118 14 [1,3,13,8,0,11,9,10,6,12,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147401 : Forces 14 118 14 [1,3,0,8,13,11,9,10,6,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147402 : Forces 14 118 14 [1,3,0,8,0,11,9,10,6,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108080 : Forces 14 118 13 [1,3,0,8,0,11,9,10,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147400⟩, True.intro⟩, step147401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108081 : Forces 14 118 13 [1,3,0,8,0,11,9,10,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62301 : Forces 14 118 12 [1,3,0,8,0,11,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108078⟩, True.intro⟩, step108079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108080⟩, step108081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108082 : Forces 14 118 13 [1,3,0,8,0,0,9,10,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step108083 : Forces 14 118 13 [1,3,12,8,0,0,9,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108084 : Forces 14 118 13 [1,3,0,8,12,0,9,10,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step147403 : Forces 14 118 14 [1,3,0,8,0,12,9,10,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147404 : Forces 14 118 14 [1,3,13,8,0,12,9,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147405 : Forces 14 118 14 [1,3,0,8,13,12,9,10,6,11,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step147406 : Forces 14 118 14 [1,3,0,8,0,12,9,10,6,11,13,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step108085 : Forces 14 118 13 [1,3,0,8,0,12,9,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147404⟩, True.intro⟩, step147405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108086 : Forces 14 118 13 [1,3,0,8,0,0,9,10,6,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62302 : Forces 14 118 12 [1,3,0,8,0,0,9,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108083⟩, True.intro⟩, step108084⟩, step108085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62303 : Forces 14 118 12 [1,3,0,8,0,0,9,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32810 : Forces 14 118 11 [1,3,0,8,0,0,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62299⟩, True.intro⟩, step62300⟩, step62301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62302⟩, step62303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32811 : Forces 14 118 11 [1,3,0,8,0,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step62304 : Forces 14 118 12 [1,3,0,8,0,0,9,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step62305 : Forces 14 118 12 [1,3,11,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step108087 : Forces 14 118 13 [1,3,0,8,11,0,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108088 : Forces 14 118 13 [1,3,12,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step147407 : Forces 14 118 14 [1,3,0,8,11,12,9,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147408 : Forces 14 118 14 [1,3,13,8,11,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step147409 : Forces 14 118 14 [1,3,0,8,11,12,9,13,6,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step147410 : Forces 14 118 14 [1,3,0,8,11,12,9,0,6,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step108089 : Forces 14 118 13 [1,3,0,8,11,12,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147409⟩, True.intro⟩, step147410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147411 : Forces 14 118 14 [1,3,0,8,11,0,9,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147412 : Forces 14 118 14 [1,3,13,8,11,0,9,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step166971 : Forces 14 118 15 [1,3,0,8,11,13,9,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166972 : Forces 14 118 15 [1,3,14,8,11,13,9,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step166973 : Forces 14 118 15 [1,3,0,8,11,13,9,12,6,14,10,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step147413 : Forces 14 118 14 [1,3,0,8,11,13,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step166971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147414 : Forces 14 118 14 [1,3,0,8,11,0,9,12,6,13,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step108090 : Forces 14 118 13 [1,3,0,8,11,0,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147412⟩, True.intro⟩, True.intro⟩, step147413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108091 : Forces 14 118 13 [1,3,0,8,11,0,9,0,6,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x2e520e4c831439882c518828c2),(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step62306 : Forces 14 118 12 [1,3,0,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108088⟩, True.intro⟩, True.intro⟩, step108089⟩, True.intro⟩, step108090⟩, True.intro⟩, step108091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108092 : Forces 14 118 13 [1,3,0,8,0,11,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108093 : Forces 14 118 13 [1,3,12,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step108094 : Forces 14 118 13 [1,3,0,8,12,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step147415 : Forces 14 118 14 [1,3,0,8,0,11,9,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147416 : Forces 14 118 14 [1,3,13,8,0,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step147417 : Forces 14 118 14 [1,3,0,8,13,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147418 : Forces 14 118 14 [1,3,0,8,0,11,9,12,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step108095 : Forces 14 118 13 [1,3,0,8,0,11,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147416⟩, True.intro⟩, step147417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108096 : Forces 14 118 13 [1,3,0,8,0,11,9,0,6,12,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step62307 : Forces 14 118 12 [1,3,0,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108093⟩, True.intro⟩, step108094⟩, True.intro⟩, True.intro⟩, step108095⟩, True.intro⟩, step108096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62308 : Forces 14 118 12 [1,3,0,8,0,0,9,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step62309 : Forces 14 118 12 [1,3,0,8,0,0,9,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step32812 : Forces 14 118 11 [1,3,0,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step62304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62305⟩, True.intro⟩, step62306⟩, step62307⟩, True.intro⟩, step62308⟩, True.intro⟩, step62309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17540 : Forces 14 118 10 [1,3,0,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32807⟩, True.intro⟩, step32808⟩, step32809⟩, True.intro⟩, step32810⟩, True.intro⟩, step32811⟩, step32812⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
