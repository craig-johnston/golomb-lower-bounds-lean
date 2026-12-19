import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25022 : Forces 14 118 11 [1,6,0,8,0,4,9,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25023 : Forces 14 118 11 [1,6,10,8,0,4,9,0,0,0,0,2,3] [] Required := by
  refine priced 10004 [(267,p 0x6db6d529071283111ca40e51862883142),(1200,p 0xdb6aaa4a0e21061e3148),(133,p 0x1b5534c841c314a)] ?_
  decide +kernel

theorem step25024 : Forces 14 118 11 [1,6,0,8,10,4,9,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(380,p 0x6db6d5290712830941442083c618830c2),(126,p 0x6db6d52907128309414420834518828c2),(380,p 0x6db6d52507128308414420834518828c2),(1013,p 0x32aa64210)] ?_
  decide +kernel

theorem step25025 : Forces 14 118 11 [1,6,0,8,0,4,9,10,0,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x6db64a4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e25261e39482c418820c2),(1,p 0x36daa525025271e314824418820c2)] ?_
  decide +kernel

theorem step46424 : Forces 14 118 12 [1,6,0,8,0,4,9,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step46425 : Forces 14 118 12 [1,6,11,8,0,4,9,0,10,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x6d92949264a0e21061e3148)] ?_
  decide +kernel

theorem step46426 : Forces 14 118 12 [1,6,0,8,11,4,9,0,10,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step46427 : Forces 14 118 12 [1,6,0,8,0,4,9,11,10,0,0,2,3] [] Required := by
  refine priced 73 [(1,p 0x36d9aa48c520528e29462649483c618830c2),(2,p 0xdb65a92294822394824418820c2),(2,p 0xdb6529229481e394824418820c2),(4,p 0xdb6529229481e314824418820c2),(2,p 0x6db29491e314824418820c2)] ?_
  decide +kernel

theorem step84976 : Forces 14 118 13 [1,6,0,8,0,4,9,0,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step84977 : Forces 14 118 13 [1,6,12,8,0,4,9,0,10,11,0,2,3] [] Required := by
  refine priced 10002 [(476,p 0x1b356a1ab49529071283111ca40c51852882942),(953,p 0x1b356a2a4a0e21061e3148)] ?_
  decide +kernel

theorem step84978 : Forces 14 118 13 [1,6,0,8,12,4,9,0,10,11,0,2,3] [] Required := by
  refine priced 82 [(3,p 0xd9ab50d5a4a94838a418420a34618830c2),(1,p 0xd9ab50d5a4a94838a418420a34418820c2),(2,p 0x6cd5a86ad254941c4a0c2c418820c2),(4,p 0x6cd5a85ad254941c4a0c24418820c2)] ?_
  decide +kernel

theorem step84979 : Forces 14 118 13 [1,6,0,8,0,4,9,12,10,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84980 : Forces 14 118 13 [1,6,0,8,0,4,9,0,10,11,12,2,3] [] Required := by
  refine priced 82 [(3,p 0x2a520e290622394834618830c2),(1,p 0x2a520e290622394834418820c2),(2,p 0x2a4a0e25061e39482c418820c2),(4,p 0x2a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step46428 : Forces 14 118 12 [1,6,0,8,0,4,9,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step84976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84977⟩, True.intro⟩, step84978⟩, True.intro⟩, True.intro⟩, step84979⟩, True.intro⟩, True.intro⟩, step84980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46429 : Forces 14 118 12 [1,6,0,8,0,4,9,0,10,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25026 : Forces 14 118 11 [1,6,0,8,0,4,9,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46425⟩, True.intro⟩, step46426⟩, True.intro⟩, True.intro⟩, step46427⟩, True.intro⟩, step46428⟩, step46429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46430 : Forces 14 118 12 [1,6,0,8,0,4,9,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step46431 : Forces 14 118 12 [1,6,11,8,0,4,9,0,0,10,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step46432 : Forces 14 118 12 [1,6,0,8,11,4,9,0,0,10,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a36b948389418420a34518828c2),(1,p 0xd9ab51554941c420c24418820c2)] ?_
  decide +kernel

theorem step46433 : Forces 14 118 12 [1,6,0,8,0,4,9,11,0,10,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step46434 : Forces 14 118 12 [1,6,0,8,0,4,9,0,11,10,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad435692a520e290622394834518828c2),(435,p 0x366ad431692a4a0e25061e39482c418820c2),(434,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46435 : Forces 14 118 12 [1,6,0,8,0,4,9,0,0,10,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25027 : Forces 14 118 11 [1,6,0,8,0,4,9,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46431⟩, True.intro⟩, step46432⟩, True.intro⟩, True.intro⟩, step46433⟩, step46434⟩, True.intro⟩, step46435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25028 : Forces 14 118 11 [1,6,0,8,0,4,9,0,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e394824418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step13260 : Forces 14 118 10 [1,6,0,8,0,4,9,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25023⟩, True.intro⟩, step25024⟩, True.intro⟩, True.intro⟩, step25025⟩, step25026⟩, step25027⟩, step25028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25029 : Forces 14 118 11 [1,6,0,8,0,4,0,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25030 : Forces 14 118 11 [1,6,10,8,0,4,0,9,0,0,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b6d529282641cc3c62902946),(666,p 0xdb6a94941320e61e3148),(667,p 0xdaaa9294111ce61a3148)] ?_
  decide +kernel

theorem step25031 : Forces 14 118 11 [1,6,0,8,10,4,0,9,0,0,0,2,3] [] Required := by
  refine priced 204 [(13,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6ca4a0992730839441c834618830c2),(1,p 0x6db6ca4a0990730839439c834618830c2),(6,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step25032 : Forces 14 118 11 [1,6,0,8,0,4,10,9,0,0,0,2,3] [] Required := by
  refine priced 10002 [(108,p 0x6db6cd4a0524e29262641483c618830c2),(215,p 0x6db5ca4a04a4e25262239482c418820c2),(107,p 0x6db5ca4a04a4e252622394824418820c2),(215,p 0x6db54a4a04a4e252622394824418820c2),(645,p 0x6db54a4a04a4e25261e314824418820c2),(108,p 0x6db5494a04a4e25261e314824418820c2),(107,p 0x36daa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step46436 : Forces 14 118 12 [1,6,0,8,0,4,0,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step46437 : Forces 14 118 12 [1,6,11,8,0,4,0,9,10,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step46438 : Forces 14 118 12 [1,6,0,8,11,4,0,9,10,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step84981 : Forces 14 118 13 [1,6,0,8,0,4,11,9,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84982 : Forces 14 118 13 [1,6,12,8,0,4,11,9,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step84983 : Forces 14 118 13 [1,6,0,8,12,4,11,9,10,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step84984 : Forces 14 118 13 [1,6,0,8,0,4,11,9,10,12,0,2,3] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step132060 : Forces 14 118 14 [1,6,0,8,0,4,11,9,10,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step132061 : Forces 14 118 14 [1,6,13,8,0,4,11,9,10,0,12,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step132062 : Forces 14 118 14 [1,6,0,8,13,4,11,9,10,0,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step132063 : Forces 14 118 14 [1,6,0,8,0,4,11,9,10,13,12,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step84985 : Forces 14 118 13 [1,6,0,8,0,4,11,9,10,0,12,2,3] [] Required := by
  refine splitGap ?_ step132060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132061⟩, True.intro⟩, step132062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46439 : Forces 14 118 12 [1,6,0,8,0,4,11,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84982⟩, True.intro⟩, step84983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84984⟩, step84985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46440 : Forces 14 118 12 [1,6,0,8,0,4,0,9,10,11,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x366ad435691ab41528e626414834618830c2),(209,p 0x366ad435691ab41528e622394834618830c2),(833,p 0xd9ab51320e61e314824418820c2)] ?_
  decide +kernel

theorem step84986 : Forces 14 118 13 [1,6,0,8,0,4,0,9,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step84987 : Forces 14 118 13 [1,6,12,8,0,4,0,9,10,0,11,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step84988 : Forces 14 118 13 [1,6,0,8,12,4,0,9,10,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step84989 : Forces 14 118 13 [1,6,0,8,0,4,12,9,10,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step84990 : Forces 14 118 13 [1,6,0,8,0,4,0,9,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step46441 : Forces 14 118 12 [1,6,0,8,0,4,0,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step84986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84987⟩, True.intro⟩, step84988⟩, True.intro⟩, step84989⟩, True.intro⟩, True.intro⟩, step84990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25033 : Forces 14 118 11 [1,6,0,8,0,4,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46437⟩, True.intro⟩, step46438⟩, True.intro⟩, step46439⟩, True.intro⟩, True.intro⟩, step46440⟩, step46441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25034 : Forces 14 118 11 [1,6,0,8,0,4,0,9,0,10,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step46442 : Forces 14 118 12 [1,6,0,8,0,4,0,9,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step46443 : Forces 14 118 12 [1,6,11,8,0,4,0,9,0,0,10,2,3] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step46444 : Forces 14 118 12 [1,6,0,8,11,4,0,9,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46445 : Forces 14 118 12 [1,6,0,8,0,4,11,9,0,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step132064 : Forces 14 118 14 [1,6,0,8,0,4,0,9,11,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132065 : Forces 14 118 14 [1,6,13,8,0,4,0,9,11,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step160226 : Forces 14 118 15 [1,6,0,8,13,4,0,9,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160227 : Forces 14 118 15 [1,6,14,8,13,4,0,9,11,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step180573 : Forces 14 118 17 [1,6,0,8,13,4,14,9,11,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180574 : Forces 14 118 17 [1,6,16,8,13,4,14,9,11,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step180575 : Forces 14 118 17 [1,6,0,8,13,4,14,9,11,16,10,2,3] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step173487 : Forces 14 118 16 [1,6,0,8,13,4,14,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step180573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160228 : Forces 14 118 15 [1,6,0,8,13,4,14,9,11,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173487
  decide +kernel

theorem step160229 : Forces 14 118 15 [1,6,0,8,13,4,0,9,11,14,10,2,3] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step132066 : Forces 14 118 14 [1,6,0,8,13,4,0,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step160226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160228⟩, True.intro⟩, True.intro⟩, step160229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160230 : Forces 14 118 15 [1,6,0,8,0,4,13,9,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160231 : Forces 14 118 15 [1,6,14,8,0,4,13,9,11,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step160232 : Forces 14 118 15 [1,6,0,8,14,4,13,9,11,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step160233 : Forces 14 118 15 [1,6,0,8,0,4,13,9,11,14,10,2,3] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step132067 : Forces 14 118 14 [1,6,0,8,0,4,13,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step160230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160231⟩, True.intro⟩, step160232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132068 : Forces 14 118 14 [1,6,0,8,0,4,0,9,11,13,10,2,3] [] Required := by
  refine priced 10001 [(19,p 0x1524e62649483c618830c2),(651,p 0x1524e622394834518828c2),(10,p 0x1324e61e39482c418820c2),(19,p 0x1324e61e314824418820c2),(349,p 0x1320e61e314824418820c2),(142,p 0x1320e61a314824418820c2),(19,p 0x1320e616294824418820c2),(113,p 0x39ce)] ?_
  decide +kernel

theorem step84991 : Forces 14 118 13 [1,6,0,8,0,4,0,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step132064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132065⟩, True.intro⟩, step132066⟩, True.intro⟩, step132067⟩, True.intro⟩, True.intro⟩, step132068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46446 : Forces 14 118 12 [1,6,0,8,0,4,0,9,11,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step84991
  decide +kernel

theorem step46447 : Forces 14 118 12 [1,6,0,8,0,4,0,9,0,11,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step25035 : Forces 14 118 11 [1,6,0,8,0,4,0,9,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step46442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46443⟩, True.intro⟩, step46444⟩, True.intro⟩, step46445⟩, True.intro⟩, step46446⟩, step46447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13261 : Forces 14 118 10 [1,6,0,8,0,4,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25030⟩, True.intro⟩, step25031⟩, True.intro⟩, step25032⟩, True.intro⟩, step25033⟩, step25034⟩, step25035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25036 : Forces 14 118 11 [1,6,0,8,0,4,0,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step46448 : Forces 14 118 12 [1,6,10,8,0,4,0,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step46449 : Forces 14 118 12 [1,6,10,8,11,4,0,0,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step46450 : Forces 14 118 12 [1,6,10,8,0,4,11,0,9,0,0,2,3] [] Required := by
  refine priced 10002 [(303,p 0x36d9aa49529071483111ca40c51862883142),(758,p 0x6db29492a4a0e21061e3148),(454,p 0x6d9294926420e21061a3148),(152,p 0x6d5294926420e21061a2948)] ?_
  decide +kernel

theorem step46451 : Forces 14 118 12 [1,6,10,8,0,4,0,11,9,0,0,2,3] [] Required := by
  refine priced 10001 [(357,p 0x36d9aa48b520a9273111ca40c51862883142),(714,p 0x6d9294914a41320e61a3148),(358,p 0x6d9294914a41120e61a3148),(357,p 0x36a94a49120e61a2948)] ?_
  decide +kernel

theorem step84992 : Forces 14 118 13 [1,6,10,8,0,4,0,0,9,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step84993 : Forces 14 118 13 [1,6,10,8,12,4,0,0,9,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step84994 : Forces 14 118 13 [1,6,10,8,0,4,12,0,9,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step84995 : Forces 14 118 13 [1,6,10,8,0,4,0,12,9,11,0,2,3] [] Required := by
  refine priced 5000 [(263,p 0x1b356a1ab48b5a0a9473111ca40c51862883142),(395,p 0xd9ab51320e61a3148)] ?_
  decide +kernel

theorem step84996 : Forces 14 118 13 [1,6,10,8,0,4,0,0,9,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46452 : Forces 14 118 12 [1,6,10,8,0,4,0,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step84992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84993⟩, True.intro⟩, step84994⟩, step84995⟩, True.intro⟩, True.intro⟩, step84996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46453 : Forces 14 118 12 [1,6,10,8,0,4,0,0,9,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25037 : Forces 14 118 11 [1,6,10,8,0,4,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46449⟩, True.intro⟩, step46450⟩, step46451⟩, True.intro⟩, step46452⟩, step46453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25038 : Forces 14 118 11 [1,6,0,8,10,4,0,0,9,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x6db354932a92730939441c834618830c2),(227,p 0x6db35492ea92730839439c834518828c2),(227,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step46454 : Forces 14 118 12 [1,6,0,8,0,4,10,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step84997 : Forces 14 118 13 [1,6,11,8,0,4,10,0,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step84998 : Forces 14 118 13 [1,6,11,8,12,4,10,0,9,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step84999 : Forces 14 118 13 [1,6,11,8,0,4,10,12,9,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step132069 : Forces 14 118 14 [1,6,11,8,0,4,10,0,9,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step132070 : Forces 14 118 14 [1,6,11,8,13,4,10,0,9,12,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step132071 : Forces 14 118 14 [1,6,11,8,0,4,10,13,9,12,0,2,3] [] Required := by
  refine priced 10002 [(357,p 0x1b356a1ab4911ca40c51862883142),(357,p 0x366ad42d691e3148),(715,p 0x1b356a1e3148)] ?_
  decide +kernel

theorem step132072 : Forces 14 118 14 [1,6,11,8,0,4,10,0,9,12,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85000 : Forces 14 118 13 [1,6,11,8,0,4,10,0,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step132069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132070⟩, True.intro⟩, True.intro⟩, step132071⟩, True.intro⟩, True.intro⟩, step132072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85001 : Forces 14 118 13 [1,6,11,8,0,4,10,0,9,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46455 : Forces 14 118 12 [1,6,11,8,0,4,10,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step84997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84998⟩, True.intro⟩, True.intro⟩, step84999⟩, True.intro⟩, step85000⟩, step85001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46456 : Forces 14 118 12 [1,6,0,8,11,4,10,0,9,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step85002 : Forces 14 118 13 [1,6,0,8,0,4,10,11,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step85003 : Forces 14 118 13 [1,6,12,8,0,4,10,11,9,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step85004 : Forces 14 118 13 [1,6,0,8,12,4,10,11,9,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step85005 : Forces 14 118 13 [1,6,0,8,0,4,10,11,9,12,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step85006 : Forces 14 118 13 [1,6,0,8,0,4,10,11,9,0,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step46457 : Forces 14 118 12 [1,6,0,8,0,4,10,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step85002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85003⟩, True.intro⟩, step85004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85005⟩, step85006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85007 : Forces 14 118 13 [1,6,0,8,0,4,10,0,9,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85008 : Forces 14 118 13 [1,6,12,8,0,4,10,0,9,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step85009 : Forces 14 118 13 [1,6,0,8,12,4,10,0,9,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step85010 : Forces 14 118 13 [1,6,0,8,0,4,10,12,9,11,0,2,3] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step85011 : Forces 14 118 13 [1,6,0,8,0,4,10,0,9,11,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step46458 : Forces 14 118 12 [1,6,0,8,0,4,10,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step85007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85008⟩, True.intro⟩, step85009⟩, True.intro⟩, True.intro⟩, step85010⟩, True.intro⟩, True.intro⟩, step85011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85012 : Forces 14 118 13 [1,6,0,8,0,4,10,0,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85013 : Forces 14 118 13 [1,6,12,8,0,4,10,0,9,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0xb94a49321071a2948),(1,p 0x2e52924c841c314a),(1,p 0x14a508420314a),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step85014 : Forces 14 118 13 [1,6,0,8,12,4,10,0,9,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step85015 : Forces 14 118 13 [1,6,0,8,0,4,10,12,9,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0x36629229482239482c418820c2),(1,p 0x1b29491e314824418820c2)] ?_
  decide +kernel

theorem step85016 : Forces 14 118 13 [1,6,0,8,0,4,10,0,9,12,11,2,3] [] Required := by
  refine priced 82 [(3,p 0x2a520e290622394834618830c2),(1,p 0x2a520e290622394834418820c2),(2,p 0x2a4a0e25061e39482c418820c2),(4,p 0x2a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step46459 : Forces 14 118 12 [1,6,0,8,0,4,10,0,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step85012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85013⟩, True.intro⟩, step85014⟩, True.intro⟩, True.intro⟩, step85015⟩, True.intro⟩, step85016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25039 : Forces 14 118 11 [1,6,0,8,0,4,10,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46455⟩, True.intro⟩, step46456⟩, True.intro⟩, True.intro⟩, step46457⟩, True.intro⟩, step46458⟩, step46459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46460 : Forces 14 118 12 [1,6,0,8,0,4,0,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step46461 : Forces 14 118 12 [1,6,11,8,0,4,0,10,9,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step46462 : Forces 14 118 12 [1,6,0,8,11,4,0,10,9,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step85017 : Forces 14 118 13 [1,6,0,8,0,4,11,10,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step85018 : Forces 14 118 13 [1,6,12,8,0,4,11,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step85019 : Forces 14 118 13 [1,6,0,8,12,4,11,10,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step85020 : Forces 14 118 13 [1,6,0,8,0,4,11,10,9,12,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step132073 : Forces 14 118 14 [1,6,0,8,0,4,11,10,9,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step132074 : Forces 14 118 14 [1,6,13,8,0,4,11,10,9,0,12,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step132075 : Forces 14 118 14 [1,6,0,8,13,4,11,10,9,0,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step132076 : Forces 14 118 14 [1,6,0,8,0,4,11,10,9,13,12,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step85021 : Forces 14 118 13 [1,6,0,8,0,4,11,10,9,0,12,2,3] [] Required := by
  refine splitGap ?_ step132073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132074⟩, True.intro⟩, step132075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46463 : Forces 14 118 12 [1,6,0,8,0,4,11,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step85017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85018⟩, True.intro⟩, step85019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85020⟩, step85021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85022 : Forces 14 118 13 [1,6,0,8,0,4,0,10,9,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step85023 : Forces 14 118 13 [1,6,12,8,0,4,0,10,9,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step85024 : Forces 14 118 13 [1,6,0,8,12,4,0,10,9,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step85025 : Forces 14 118 13 [1,6,0,8,0,4,12,10,9,11,0,2,3] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step85026 : Forces 14 118 13 [1,6,0,8,0,4,0,10,9,11,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step46464 : Forces 14 118 12 [1,6,0,8,0,4,0,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step85022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85023⟩, True.intro⟩, step85024⟩, True.intro⟩, step85025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85027 : Forces 14 118 13 [1,6,0,8,0,4,0,10,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step85028 : Forces 14 118 13 [1,6,12,8,0,4,0,10,9,0,11,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step85029 : Forces 14 118 13 [1,6,0,8,12,4,0,10,9,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step85030 : Forces 14 118 13 [1,6,0,8,0,4,12,10,9,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step85031 : Forces 14 118 13 [1,6,0,8,0,4,0,10,9,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step46465 : Forces 14 118 12 [1,6,0,8,0,4,0,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step85027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85028⟩, True.intro⟩, step85029⟩, True.intro⟩, step85030⟩, True.intro⟩, True.intro⟩, step85031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25040 : Forces 14 118 11 [1,6,0,8,0,4,0,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46461⟩, True.intro⟩, step46462⟩, True.intro⟩, step46463⟩, True.intro⟩, True.intro⟩, step46464⟩, step46465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46466 : Forces 14 118 12 [1,6,0,8,0,4,0,0,9,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step46467 : Forces 14 118 12 [1,6,11,8,0,4,0,0,9,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step46468 : Forces 14 118 12 [1,6,0,8,11,4,0,0,9,10,0,2,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step85032 : Forces 14 118 13 [1,6,0,8,0,4,11,0,9,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85033 : Forces 14 118 13 [1,6,12,8,0,4,11,0,9,10,0,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step85034 : Forces 14 118 13 [1,6,0,8,12,4,11,0,9,10,0,2,3] [] Required := by
  refine priced 82 [(3,p 0xd9ab50d5a4a94838a418420a34618830c2),(1,p 0xd9ab50d5a4a94838a418420a34418820c2),(2,p 0x6cd5a86ad254941c4a0c2c418820c2),(4,p 0x6cd5a85ad254941c4a0c24418820c2)] ?_
  decide +kernel

theorem step85035 : Forces 14 118 13 [1,6,0,8,0,4,11,12,9,10,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step85036 : Forces 14 118 13 [1,6,0,8,0,4,11,0,9,10,12,2,3] [] Required := by
  refine priced 82 [(3,p 0x2a520e290622394834618830c2),(1,p 0x2a520e290622394834418820c2),(2,p 0x2a4a0e25061e39482c418820c2),(4,p 0x2a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step46469 : Forces 14 118 12 [1,6,0,8,0,4,11,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step85032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85033⟩, True.intro⟩, step85034⟩, True.intro⟩, True.intro⟩, step85035⟩, True.intro⟩, True.intro⟩, step85036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46470 : Forces 14 118 12 [1,6,0,8,0,4,0,11,9,10,0,2,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad4356918b41528e622394834618830c2),(555,p 0x1b356a16b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step46471 : Forces 14 118 12 [1,6,0,8,0,4,0,0,9,10,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step25041 : Forces 14 118 11 [1,6,0,8,0,4,0,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step46466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46467⟩, True.intro⟩, step46468⟩, True.intro⟩, step46469⟩, step46470⟩, True.intro⟩, True.intro⟩, step46471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46472 : Forces 14 118 12 [1,6,0,8,0,4,0,0,9,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step46473 : Forces 14 118 12 [1,6,11,8,0,4,0,0,9,0,10,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x3652924d120e61a3148),(1666,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step46474 : Forces 14 118 12 [1,6,0,8,11,4,0,0,9,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46475 : Forces 14 118 12 [1,6,0,8,0,4,11,0,9,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step132077 : Forces 14 118 14 [1,6,0,8,0,4,0,11,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132078 : Forces 14 118 14 [1,6,13,8,0,4,0,11,9,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step160234 : Forces 14 118 15 [1,6,0,8,13,4,0,11,9,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160235 : Forces 14 118 15 [1,6,14,8,13,4,0,11,9,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step160236 : Forces 14 118 15 [1,6,0,8,13,4,14,11,9,0,10,2,3] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step160237 : Forces 14 118 15 [1,6,0,8,13,4,0,11,9,14,10,2,3] [] Required := by
  refine priced 9998 [(417,p 0xa92730939441c834618830c2),(416,p 0x992730839441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step132079 : Forces 14 118 14 [1,6,0,8,13,4,0,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step160234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160236⟩, True.intro⟩, True.intro⟩, step160237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160238 : Forces 14 118 15 [1,6,0,8,0,4,13,11,9,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160239 : Forces 14 118 15 [1,6,14,8,0,4,13,11,9,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step180576 : Forces 14 118 17 [1,6,0,8,14,4,13,11,9,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180577 : Forces 14 118 17 [1,6,16,8,14,4,13,11,9,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step180578 : Forces 14 118 17 [1,6,0,8,14,4,13,11,9,16,10,2,3] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step173488 : Forces 14 118 16 [1,6,0,8,14,4,13,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step180576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160240 : Forces 14 118 15 [1,6,0,8,14,4,13,11,9,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173488
  decide +kernel

theorem step160241 : Forces 14 118 15 [1,6,0,8,0,4,13,11,9,14,10,2,3] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step132080 : Forces 14 118 14 [1,6,0,8,0,4,13,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step160238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160239⟩, True.intro⟩, step160240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132081 : Forces 14 118 14 [1,6,0,8,0,4,0,11,9,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step85037 : Forces 14 118 13 [1,6,0,8,0,4,0,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step132077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132078⟩, True.intro⟩, step132079⟩, True.intro⟩, step132080⟩, True.intro⟩, True.intro⟩, step132081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46476 : Forces 14 118 12 [1,6,0,8,0,4,0,11,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85037
  decide +kernel

theorem step46477 : Forces 14 118 12 [1,6,0,8,0,4,0,0,9,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step25042 : Forces 14 118 11 [1,6,0,8,0,4,0,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step46472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46473⟩, True.intro⟩, step46474⟩, True.intro⟩, step46475⟩, step46476⟩, True.intro⟩, step46477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13262 : Forces 14 118 10 [1,6,0,8,0,4,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25037⟩, True.intro⟩, step25038⟩, True.intro⟩, step25039⟩, step25040⟩, True.intro⟩, step25041⟩, step25042⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
