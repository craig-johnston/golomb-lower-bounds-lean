import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20257 : Forces 14 118 10 [1,6,0,4,0,0,8,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step20258 : Forces 14 118 10 [1,6,9,4,0,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x36aaa990838f3462902946),(2,p 0x1b5554c841c7962948),(1,p 0x1955344841c7962948)] ?_
  decide +kernel

theorem step20259 : Forces 14 118 10 [1,6,0,4,9,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xdb6dae520e4c8314418834518828c2),(527,p 0xdb6caa4a0e44831439882c518828c2),(526,p 0x2d6b264210)] ?_
  decide +kernel

theorem step37506 : Forces 14 118 11 [1,6,0,4,0,9,8,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37507 : Forces 14 118 11 [1,6,10,4,0,9,8,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step37508 : Forces 14 118 11 [1,6,0,4,10,9,8,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step70546 : Forces 14 118 12 [1,6,0,4,0,9,8,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step70547 : Forces 14 118 12 [1,6,11,4,0,9,8,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step70548 : Forces 14 118 12 [1,6,0,4,11,9,8,10,0,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0xdb6b94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step117063 : Forces 14 118 13 [1,6,0,4,0,9,8,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117064 : Forces 14 118 13 [1,6,12,4,0,9,8,10,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step117065 : Forces 14 118 13 [1,6,0,4,12,9,8,10,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152132 : Forces 14 118 14 [1,6,0,4,0,9,8,10,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152133 : Forces 14 118 14 [1,6,13,4,0,9,8,10,11,12,0,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step152134 : Forces 14 118 14 [1,6,0,4,13,9,8,10,11,12,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step152135 : Forces 14 118 14 [1,6,0,4,0,9,8,10,11,12,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step117066 : Forces 14 118 13 [1,6,0,4,0,9,8,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step152132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152133⟩, True.intro⟩, step152134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117067 : Forces 14 118 13 [1,6,0,4,0,9,8,10,11,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70549 : Forces 14 118 12 [1,6,0,4,0,9,8,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step117063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117064⟩, True.intro⟩, step117065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117066⟩, step117067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117068 : Forces 14 118 13 [1,6,0,4,0,9,8,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117069 : Forces 14 118 13 [1,6,12,4,0,9,8,10,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step117070 : Forces 14 118 13 [1,6,0,4,12,9,8,10,0,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step152136 : Forces 14 118 14 [1,6,0,4,0,9,8,10,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152137 : Forces 14 118 14 [1,6,13,4,0,9,8,10,12,11,0,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step152138 : Forces 14 118 14 [1,6,0,4,13,9,8,10,12,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step152139 : Forces 14 118 14 [1,6,0,4,0,9,8,10,12,11,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step117071 : Forces 14 118 13 [1,6,0,4,0,9,8,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step152136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152137⟩, True.intro⟩, step152138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117072 : Forces 14 118 13 [1,6,0,4,0,9,8,10,0,11,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70550 : Forces 14 118 12 [1,6,0,4,0,9,8,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step117068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117069⟩, True.intro⟩, step117070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117071⟩, True.intro⟩, step117072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117073 : Forces 14 118 13 [1,6,0,4,0,9,8,10,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117074 : Forces 14 118 13 [1,6,12,4,0,9,8,10,0,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117075 : Forces 14 118 13 [1,6,0,4,12,9,8,10,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152140 : Forces 14 118 14 [1,6,0,4,0,9,8,10,12,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152141 : Forces 14 118 14 [1,6,13,4,0,9,8,10,12,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step152142 : Forces 14 118 14 [1,6,0,4,13,9,8,10,12,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step152143 : Forces 14 118 14 [1,6,0,4,0,9,8,10,12,13,11,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step117076 : Forces 14 118 13 [1,6,0,4,0,9,8,10,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step152140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152141⟩, True.intro⟩, step152142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117077 : Forces 14 118 13 [1,6,0,4,0,9,8,10,0,12,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step70551 : Forces 14 118 12 [1,6,0,4,0,9,8,10,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step117073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117074⟩, True.intro⟩, step117075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117076⟩, step117077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37509 : Forces 14 118 11 [1,6,0,4,0,9,8,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70547⟩, True.intro⟩, step70548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70549⟩, step70550⟩, step70551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70552 : Forces 14 118 12 [1,6,0,4,0,9,8,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70553 : Forces 14 118 12 [1,6,11,4,0,9,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step70554 : Forces 14 118 12 [1,6,0,4,11,9,8,0,10,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step117078 : Forces 14 118 13 [1,6,0,4,0,9,8,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117079 : Forces 14 118 13 [1,6,12,4,0,9,8,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117080 : Forces 14 118 13 [1,6,0,4,12,9,8,11,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152144 : Forces 14 118 14 [1,6,0,4,0,9,8,11,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152145 : Forces 14 118 14 [1,6,13,4,0,9,8,11,10,12,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step152146 : Forces 14 118 14 [1,6,0,4,13,9,8,11,10,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step152147 : Forces 14 118 14 [1,6,0,4,0,9,8,11,10,12,13,3,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step117081 : Forces 14 118 13 [1,6,0,4,0,9,8,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step152144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152145⟩, True.intro⟩, step152146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117082 : Forces 14 118 13 [1,6,0,4,0,9,8,11,10,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70555 : Forces 14 118 12 [1,6,0,4,0,9,8,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step117078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117079⟩, True.intro⟩, step117080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117081⟩, step117082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117083 : Forces 14 118 13 [1,6,0,4,0,9,8,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117084 : Forces 14 118 13 [1,6,12,4,0,9,8,0,10,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454941c420c3c62902946)] ?_
  decide +kernel

theorem step117085 : Forces 14 118 13 [1,6,0,4,12,9,8,0,10,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step152148 : Forces 14 118 14 [1,6,0,4,0,9,8,12,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152149 : Forces 14 118 14 [1,6,13,4,0,9,8,12,10,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step152150 : Forces 14 118 14 [1,6,0,4,13,9,8,12,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step152151 : Forces 14 118 14 [1,6,0,4,0,9,8,12,10,11,13,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step117086 : Forces 14 118 13 [1,6,0,4,0,9,8,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step152148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152149⟩, True.intro⟩, step152150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117087 : Forces 14 118 13 [1,6,0,4,0,9,8,0,10,11,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70556 : Forces 14 118 12 [1,6,0,4,0,9,8,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step117083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117084⟩, True.intro⟩, step117085⟩, True.intro⟩, True.intro⟩, step117086⟩, True.intro⟩, True.intro⟩, step117087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117088 : Forces 14 118 13 [1,6,0,4,0,9,8,0,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117089 : Forces 14 118 13 [1,6,12,4,0,9,8,0,10,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117090 : Forces 14 118 13 [1,6,0,4,12,9,8,0,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152152 : Forces 14 118 14 [1,6,0,4,0,9,8,12,10,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152153 : Forces 14 118 14 [1,6,13,4,0,9,8,12,10,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step152154 : Forces 14 118 14 [1,6,0,4,13,9,8,12,10,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step152155 : Forces 14 118 14 [1,6,0,4,0,9,8,12,10,13,11,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step117091 : Forces 14 118 13 [1,6,0,4,0,9,8,12,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step152152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152153⟩, True.intro⟩, step152154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117092 : Forces 14 118 13 [1,6,0,4,0,9,8,0,10,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70557 : Forces 14 118 12 [1,6,0,4,0,9,8,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step117088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117089⟩, True.intro⟩, step117090⟩, True.intro⟩, True.intro⟩, step117091⟩, True.intro⟩, step117092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37510 : Forces 14 118 11 [1,6,0,4,0,9,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70553⟩, True.intro⟩, step70554⟩, True.intro⟩, True.intro⟩, step70555⟩, True.intro⟩, step70556⟩, step70557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70558 : Forces 14 118 12 [1,6,0,4,0,9,8,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70559 : Forces 14 118 12 [1,6,11,4,0,9,8,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step70560 : Forces 14 118 12 [1,6,0,4,11,9,8,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step117093 : Forces 14 118 13 [1,6,0,4,0,9,8,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117094 : Forces 14 118 13 [1,6,12,4,0,9,8,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117095 : Forces 14 118 13 [1,6,0,4,12,9,8,11,0,10,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step152156 : Forces 14 118 14 [1,6,0,4,0,9,8,11,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152157 : Forces 14 118 14 [1,6,13,4,0,9,8,11,12,10,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step152158 : Forces 14 118 14 [1,6,0,4,13,9,8,11,12,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step152159 : Forces 14 118 14 [1,6,0,4,0,9,8,11,12,10,13,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step117096 : Forces 14 118 13 [1,6,0,4,0,9,8,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step152156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152157⟩, True.intro⟩, step152158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117097 : Forces 14 118 13 [1,6,0,4,0,9,8,11,0,10,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70561 : Forces 14 118 12 [1,6,0,4,0,9,8,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step117093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117094⟩, True.intro⟩, step117095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117096⟩, True.intro⟩, step117097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117098 : Forces 14 118 13 [1,6,0,4,0,9,8,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117099 : Forces 14 118 13 [1,6,12,4,0,9,8,0,11,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454941c420c3c62902946)] ?_
  decide +kernel

theorem step117100 : Forces 14 118 13 [1,6,0,4,12,9,8,0,11,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step152160 : Forces 14 118 14 [1,6,0,4,0,9,8,12,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152161 : Forces 14 118 14 [1,6,13,4,0,9,8,12,11,10,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step152162 : Forces 14 118 14 [1,6,0,4,13,9,8,12,11,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step152163 : Forces 14 118 14 [1,6,0,4,0,9,8,12,11,10,13,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step117101 : Forces 14 118 13 [1,6,0,4,0,9,8,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step152160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152161⟩, True.intro⟩, step152162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117102 : Forces 14 118 13 [1,6,0,4,0,9,8,0,11,10,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70562 : Forces 14 118 12 [1,6,0,4,0,9,8,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step117098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117099⟩, True.intro⟩, step117100⟩, True.intro⟩, True.intro⟩, step117101⟩, True.intro⟩, True.intro⟩, step117102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70563 : Forces 14 118 12 [1,6,0,4,0,9,8,0,0,10,11,3,2] [] Required := by
  refine priced 20 [(2,p 0xdaa4a0e21061e39482c418820c2),(1,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step37511 : Forces 14 118 11 [1,6,0,4,0,9,8,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70559⟩, True.intro⟩, step70560⟩, True.intro⟩, True.intro⟩, step70561⟩, step70562⟩, True.intro⟩, step70563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70564 : Forces 14 118 12 [1,6,0,4,0,9,8,0,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70565 : Forces 14 118 12 [1,6,11,4,0,9,8,0,0,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70566 : Forces 14 118 12 [1,6,0,4,11,9,8,0,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117103 : Forces 14 118 13 [1,6,0,4,0,9,8,11,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117104 : Forces 14 118 13 [1,6,12,4,0,9,8,11,0,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117105 : Forces 14 118 13 [1,6,0,4,12,9,8,11,0,0,10,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b5ca4a04a4e24418820c2),(834,p 0x1b5494a04a4e24418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step169395 : Forces 14 118 15 [1,6,0,4,0,9,8,11,12,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169396 : Forces 14 118 15 [1,6,14,4,0,9,8,11,12,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step169397 : Forces 14 118 15 [1,6,0,4,14,9,8,11,12,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step169398 : Forces 14 118 15 [1,6,0,4,0,9,8,11,12,14,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step152164 : Forces 14 118 14 [1,6,0,4,0,9,8,11,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step169395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169396⟩, True.intro⟩, step169397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117106 : Forces 14 118 13 [1,6,0,4,0,9,8,11,12,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152164
  decide +kernel

theorem step117107 : Forces 14 118 13 [1,6,0,4,0,9,8,11,0,12,10,3,2] [] Required := by
  refine priced 10002 [(833,p 0x2e525025271e314824418820c2),(834,p 0x2a4a5025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step70567 : Forces 14 118 12 [1,6,0,4,0,9,8,11,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step117103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117104⟩, True.intro⟩, step117105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117106⟩, step117107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117108 : Forces 14 118 13 [1,6,0,4,0,9,8,0,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117109 : Forces 14 118 13 [1,6,12,4,0,9,8,0,11,0,10,3,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa495250712830f1ca40c51852882942),(1333,p 0x2a52924c841c314a),(667,p 0xa94a489420294a)] ?_
  decide +kernel

theorem step117110 : Forces 14 118 13 [1,6,0,4,12,9,8,0,11,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a34518828c2),(1,p 0xa5284210),(1,p 0x4210)] ?_
  decide +kernel

theorem step169399 : Forces 14 118 15 [1,6,0,4,0,9,8,12,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169400 : Forces 14 118 15 [1,6,14,4,0,9,8,12,11,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step169401 : Forces 14 118 15 [1,6,0,4,14,9,8,12,11,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step169402 : Forces 14 118 15 [1,6,0,4,0,9,8,12,11,14,10,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step152165 : Forces 14 118 14 [1,6,0,4,0,9,8,12,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step169399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169400⟩, True.intro⟩, step169401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117111 : Forces 14 118 13 [1,6,0,4,0,9,8,12,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152165
  decide +kernel

theorem step117112 : Forces 14 118 13 [1,6,0,4,0,9,8,0,11,12,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70568 : Forces 14 118 12 [1,6,0,4,0,9,8,0,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step117108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117109⟩, True.intro⟩, step117110⟩, True.intro⟩, True.intro⟩, step117111⟩, True.intro⟩, step117112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70569 : Forces 14 118 12 [1,6,0,4,0,9,8,0,0,11,10,3,2] [] Required := by
  refine priced 20 [(2,p 0xdaa4a0e21061e39482c418820c2),(1,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step37512 : Forces 14 118 11 [1,6,0,4,0,9,8,0,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step70564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70565⟩, True.intro⟩, step70566⟩, True.intro⟩, True.intro⟩, step70567⟩, step70568⟩, step70569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20260 : Forces 14 118 10 [1,6,0,4,0,9,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37507⟩, True.intro⟩, step37508⟩, True.intro⟩, True.intro⟩, step37509⟩, step37510⟩, step37511⟩, step37512⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
