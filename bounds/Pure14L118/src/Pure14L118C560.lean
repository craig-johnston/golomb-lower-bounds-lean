import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17846 : Forces 14 118 10 [1,4,0,3,0,0,0,7,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step17847 : Forces 14 118 10 [1,4,9,3,0,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0xdb6a94941544d18a40a51852882942),(541,p 0xdb6a94941344d14a40a51852882942),(270,p 0xdaea9494133cd14a40a51852882942),(541,p 0x1b55529282679a2948),(810,p 0x6d54c94a089e314a)] ?_
  decide +kernel

theorem step17848 : Forces 14 118 10 [1,4,0,3,9,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 9999 [(690,p 0xdb6d9694154c8314418834518828c2),(344,p 0xdb6b94941344731431882c518828c2),(345,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step33501 : Forces 14 118 11 [1,4,0,3,0,9,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step33502 : Forces 14 118 11 [1,4,10,3,0,9,0,7,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step33503 : Forces 14 118 11 [1,4,0,3,10,9,0,7,0,0,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x6db6cb4a0a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step64098 : Forces 14 118 12 [1,4,0,3,0,9,10,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step64099 : Forces 14 118 12 [1,4,11,3,0,9,10,7,0,0,0,6,2] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step64100 : Forces 14 118 12 [1,4,0,3,11,9,10,7,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step111050 : Forces 14 118 13 [1,4,0,3,0,9,10,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111051 : Forces 14 118 13 [1,4,12,3,0,9,10,7,11,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step111052 : Forces 14 118 13 [1,4,0,3,12,9,10,7,11,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step149635 : Forces 14 118 14 [1,4,0,3,0,9,10,7,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149636 : Forces 14 118 14 [1,4,13,3,0,9,10,7,11,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step149637 : Forces 14 118 14 [1,4,0,3,13,9,10,7,11,12,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step149638 : Forces 14 118 14 [1,4,0,3,0,9,10,7,11,12,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step111053 : Forces 14 118 13 [1,4,0,3,0,9,10,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step149635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149636⟩, True.intro⟩, step149637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111054 : Forces 14 118 13 [1,4,0,3,0,9,10,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step64101 : Forces 14 118 12 [1,4,0,3,0,9,10,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step111050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111051⟩, True.intro⟩, step111052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111053⟩, step111054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111055 : Forces 14 118 13 [1,4,0,3,0,9,10,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step111056 : Forces 14 118 13 [1,4,12,3,0,9,10,7,0,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step111057 : Forces 14 118 13 [1,4,0,3,12,9,10,7,0,11,0,6,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab51b2d2814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2),(667,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step111058 : Forces 14 118 13 [1,4,0,3,0,9,10,7,12,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step111059 : Forces 14 118 13 [1,4,0,3,0,9,10,7,0,11,12,6,2] [] Required := by
  refine priced 10001 [(192,p 0x6cd4a05a4e292626414834618830c2),(193,p 0x6cb4a0524e252622414834518828c2),(961,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step64102 : Forces 14 118 12 [1,4,0,3,0,9,10,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step111055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111056⟩, True.intro⟩, step111057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111058⟩, True.intro⟩, step111059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64103 : Forces 14 118 12 [1,4,0,3,0,9,10,7,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step33504 : Forces 14 118 11 [1,4,0,3,0,9,10,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step64098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64099⟩, True.intro⟩, step64100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64101⟩, step64102⟩, step64103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64104 : Forces 14 118 12 [1,4,0,3,0,9,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step64105 : Forces 14 118 12 [1,4,11,3,0,9,0,7,10,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0xdae529229482641cc3462902946)] ?_
  decide +kernel

theorem step64106 : Forces 14 118 12 [1,4,0,3,11,9,0,7,10,0,0,6,2] [] Required := by
  refine priced 10004 [(234,p 0x36d9aa48b520a92730939449c834618830c2),(78,p 0x36d9aa48b520a92730839439c834618830c2),(547,p 0x36d9aa48b520a92730839439c834518828c2),(79,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step111060 : Forces 14 118 13 [1,4,0,3,0,9,11,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111061 : Forces 14 118 13 [1,4,12,3,0,9,11,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step111062 : Forces 14 118 13 [1,4,0,3,12,9,11,7,10,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step111063 : Forces 14 118 13 [1,4,0,3,0,9,11,7,10,12,0,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad02d6726414834618830c2),(2,p 0x1b356a1a314824418820c2),(1,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step111064 : Forces 14 118 13 [1,4,0,3,0,9,11,7,10,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step64107 : Forces 14 118 12 [1,4,0,3,0,9,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step111060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111061⟩, True.intro⟩, step111062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111063⟩, step111064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64108 : Forces 14 118 12 [1,4,0,3,0,9,0,7,10,11,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step64109 : Forces 14 118 12 [1,4,0,3,0,9,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step33505 : Forces 14 118 11 [1,4,0,3,0,9,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step64104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64105⟩, True.intro⟩, step64106⟩, True.intro⟩, step64107⟩, True.intro⟩, True.intro⟩, step64108⟩, step64109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33506 : Forces 14 118 11 [1,4,0,3,0,9,0,7,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622414834518828c2),(1,p 0x6cd5a8a94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step64110 : Forces 14 118 12 [1,4,0,3,0,9,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step64111 : Forces 14 118 12 [1,4,11,3,0,9,0,7,0,0,10,6,2] [] Required := by
  refine collision 1 4 10 13 18 ?_
  decide +kernel

theorem step64112 : Forces 14 118 12 [1,4,0,3,11,9,0,7,0,0,10,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step64113 : Forces 14 118 12 [1,4,0,3,0,9,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step64114 : Forces 14 118 12 [1,4,0,3,0,9,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step64115 : Forces 14 118 12 [1,4,0,3,0,9,0,7,0,11,10,6,2] [] Required := by
  refine priced 10000 [(263,p 0xd98941524e622414834518828c2),(263,p 0xd96941524e622414834518828c2),(527,p 0xb94941320e61e314824418820c2),(263,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step33507 : Forces 14 118 11 [1,4,0,3,0,9,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step64110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64111⟩, True.intro⟩, step64112⟩, True.intro⟩, step64113⟩, True.intro⟩, step64114⟩, step64115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17849 : Forces 14 118 10 [1,4,0,3,0,9,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step33501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33502⟩, True.intro⟩, step33503⟩, True.intro⟩, step33504⟩, True.intro⟩, step33505⟩, step33506⟩, step33507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33508 : Forces 14 118 11 [1,4,0,3,0,0,9,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step33509 : Forces 14 118 11 [1,4,10,3,0,0,9,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(215,p 0x6db54a4a04a4e44f18a40a51852882942),(108,p 0x6d754a4a04a4e44f18a40a51852882942),(215,p 0x6d754a4a04a4e3cd14a40a51852882942),(1182,p 0xdaaa92940949c79a2948),(1291,p 0x1b55325281e314a)] ?_
  decide +kernel

theorem step33510 : Forces 14 118 11 [1,4,0,3,10,0,9,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(187,p 0x6db6cb4a0524e4c8314418834518828c2),(561,p 0x6db6cb4a0524e4c8314398834518828c2),(187,p 0x6db5ca4a04a4e4c831439882c518828c2),(93,p 0x6db5494a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step64116 : Forces 14 118 12 [1,4,0,3,0,10,9,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step64117 : Forces 14 118 12 [1,4,11,3,0,10,9,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step64118 : Forces 14 118 12 [1,4,0,3,11,10,9,7,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step111065 : Forces 14 118 13 [1,4,0,3,0,10,9,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111066 : Forces 14 118 13 [1,4,12,3,0,10,9,7,11,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step111067 : Forces 14 118 13 [1,4,0,3,12,10,9,7,11,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step149639 : Forces 14 118 14 [1,4,0,3,0,10,9,7,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149640 : Forces 14 118 14 [1,4,13,3,0,10,9,7,11,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step149641 : Forces 14 118 14 [1,4,0,3,13,10,9,7,11,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step149642 : Forces 14 118 14 [1,4,0,3,0,10,9,7,11,12,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step111068 : Forces 14 118 13 [1,4,0,3,0,10,9,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step149639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149640⟩, True.intro⟩, step149641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111069 : Forces 14 118 13 [1,4,0,3,0,10,9,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step64119 : Forces 14 118 12 [1,4,0,3,0,10,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step111065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111066⟩, True.intro⟩, step111067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111068⟩, step111069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111070 : Forces 14 118 13 [1,4,0,3,0,10,9,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step111071 : Forces 14 118 13 [1,4,12,3,0,10,9,7,0,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step111072 : Forces 14 118 13 [1,4,0,3,12,10,9,7,0,11,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0xd9ab51b29281493894984a4a2c518828c2),(953,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step111073 : Forces 14 118 13 [1,4,0,3,0,10,9,7,12,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step111074 : Forces 14 118 13 [1,4,0,3,0,10,9,7,0,11,12,6,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e25262241482c518828c2),(953,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step64120 : Forces 14 118 12 [1,4,0,3,0,10,9,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step111070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111071⟩, True.intro⟩, step111072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111073⟩, True.intro⟩, step111074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64121 : Forces 14 118 12 [1,4,0,3,0,10,9,7,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step33511 : Forces 14 118 11 [1,4,0,3,0,10,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step64116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64117⟩, True.intro⟩, step64118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64119⟩, step64120⟩, step64121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64122 : Forces 14 118 12 [1,4,0,3,0,0,9,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step64123 : Forces 14 118 12 [1,4,11,3,0,0,9,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step64124 : Forces 14 118 12 [1,4,0,3,11,0,9,7,10,0,0,6,2] [] Required := by
  refine priced 4999 [(115,p 0x36d9aa48b520528e4c8314418834518828c2),(230,p 0x36d9aa48b520528e4c8314398834518828c2),(115,p 0x1b6cb52452904c831439882c518828c2),(57,p 0x1b6cb524529044731439882c518828c2)] ?_
  decide +kernel

theorem step111075 : Forces 14 118 13 [1,4,0,3,0,11,9,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111076 : Forces 14 118 13 [1,4,12,3,0,11,9,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step111077 : Forces 14 118 13 [1,4,0,3,12,11,9,7,10,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step111078 : Forces 14 118 13 [1,4,0,3,0,11,9,7,10,12,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad22d682239482c518828c2),(417,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step111079 : Forces 14 118 13 [1,4,0,3,0,11,9,7,10,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step64125 : Forces 14 118 12 [1,4,0,3,0,11,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step111075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111076⟩, True.intro⟩, step111077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111078⟩, step111079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64126 : Forces 14 118 12 [1,4,0,3,0,0,9,7,10,11,0,6,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step64127 : Forces 14 118 12 [1,4,0,3,0,0,9,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step33512 : Forces 14 118 11 [1,4,0,3,0,0,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step64122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64123⟩, True.intro⟩, step64124⟩, step64125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64126⟩, step64127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33513 : Forces 14 118 11 [1,4,0,3,0,0,9,7,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c9a2414834518828c2),(1,p 0x6cd5a8a94940949c89a314824418820c2)] ?_
  decide +kernel

theorem step33514 : Forces 14 118 11 [1,4,0,3,0,0,9,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step17850 : Forces 14 118 10 [1,4,0,3,0,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step33508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33509⟩, True.intro⟩, step33510⟩, step33511⟩, True.intro⟩, True.intro⟩, step33512⟩, step33513⟩, step33514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33515 : Forces 14 118 11 [1,4,0,3,0,0,0,7,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step33516 : Forces 14 118 11 [1,4,10,3,0,0,0,7,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6db294914a41344d18a40a51852882942),(1,p 0xdaa52922948267962948)] ?_
  decide +kernel

theorem step33517 : Forces 14 118 11 [1,4,0,3,10,0,0,7,9,0,0,6,2] [] Required := by
  refine priced 10004 [(244,p 0x6db354918a4154c9314418834618830c2),(488,p 0x6db354916a4154c8314398834518828c2),(244,p 0x6db2d4914a41344731439882c518828c2),(487,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step64128 : Forces 14 118 12 [1,4,0,3,0,10,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step64129 : Forces 14 118 12 [1,4,11,3,0,10,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step64130 : Forces 14 118 12 [1,4,0,3,11,10,0,7,9,0,0,6,2] [] Required := by
  refine priced 10004 [(234,p 0x36d9aa48b520a92730939449c834618830c2),(78,p 0x36d9aa48b520a92730839439c834618830c2),(547,p 0x36d9aa48b520a92730839439c834518828c2),(79,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step111080 : Forces 14 118 13 [1,4,0,3,0,10,11,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111081 : Forces 14 118 13 [1,4,12,3,0,10,11,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step111082 : Forces 14 118 13 [1,4,0,3,12,10,11,7,9,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step111083 : Forces 14 118 13 [1,4,0,3,0,10,11,7,9,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step111084 : Forces 14 118 13 [1,4,0,3,0,10,11,7,9,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step64131 : Forces 14 118 12 [1,4,0,3,0,10,11,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step111080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111081⟩, True.intro⟩, step111082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111083⟩, step111084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64132 : Forces 14 118 12 [1,4,0,3,0,10,0,7,9,11,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step111085 : Forces 14 118 13 [1,4,0,3,0,10,0,7,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111086 : Forces 14 118 13 [1,4,12,3,0,10,0,7,9,0,11,6,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step111087 : Forces 14 118 13 [1,4,0,3,12,10,0,7,9,0,11,6,2] [] Required := by
  refine priced 25 [(1,p 0xd9aa48d520a92730939449c83c618830c2),(1,p 0xd9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step111088 : Forces 14 118 13 [1,4,0,3,0,10,12,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step111089 : Forces 14 118 13 [1,4,0,3,0,10,0,7,9,12,11,6,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step64133 : Forces 14 118 12 [1,4,0,3,0,10,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step111085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111086⟩, True.intro⟩, step111087⟩, True.intro⟩, step111088⟩, True.intro⟩, True.intro⟩, step111089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33518 : Forces 14 118 11 [1,4,0,3,0,10,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step64128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64129⟩, True.intro⟩, step64130⟩, True.intro⟩, step64131⟩, True.intro⟩, True.intro⟩, step64132⟩, step64133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64134 : Forces 14 118 12 [1,4,0,3,0,0,10,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step64135 : Forces 14 118 12 [1,4,11,3,0,0,10,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step64136 : Forces 14 118 12 [1,4,0,3,11,0,10,7,9,0,0,6,2] [] Required := by
  refine priced 4999 [(115,p 0x36d9aa48b520528e4c8314418834518828c2),(230,p 0x36d9aa48b520528e4c8314398834518828c2),(115,p 0x1b6cb52452904c831439882c518828c2),(57,p 0x1b6cb524529044731439882c518828c2)] ?_
  decide +kernel

theorem step111090 : Forces 14 118 13 [1,4,0,3,0,11,10,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111091 : Forces 14 118 13 [1,4,12,3,0,11,10,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step111092 : Forces 14 118 13 [1,4,0,3,12,11,10,7,9,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step111093 : Forces 14 118 13 [1,4,0,3,0,11,10,7,9,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step149643 : Forces 14 118 14 [1,4,0,3,0,11,10,7,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149644 : Forces 14 118 14 [1,4,13,3,0,11,10,7,9,0,12,6,2] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step149645 : Forces 14 118 14 [1,4,0,3,13,11,10,7,9,0,12,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step149646 : Forces 14 118 14 [1,4,0,3,0,11,10,7,9,13,12,6,2] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step111094 : Forces 14 118 13 [1,4,0,3,0,11,10,7,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step149643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149644⟩, True.intro⟩, step149645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64137 : Forces 14 118 12 [1,4,0,3,0,11,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step111090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111091⟩, True.intro⟩, step111092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111093⟩, step111094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64138 : Forces 14 118 12 [1,4,0,3,0,0,10,7,9,11,0,6,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step64139 : Forces 14 118 12 [1,4,0,3,0,0,10,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step33519 : Forces 14 118 11 [1,4,0,3,0,0,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step64134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64135⟩, True.intro⟩, step64136⟩, step64137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64138⟩, step64139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33520 : Forces 14 118 11 [1,4,0,3,0,0,0,7,9,10,0,6,2] [] Required := by
  refine priced 9998 [(795,p 0x6cd5a86ad22d682a9a2394834518828c2),(228,p 0x366ad42d692689a314824418820c2),(113,p 0x1b2d6a2689a294824418820c2),(341,p 0x1e318c)] ?_
  decide +kernel

theorem step33521 : Forces 14 118 11 [1,4,0,3,0,0,0,7,9,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step17851 : Forces 14 118 10 [1,4,0,3,0,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step33515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33516⟩, True.intro⟩, step33517⟩, step33518⟩, step33519⟩, True.intro⟩, True.intro⟩, step33520⟩, step33521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17852 : Forces 14 118 10 [1,4,0,3,0,0,0,7,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a9a2414834518828c2),(1,p 0xd9ab51529282689a314824418820c2)] ?_
  decide +kernel

theorem step33522 : Forces 14 118 11 [1,4,0,3,0,0,0,7,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step33523 : Forces 14 118 11 [1,4,10,3,0,0,0,7,0,0,9,6,2] [] Required := by
  refine collision 1 4 10 13 17 ?_
  decide +kernel

theorem step33524 : Forces 14 118 11 [1,4,0,3,10,0,0,7,0,0,9,6,2] [] Required := by
  refine priced 4999 [(345,p 0x36d9694154c8314418834518828c2),(172,p 0x36b94941344731439882c518828c2)] ?_
  decide +kernel

theorem step64140 : Forces 14 118 12 [1,4,0,3,0,10,0,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step64141 : Forces 14 118 12 [1,4,11,3,0,10,0,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step64142 : Forces 14 118 12 [1,4,0,3,11,10,0,7,0,0,9,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step111095 : Forces 14 118 13 [1,4,0,3,0,10,11,7,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step111096 : Forces 14 118 13 [1,4,12,3,0,10,11,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111097 : Forces 14 118 13 [1,4,0,3,12,10,11,7,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149647 : Forces 14 118 14 [1,4,0,3,0,10,11,7,12,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149648 : Forces 14 118 14 [1,4,13,3,0,10,11,7,12,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step167710 : Forces 14 118 15 [1,4,0,3,13,10,11,7,12,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167711 : Forces 14 118 15 [1,4,14,3,13,10,11,7,12,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step167712 : Forces 14 118 15 [1,4,0,3,13,10,11,7,12,14,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step149649 : Forces 14 118 14 [1,4,0,3,13,10,11,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step167710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149650 : Forces 14 118 14 [1,4,0,3,0,10,11,7,12,13,9,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step111098 : Forces 14 118 13 [1,4,0,3,0,10,11,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step149647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149648⟩, True.intro⟩, step149649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111099 : Forces 14 118 13 [1,4,0,3,0,10,11,7,0,12,9,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step64143 : Forces 14 118 12 [1,4,0,3,0,10,11,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step111095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111096⟩, True.intro⟩, step111097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111098⟩, step111099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111100 : Forces 14 118 13 [1,4,0,3,0,10,0,7,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111101 : Forces 14 118 13 [1,4,12,3,0,10,0,7,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111102 : Forces 14 118 13 [1,4,0,3,12,10,0,7,11,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149651 : Forces 14 118 14 [1,4,0,3,0,10,12,7,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149652 : Forces 14 118 14 [1,4,13,3,0,10,12,7,11,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step167713 : Forces 14 118 15 [1,4,0,3,13,10,12,7,11,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167714 : Forces 14 118 15 [1,4,14,3,13,10,12,7,11,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step167715 : Forces 14 118 15 [1,4,0,3,13,10,12,7,11,14,9,6,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step149653 : Forces 14 118 14 [1,4,0,3,13,10,12,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step167713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149654 : Forces 14 118 14 [1,4,0,3,0,10,12,7,11,13,9,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step111103 : Forces 14 118 13 [1,4,0,3,0,10,12,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step149651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149652⟩, True.intro⟩, step149653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111104 : Forces 14 118 13 [1,4,0,3,0,10,0,7,11,12,9,6,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step64144 : Forces 14 118 12 [1,4,0,3,0,10,0,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step111100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111101⟩, True.intro⟩, step111102⟩, True.intro⟩, step111103⟩, True.intro⟩, True.intro⟩, step111104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64145 : Forces 14 118 12 [1,4,0,3,0,10,0,7,0,11,9,6,2] [] Required := by
  refine priced 10000 [(263,p 0xd98941524e622414834518828c2),(263,p 0xd96941524e622414834518828c2),(527,p 0xb94941320e61e314824418820c2),(263,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step33525 : Forces 14 118 11 [1,4,0,3,0,10,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step64140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64141⟩, True.intro⟩, step64142⟩, True.intro⟩, step64143⟩, True.intro⟩, step64144⟩, step64145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33526 : Forces 14 118 11 [1,4,0,3,0,0,10,7,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step33527 : Forces 14 118 11 [1,4,0,3,0,0,0,7,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step33528 : Forces 14 118 11 [1,4,0,3,0,0,0,7,0,10,9,6,2] [] Required := by
  refine priced 9999 [(333,p 0x1b35282a9a2414834518828c2),(167,p 0x1b2d282a8a241482c518828c2),(167,p 0x1529282689e31482c418820c2),(500,p 0x1529282689e314824418820c2),(166,p 0x1529282289a314824418820c2)] ?_
  decide +kernel

theorem step17853 : Forces 14 118 10 [1,4,0,3,0,0,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step33522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33523⟩, True.intro⟩, step33524⟩, step33525⟩, step33526⟩, True.intro⟩, step33527⟩, step33528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8674 : Forces 14 118 9 [1,4,0,3,0,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step17846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17847⟩, True.intro⟩, step17848⟩, step17849⟩, step17850⟩, True.intro⟩, step17851⟩, step17852⟩, step17853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3581 : Forces 14 118 8 [1,4,0,3,0,0,0,7,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step8674
  decide +kernel

end Pure14L118
