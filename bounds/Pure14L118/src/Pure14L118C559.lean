import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17838 : Forces 14 118 10 [1,4,0,3,0,0,7,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step17839 : Forces 14 118 10 [1,4,9,3,0,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x36baa992838f3452902946),(1,p 0x36aaa990838f3452902946),(1,p 0x1b5554c841c7962948)] ?_
  decide +kernel

theorem step17840 : Forces 14 118 10 [1,4,0,3,9,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 9999 [(69,p 0xdb6dae520e4c8314418834518828c2),(552,p 0xdb6dae520e4c8314398834518828c2),(69,p 0xdb6baa4a0e4c8314398834518828c2),(344,p 0xdb6baa4a0e44731439882c518828c2),(276,p 0x5d54c8420318c),(345,p 0x5ad64c8420318c),(276,p 0xb5ac4210)] ?_
  decide +kernel

theorem step17841 : Forces 14 118 10 [1,4,0,3,0,9,7,0,0,0,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step33480 : Forces 14 118 11 [1,4,0,3,0,0,7,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step33481 : Forces 14 118 11 [1,4,10,3,0,0,7,9,0,0,0,6,2] [] Required := by
  refine priced 10002 [(215,p 0x6db54a4a04a4e44f18a40a51852882942),(108,p 0x6d754a4a04a4e44f18a40a51852882942),(215,p 0x6d754a4a04a4e3cd14a40a51852882942),(1182,p 0xdaaa92940949c79a2948),(1291,p 0x1b55325281e314a)] ?_
  decide +kernel

theorem step33482 : Forces 14 118 11 [1,4,0,3,10,0,7,9,0,0,0,6,2] [] Required := by
  refine priced 10002 [(187,p 0x6db6cb4a0524e4c8314418834518828c2),(561,p 0x6db6cb4a0524e4c8314398834518828c2),(187,p 0x6db5ca4a04a4e4c831439882c518828c2),(93,p 0x6db5494a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step64056 : Forces 14 118 12 [1,4,0,3,0,10,7,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step64057 : Forces 14 118 12 [1,4,11,3,0,10,7,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step64058 : Forces 14 118 12 [1,4,0,3,11,10,7,9,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step111020 : Forces 14 118 13 [1,4,0,3,0,10,7,9,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111021 : Forces 14 118 13 [1,4,12,3,0,10,7,9,11,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step111022 : Forces 14 118 13 [1,4,0,3,12,10,7,9,11,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step111023 : Forces 14 118 13 [1,4,0,3,0,10,7,9,11,12,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step111024 : Forces 14 118 13 [1,4,0,3,0,10,7,9,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step64059 : Forces 14 118 12 [1,4,0,3,0,10,7,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step111020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111021⟩, True.intro⟩, step111022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111023⟩, step111024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64060 : Forces 14 118 12 [1,4,0,3,0,10,7,9,0,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25261e39482c418820c2),(1,p 0x1b356a2a525025271e394824418820c2)] ?_
  decide +kernel

theorem step64061 : Forces 14 118 12 [1,4,0,3,0,10,7,9,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step33483 : Forces 14 118 11 [1,4,0,3,0,10,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step64056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64057⟩, True.intro⟩, step64058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64059⟩, step64060⟩, step64061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64062 : Forces 14 118 12 [1,4,0,3,0,0,7,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step64063 : Forces 14 118 12 [1,4,11,3,0,0,7,9,10,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step64064 : Forces 14 118 12 [1,4,0,3,11,0,7,9,10,0,0,6,2] [] Required := by
  refine priced 4999 [(115,p 0x36d9aa48b520528e4c8314418834518828c2),(230,p 0x36d9aa48b520528e4c8314398834518828c2),(115,p 0x1b6cb52452904c831439882c518828c2),(57,p 0x1b6cb524529044731439882c518828c2)] ?_
  decide +kernel

theorem step111025 : Forces 14 118 13 [1,4,0,3,0,11,7,9,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111026 : Forces 14 118 13 [1,4,12,3,0,11,7,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step111027 : Forces 14 118 13 [1,4,0,3,12,11,7,9,10,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step111028 : Forces 14 118 13 [1,4,0,3,0,11,7,9,10,12,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step111029 : Forces 14 118 13 [1,4,0,3,0,11,7,9,10,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step64065 : Forces 14 118 12 [1,4,0,3,0,11,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step111025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111026⟩, True.intro⟩, step111027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111028⟩, step111029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64066 : Forces 14 118 12 [1,4,0,3,0,0,7,9,10,11,0,6,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step64067 : Forces 14 118 12 [1,4,0,3,0,0,7,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step33484 : Forces 14 118 11 [1,4,0,3,0,0,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step64062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64063⟩, True.intro⟩, step64064⟩, step64065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64066⟩, step64067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64068 : Forces 14 118 12 [1,4,0,3,0,0,7,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step64069 : Forces 14 118 12 [1,4,11,3,0,0,7,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step64070 : Forces 14 118 12 [1,4,0,3,11,0,7,9,0,10,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step64071 : Forces 14 118 12 [1,4,0,3,0,11,7,9,0,10,0,6,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad46cb4a0524e25262241482c518828c2),(232,p 0x366ad464a4a0524e25262239482c518828c2),(233,p 0x366ad45ca4a0524e25261e39482c418820c2),(697,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step64072 : Forces 14 118 12 [1,4,0,3,0,0,7,9,11,10,0,6,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step64073 : Forces 14 118 12 [1,4,0,3,0,0,7,9,0,10,11,6,2] [] Required := by
  refine priced 10004 [(455,p 0xd96940a49c9a241482c518828c2),(227,p 0xb94940949c89e39482c418820c2),(227,p 0xb94940949c89e31482c418820c2),(227,p 0xa94940949c89e314824418820c2),(228,p 0xa94940949c89a314824418820c2)] ?_
  decide +kernel

theorem step33485 : Forces 14 118 11 [1,4,0,3,0,0,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step64068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64069⟩, True.intro⟩, step64070⟩, step64071⟩, True.intro⟩, True.intro⟩, step64072⟩, True.intro⟩, step64073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33486 : Forces 14 118 11 [1,4,0,3,0,0,7,9,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step17842 : Forces 14 118 10 [1,4,0,3,0,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step33480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33481⟩, True.intro⟩, step33482⟩, step33483⟩, True.intro⟩, True.intro⟩, step33484⟩, step33485⟩, step33486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33487 : Forces 14 118 11 [1,4,0,3,0,0,7,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33488 : Forces 14 118 11 [1,4,10,3,0,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x6db2d492a520e4cf18a40a51852882942),(1,p 0xdae52924c841c79a2948)] ?_
  decide +kernel

theorem step33489 : Forces 14 118 11 [1,4,0,3,10,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0x6db35492e520e4c8314398834518828c2),(172,p 0x6db2d492a4a0e44731439882c518828c2),(345,p 0x16b588420318c)] ?_
  decide +kernel

theorem step64074 : Forces 14 118 12 [1,4,0,3,0,10,7,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step64075 : Forces 14 118 12 [1,4,11,3,0,10,7,0,9,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step64076 : Forces 14 118 12 [1,4,0,3,11,10,7,0,9,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907128309414420834618830c2),(1,p 0x36d9aa4972907128309414420834518828c2),(2,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step111030 : Forces 14 118 13 [1,4,0,3,0,10,7,11,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111031 : Forces 14 118 13 [1,4,12,3,0,10,7,11,9,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step111032 : Forces 14 118 13 [1,4,0,3,12,10,7,11,9,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step111033 : Forces 14 118 13 [1,4,0,3,0,10,7,11,9,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435691e39482c518828c2)] ?_
  decide +kernel

theorem step111034 : Forces 14 118 13 [1,4,0,3,0,10,7,11,9,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step64077 : Forces 14 118 12 [1,4,0,3,0,10,7,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step111030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111031⟩, True.intro⟩, step111032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111033⟩, step111034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64078 : Forces 14 118 12 [1,4,0,3,0,10,7,0,9,11,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad431692a520e25061e39482c518828c2),(1,p 0x366ad431692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step64079 : Forces 14 118 12 [1,4,0,3,0,10,7,0,9,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step33490 : Forces 14 118 11 [1,4,0,3,0,10,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step64074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64075⟩, True.intro⟩, step64076⟩, True.intro⟩, True.intro⟩, step64077⟩, True.intro⟩, step64078⟩, step64079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64080 : Forces 14 118 12 [1,4,0,3,0,0,7,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step64081 : Forces 14 118 12 [1,4,11,3,0,0,7,10,9,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step64082 : Forces 14 118 12 [1,4,0,3,11,0,7,10,9,0,0,6,2] [] Required := by
  refine priced 4999 [(115,p 0x36d9aa48b520528e4c8314418834518828c2),(230,p 0x36d9aa48b520528e4c8314398834518828c2),(115,p 0x1b6cb52452904c831439882c518828c2),(57,p 0x1b6cb524529044731439882c518828c2)] ?_
  decide +kernel

theorem step111035 : Forces 14 118 13 [1,4,0,3,0,11,7,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111036 : Forces 14 118 13 [1,4,12,3,0,11,7,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step111037 : Forces 14 118 13 [1,4,0,3,12,11,7,10,9,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step111038 : Forces 14 118 13 [1,4,0,3,0,11,7,10,9,12,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692239482c518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step111039 : Forces 14 118 13 [1,4,0,3,0,11,7,10,9,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step64083 : Forces 14 118 12 [1,4,0,3,0,11,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step111035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111036⟩, True.intro⟩, step111037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111038⟩, step111039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64084 : Forces 14 118 12 [1,4,0,3,0,0,7,10,9,11,0,6,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step64085 : Forces 14 118 12 [1,4,0,3,0,0,7,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step33491 : Forces 14 118 11 [1,4,0,3,0,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step64080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64081⟩, True.intro⟩, step64082⟩, step64083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64084⟩, step64085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33492 : Forces 14 118 11 [1,4,0,3,0,0,7,0,9,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step64086 : Forces 14 118 12 [1,4,0,3,0,0,7,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step64087 : Forces 14 118 12 [1,4,11,3,0,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 1 4 10 13 18 ?_
  decide +kernel

theorem step64088 : Forces 14 118 12 [1,4,0,3,11,0,7,0,9,0,10,6,2] [] Required := by
  refine priced 4999 [(345,p 0x1b35492e520e4c8314398834518828c2),(172,p 0x1b2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step64089 : Forces 14 118 12 [1,4,0,3,0,11,7,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step64090 : Forces 14 118 12 [1,4,0,3,0,0,7,11,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step64091 : Forces 14 118 12 [1,4,0,3,0,0,7,0,9,11,10,6,2] [] Required := by
  refine priced 10000 [(175,p 0x5ca41c9a2414834518828c2),(351,p 0x5ca41c9a2394834518828c2),(176,p 0x54941c99e39482c518828c2),(351,p 0x54941c89e314824418820c2),(175,p 0x4c941c89a314824418820c2),(176,p 0x8420318c),(175,p 0x4210)] ?_
  decide +kernel

theorem step33493 : Forces 14 118 11 [1,4,0,3,0,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step64086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64087⟩, True.intro⟩, step64088⟩, step64089⟩, True.intro⟩, step64090⟩, True.intro⟩, step64091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17843 : Forces 14 118 10 [1,4,0,3,0,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step33487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33488⟩, True.intro⟩, step33489⟩, step33490⟩, True.intro⟩, step33491⟩, True.intro⟩, step33492⟩, step33493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17844 : Forces 14 118 10 [1,4,0,3,0,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step33494 : Forces 14 118 11 [1,4,0,3,0,0,7,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33495 : Forces 14 118 11 [1,4,10,3,0,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 1 4 10 13 17 ?_
  decide +kernel

theorem step33496 : Forces 14 118 11 [1,4,0,3,10,0,7,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(741,p 0x36daa520e4c831441882c518828c2),(370,p 0x36baa4a0e44731439882c518828c2),(370,p 0x264210)] ?_
  decide +kernel

theorem step33497 : Forces 14 118 11 [1,4,0,3,0,10,7,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step33498 : Forces 14 118 11 [1,4,0,3,0,0,7,10,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step64092 : Forces 14 118 12 [1,4,0,3,0,0,7,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step64093 : Forces 14 118 12 [1,4,11,3,0,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step64094 : Forces 14 118 12 [1,4,0,3,11,0,7,0,10,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step111040 : Forces 14 118 13 [1,4,0,3,0,11,7,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step111041 : Forces 14 118 13 [1,4,12,3,0,11,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111042 : Forces 14 118 13 [1,4,0,3,12,11,7,0,10,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149627 : Forces 14 118 14 [1,4,0,3,0,11,7,12,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149628 : Forces 14 118 14 [1,4,13,3,0,11,7,12,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step167707 : Forces 14 118 15 [1,4,0,3,13,11,7,12,10,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167708 : Forces 14 118 15 [1,4,14,3,13,11,7,12,10,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step167709 : Forces 14 118 15 [1,4,0,3,13,11,7,12,10,14,9,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step149629 : Forces 14 118 14 [1,4,0,3,13,11,7,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step167707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149630 : Forces 14 118 14 [1,4,0,3,0,11,7,12,10,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step111043 : Forces 14 118 13 [1,4,0,3,0,11,7,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step149627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149628⟩, True.intro⟩, step149629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111044 : Forces 14 118 13 [1,4,0,3,0,11,7,0,10,12,9,6,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step64095 : Forces 14 118 12 [1,4,0,3,0,11,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step111040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111041⟩, True.intro⟩, step111042⟩, True.intro⟩, True.intro⟩, step111043⟩, True.intro⟩, step111044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111045 : Forces 14 118 13 [1,4,0,3,0,0,7,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step111046 : Forces 14 118 13 [1,4,12,3,0,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111047 : Forces 14 118 13 [1,4,0,3,12,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149631 : Forces 14 118 14 [1,4,0,3,0,12,7,11,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149632 : Forces 14 118 14 [1,4,13,3,0,12,7,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step149633 : Forces 14 118 14 [1,4,0,3,13,12,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step149634 : Forces 14 118 14 [1,4,0,3,0,12,7,11,10,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step111048 : Forces 14 118 13 [1,4,0,3,0,12,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step149631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149632⟩, True.intro⟩, step149633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111049 : Forces 14 118 13 [1,4,0,3,0,0,7,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step64096 : Forces 14 118 12 [1,4,0,3,0,0,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step111045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111046⟩, True.intro⟩, step111047⟩, step111048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64097 : Forces 14 118 12 [1,4,0,3,0,0,7,0,10,11,9,6,2] [] Required := by
  refine priced 10001 [(417,p 0x64a41c9a2414834518828c2),(416,p 0x54941c99e39482c418820c2),(417,p 0x4c941c89a31482c418820c2)] ?_
  decide +kernel

theorem step33499 : Forces 14 118 11 [1,4,0,3,0,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step64092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64093⟩, True.intro⟩, step64094⟩, step64095⟩, True.intro⟩, step64096⟩, True.intro⟩, step64097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33500 : Forces 14 118 11 [1,4,0,3,0,0,7,0,0,10,9,6,2] [] Required := by
  refine priced 40 [(1,p 0x1b54941c89e39482c518828c2),(1,p 0x1b54941c89e39482c418820c2),(4,p 0x1754941c89e314824418820c2),(2,p 0x21081a294a),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step17845 : Forces 14 118 10 [1,4,0,3,0,0,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step33494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33495⟩, True.intro⟩, step33496⟩, step33497⟩, True.intro⟩, step33498⟩, step33499⟩, step33500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8673 : Forces 14 118 9 [1,4,0,3,0,0,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step17838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17839⟩, True.intro⟩, step17840⟩, step17841⟩, True.intro⟩, step17842⟩, step17843⟩, step17844⟩, step17845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3580 : Forces 14 118 8 [1,4,0,3,0,0,7,0,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step8673
  decide +kernel

end Pure14L118
