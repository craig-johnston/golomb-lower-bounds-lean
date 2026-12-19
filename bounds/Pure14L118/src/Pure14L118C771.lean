import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20320 : Forces 14 118 10 [1,7,0,4,0,0,6,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step20321 : Forces 14 118 10 [1,7,9,4,0,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x36aaa990838f3462902946),(2,p 0x1b5554c841c7962948),(1,p 0x1955344841c7962948)] ?_
  decide +kernel

theorem step20322 : Forces 14 118 10 [1,7,0,4,9,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xdb6dae520e4c8314418834518828c2),(527,p 0xdb6caa4a0e44831439882c518828c2),(526,p 0x2d6b264210)] ?_
  decide +kernel

theorem step20323 : Forces 14 118 10 [1,7,0,4,0,9,6,0,0,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step37684 : Forces 14 118 11 [1,7,0,4,0,0,6,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step37685 : Forces 14 118 11 [1,7,10,4,0,0,6,9,0,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x6554c94a07962948)] ?_
  decide +kernel

theorem step37686 : Forces 14 118 11 [1,7,0,4,10,0,6,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(727,p 0x6db6ca4a0524e4c831441882c518828c2),(364,p 0x6db5ca4a04a4e44731439882c518828c2),(182,p 0x36a92948631818c6),(363,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step71009 : Forces 14 118 12 [1,7,0,4,0,10,6,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step71010 : Forces 14 118 12 [1,7,11,4,0,10,6,9,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step71011 : Forces 14 118 12 [1,7,0,4,11,10,6,9,0,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step117740 : Forces 14 118 13 [1,7,0,4,0,10,6,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117741 : Forces 14 118 13 [1,7,12,4,0,10,6,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step117742 : Forces 14 118 13 [1,7,0,4,12,10,6,9,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step117743 : Forces 14 118 13 [1,7,0,4,0,10,6,9,11,12,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step117744 : Forces 14 118 13 [1,7,0,4,0,10,6,9,11,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step71012 : Forces 14 118 12 [1,7,0,4,0,10,6,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step117740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117741⟩, True.intro⟩, step117742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117743⟩, step117744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71013 : Forces 14 118 12 [1,7,0,4,0,10,6,9,0,11,0,3,2] [] Required := by
  refine priced 9999 [(244,p 0x366ad46ca4a0524e25262241482c518828c2),(244,p 0x366ad464a4a0524e25262239482c418820c2),(244,p 0x366ad454a4a0524e25261e39482c418820c2),(731,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step71014 : Forces 14 118 12 [1,7,0,4,0,10,6,9,0,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step37687 : Forces 14 118 11 [1,7,0,4,0,10,6,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71010⟩, True.intro⟩, step71011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71012⟩, step71013⟩, step71014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71015 : Forces 14 118 12 [1,7,0,4,0,0,6,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71016 : Forces 14 118 12 [1,7,11,4,0,0,6,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step71017 : Forces 14 118 12 [1,7,0,4,11,0,6,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step117745 : Forces 14 118 13 [1,7,0,4,0,11,6,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117746 : Forces 14 118 13 [1,7,12,4,0,11,6,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step117747 : Forces 14 118 13 [1,7,0,4,12,11,6,9,10,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step117748 : Forces 14 118 13 [1,7,0,4,0,11,6,9,10,12,0,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366ad435692239482c418820c2),(741,p 0x1b356a1e39482c418820c2),(370,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step117749 : Forces 14 118 13 [1,7,0,4,0,11,6,9,10,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step71018 : Forces 14 118 12 [1,7,0,4,0,11,6,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step117745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117746⟩, True.intro⟩, step117747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117748⟩, step117749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71019 : Forces 14 118 12 [1,7,0,4,0,0,6,9,10,11,0,3,2] [] Required := by
  refine priced 10002 [(637,p 0xd9ab50d5a49a239482c518828c2),(441,p 0xd9ab50c5a499e39482c418820c2),(49,p 0x6cd5a889a294824418820c2),(98,p 0xd5ac89a294824418820c2),(50,p 0xd5ac896294824418820c2)] ?_
  decide +kernel

theorem step117750 : Forces 14 118 13 [1,7,0,4,0,0,6,9,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117751 : Forces 14 118 13 [1,7,12,4,0,0,6,9,10,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117752 : Forces 14 118 13 [1,7,0,4,12,0,6,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152525 : Forces 14 118 14 [1,7,0,4,0,12,6,9,10,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152526 : Forces 14 118 14 [1,7,13,4,0,12,6,9,10,0,11,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step152527 : Forces 14 118 14 [1,7,0,4,13,12,6,9,10,0,11,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step152528 : Forces 14 118 14 [1,7,0,4,0,12,6,9,10,13,11,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step117753 : Forces 14 118 13 [1,7,0,4,0,12,6,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step152525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152526⟩, True.intro⟩, step152527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117754 : Forces 14 118 13 [1,7,0,4,0,0,6,9,10,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step71020 : Forces 14 118 12 [1,7,0,4,0,0,6,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step117750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117751⟩, True.intro⟩, step117752⟩, step117753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37688 : Forces 14 118 11 [1,7,0,4,0,0,6,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71016⟩, True.intro⟩, step71017⟩, step71018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71019⟩, step71020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71021 : Forces 14 118 12 [1,7,0,4,0,0,6,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step71022 : Forces 14 118 12 [1,7,11,4,0,0,6,9,0,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step71023 : Forces 14 118 12 [1,7,0,4,11,0,6,9,0,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step71024 : Forces 14 118 12 [1,7,0,4,0,11,6,9,0,10,0,3,2] [] Required := by
  refine priced 9999 [(244,p 0x366ad46ca4a0524e25262241482c518828c2),(244,p 0x366ad464a4a0524e25262239482c418820c2),(244,p 0x366ad454a4a0524e25261e39482c418820c2),(731,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step71025 : Forces 14 118 12 [1,7,0,4,0,0,6,9,11,10,0,3,2] [] Required := by
  refine priced 10002 [(637,p 0xd9ab50d5a49a239482c518828c2),(441,p 0xd9ab50c5a499e39482c418820c2),(49,p 0x6cd5a889a294824418820c2),(98,p 0xd5ac89a294824418820c2),(50,p 0xd5ac896294824418820c2)] ?_
  decide +kernel

theorem step71026 : Forces 14 118 12 [1,7,0,4,0,0,6,9,0,10,11,3,2] [] Required := by
  refine priced 7 [(1,p 0xc94940949c89e39482c418820c2)] ?_
  decide +kernel

theorem step37689 : Forces 14 118 11 [1,7,0,4,0,0,6,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71022⟩, True.intro⟩, step71023⟩, step71024⟩, True.intro⟩, True.intro⟩, step71025⟩, True.intro⟩, step71026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37690 : Forces 14 118 11 [1,7,0,4,0,0,6,9,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step20324 : Forces 14 118 10 [1,7,0,4,0,0,6,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37685⟩, True.intro⟩, step37686⟩, step37687⟩, True.intro⟩, True.intro⟩, step37688⟩, step37689⟩, step37690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37691 : Forces 14 118 11 [1,7,0,4,0,0,6,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37692 : Forces 14 118 11 [1,7,10,4,0,0,6,0,9,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x6db35492e520e4cf1ca40c51852882942),(4,p 0x6db35492a520e4cf1ca40c51852882942),(1,p 0x1b6cd524a9483933c52902946),(6,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step37693 : Forces 14 118 11 [1,7,0,4,10,0,6,0,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6db35492a520e4c8314398834518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step71027 : Forces 14 118 12 [1,7,0,4,0,10,6,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step71028 : Forces 14 118 12 [1,7,11,4,0,10,6,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa495290712830f1ca40c51852882942),(666,p 0x36a94a49325071a2948),(667,p 0x36a94a4932107162948)] ?_
  decide +kernel

theorem step71029 : Forces 14 118 12 [1,7,0,4,11,10,6,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x36d9aa49729071283094144a083c618830c2),(2,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step117755 : Forces 14 118 13 [1,7,0,4,0,10,6,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117756 : Forces 14 118 13 [1,7,12,4,0,10,6,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step117757 : Forces 14 118 13 [1,7,0,4,12,10,6,11,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step117758 : Forces 14 118 13 [1,7,0,4,0,10,6,11,9,12,0,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366ad435692239482c418820c2),(741,p 0x1b356a1e39482c418820c2),(370,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step117759 : Forces 14 118 13 [1,7,0,4,0,10,6,11,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71030 : Forces 14 118 12 [1,7,0,4,0,10,6,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117756⟩, True.intro⟩, step117757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117758⟩, step117759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71031 : Forces 14 118 12 [1,7,0,4,0,10,6,0,9,11,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x366ad435692a520e25061e394834518828c2),(208,p 0x366ad435692a520e25061e39482c418820c2),(625,p 0x366ad42d692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step71032 : Forces 14 118 12 [1,7,0,4,0,10,6,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step37694 : Forces 14 118 11 [1,7,0,4,0,10,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71028⟩, True.intro⟩, step71029⟩, True.intro⟩, True.intro⟩, step71030⟩, True.intro⟩, step71031⟩, step71032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71033 : Forces 14 118 12 [1,7,0,4,0,0,6,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71034 : Forces 14 118 12 [1,7,11,4,0,0,6,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step71035 : Forces 14 118 12 [1,7,0,4,11,0,6,10,9,0,0,3,2] [] Required := by
  refine priced 10002 [(426,p 0x36d9aa48a520528e4c8314418834518828c2),(425,p 0x36d9aa48a520528e4c831439882c518828c2),(213,p 0x1b6cb524529044731439882c518828c2)] ?_
  decide +kernel

theorem step117760 : Forces 14 118 13 [1,7,0,4,0,11,6,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117761 : Forces 14 118 13 [1,7,12,4,0,11,6,10,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step117762 : Forces 14 118 13 [1,7,0,4,12,11,6,10,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step117763 : Forces 14 118 13 [1,7,0,4,0,11,6,10,9,12,0,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366ad435692239482c418820c2),(741,p 0x1b356a1e39482c418820c2),(370,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step117764 : Forces 14 118 13 [1,7,0,4,0,11,6,10,9,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step71036 : Forces 14 118 12 [1,7,0,4,0,11,6,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117761⟩, True.intro⟩, step117762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117763⟩, step117764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71037 : Forces 14 118 12 [1,7,0,4,0,0,6,10,9,11,0,3,2] [] Required := by
  refine priced 10002 [(637,p 0xd9ab50d5a49a239482c518828c2),(441,p 0xd9ab50c5a499e39482c418820c2),(49,p 0x6cd5a889a294824418820c2),(98,p 0xd5ac89a294824418820c2),(50,p 0xd5ac896294824418820c2)] ?_
  decide +kernel

theorem step71038 : Forces 14 118 12 [1,7,0,4,0,0,6,10,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step37695 : Forces 14 118 11 [1,7,0,4,0,0,6,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71034⟩, True.intro⟩, step71035⟩, step71036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71037⟩, step71038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37696 : Forces 14 118 11 [1,7,0,4,0,0,6,0,9,10,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c99e394834518828c2),(370,p 0x6cd5a86ad254a41c99e39482c418820c2),(370,p 0x8420318c)] ?_
  decide +kernel

theorem step71039 : Forces 14 118 12 [1,7,0,4,0,0,6,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step71040 : Forces 14 118 12 [1,7,11,4,0,0,6,0,9,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step71041 : Forces 14 118 12 [1,7,0,4,11,0,6,0,9,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117765 : Forces 14 118 13 [1,7,0,4,0,11,6,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117766 : Forces 14 118 13 [1,7,12,4,0,11,6,0,9,0,10,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa495250712830f1ca40a51852882942),(454,p 0x366a9254941c4a0c3c72902946),(909,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step117767 : Forces 14 118 13 [1,7,0,4,12,11,6,0,9,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a34518828c2),(1,p 0xa5284210),(1,p 0x4210)] ?_
  decide +kernel

theorem step169561 : Forces 14 118 15 [1,7,0,4,0,11,6,12,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169562 : Forces 14 118 15 [1,7,14,4,0,11,6,12,9,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step169563 : Forces 14 118 15 [1,7,0,4,14,11,6,12,9,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step169564 : Forces 14 118 15 [1,7,0,4,0,11,6,12,9,14,10,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step152529 : Forces 14 118 14 [1,7,0,4,0,11,6,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169562⟩, True.intro⟩, step169563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117768 : Forces 14 118 13 [1,7,0,4,0,11,6,12,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152529
  decide +kernel

theorem step117769 : Forces 14 118 13 [1,7,0,4,0,11,6,0,9,12,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step71042 : Forces 14 118 12 [1,7,0,4,0,11,6,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step117765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117766⟩, True.intro⟩, step117767⟩, True.intro⟩, True.intro⟩, step117768⟩, True.intro⟩, step117769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117770 : Forces 14 118 13 [1,7,0,4,0,0,6,11,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117771 : Forces 14 118 13 [1,7,12,4,0,0,6,11,9,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step169565 : Forces 14 118 15 [1,7,0,4,12,0,6,11,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169566 : Forces 14 118 15 [1,7,14,4,12,0,6,11,9,0,10,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step169567 : Forces 14 118 15 [1,7,0,4,12,14,6,11,9,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step169568 : Forces 14 118 15 [1,7,0,4,12,0,6,11,9,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step152530 : Forces 14 118 14 [1,7,0,4,12,0,6,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169566⟩, True.intro⟩, True.intro⟩, step169567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117772 : Forces 14 118 13 [1,7,0,4,12,0,6,11,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152530
  decide +kernel

theorem step169569 : Forces 14 118 15 [1,7,0,4,0,12,6,11,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169570 : Forces 14 118 15 [1,7,14,4,0,12,6,11,9,0,10,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step169571 : Forces 14 118 15 [1,7,0,4,14,12,6,11,9,0,10,3,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step169572 : Forces 14 118 15 [1,7,0,4,0,12,6,11,9,14,10,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step152531 : Forces 14 118 14 [1,7,0,4,0,12,6,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169570⟩, True.intro⟩, step169571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117773 : Forces 14 118 13 [1,7,0,4,0,12,6,11,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152531
  decide +kernel

theorem step117774 : Forces 14 118 13 [1,7,0,4,0,0,6,11,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step71043 : Forces 14 118 12 [1,7,0,4,0,0,6,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step117770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117771⟩, True.intro⟩, step117772⟩, step117773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71044 : Forces 14 118 12 [1,7,0,4,0,0,6,0,9,11,10,3,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c9a239482c518828c2),(357,p 0x4c941c89e294824418820c2),(358,p 0x4c941c89e294824318818c2)] ?_
  decide +kernel

theorem step37697 : Forces 14 118 11 [1,7,0,4,0,0,6,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step71039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71040⟩, True.intro⟩, step71041⟩, step71042⟩, True.intro⟩, step71043⟩, True.intro⟩, step71044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20325 : Forces 14 118 10 [1,7,0,4,0,0,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step37691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37692⟩, True.intro⟩, step37693⟩, step37694⟩, True.intro⟩, step37695⟩, True.intro⟩, step37696⟩, step37697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20326 : Forces 14 118 10 [1,7,0,4,0,0,6,0,0,9,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab51754a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step37698 : Forces 14 118 11 [1,7,0,4,0,0,6,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37699 : Forces 14 118 11 [1,7,10,4,0,0,6,0,0,0,9,3,2] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step37700 : Forces 14 118 11 [1,7,0,4,10,0,6,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step37701 : Forces 14 118 11 [1,7,0,4,0,10,6,0,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e394824418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step71045 : Forces 14 118 12 [1,7,0,4,0,0,6,10,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step71046 : Forces 14 118 12 [1,7,11,4,0,0,6,10,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x36a92940949c89a3148),(1428,p 0x174c94a06962948),(1429,p 0x25291a294a)] ?_
  decide +kernel

theorem step71047 : Forces 14 118 12 [1,7,0,4,11,0,6,10,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step71048 : Forces 14 118 12 [1,7,0,4,0,11,6,10,0,0,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1b6ca4a04a4e25262239482c418820c2),(1053,p 0xdaa4a5025271e314824418820c2),(526,p 0x94a4294a),(527,p 0x4a52)] ?_
  decide +kernel

theorem step152532 : Forces 14 118 14 [1,7,0,4,0,0,6,10,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step152533 : Forces 14 118 14 [1,7,13,4,0,0,6,10,11,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step152534 : Forces 14 118 14 [1,7,0,4,13,0,6,10,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step178568 : Forces 14 118 16 [1,7,0,4,0,13,6,10,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178569 : Forces 14 118 16 [1,7,15,4,0,13,6,10,11,0,9,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step178570 : Forces 14 118 16 [1,7,0,4,15,13,6,10,11,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step178571 : Forces 14 118 16 [1,7,0,4,0,13,6,10,11,15,9,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step169573 : Forces 14 118 15 [1,7,0,4,0,13,6,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178569⟩, True.intro⟩, step178570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152535 : Forces 14 118 14 [1,7,0,4,0,13,6,10,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169573
  decide +kernel

theorem step152536 : Forces 14 118 14 [1,7,0,4,0,0,6,10,11,13,9,3,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step117775 : Forces 14 118 13 [1,7,0,4,0,0,6,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step152532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152533⟩, True.intro⟩, step152534⟩, step152535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71049 : Forces 14 118 12 [1,7,0,4,0,0,6,10,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117775
  decide +kernel

theorem step71050 : Forces 14 118 12 [1,7,0,4,0,0,6,10,0,11,9,3,2] [] Required := by
  refine priced 7 [(1,p 0xc94940949c89e39482c418820c2)] ?_
  decide +kernel

theorem step37702 : Forces 14 118 11 [1,7,0,4,0,0,6,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step71045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71046⟩, True.intro⟩, step71047⟩, step71048⟩, True.intro⟩, True.intro⟩, step71049⟩, step71050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71051 : Forces 14 118 12 [1,7,0,4,0,0,6,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step71052 : Forces 14 118 12 [1,7,11,4,0,0,6,0,10,0,9,3,2] [] Required := by
  refine priced 10000 [(909,p 0x1b35492a4a0e4cf1ca40a51852882942),(455,p 0x2a52924c941c79a2948),(454,p 0xa94a49325071e294a)] ?_
  decide +kernel

theorem step71053 : Forces 14 118 12 [1,7,0,4,11,0,6,0,10,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44731439882c518828c2),(2,p 0x8420318c),(1,p 0x4210)] ?_
  decide +kernel

theorem step71054 : Forces 14 118 12 [1,7,0,4,0,11,6,0,10,0,9,3,2] [] Required := by
  refine priced 10003 [(476,p 0x1b35492a4a0e25061e39482c418820c2),(953,p 0x1b2d49264a0e21061e39482c418820c2),(1904,p 0x4210)] ?_
  decide +kernel

theorem step152537 : Forces 14 118 14 [1,7,0,4,0,0,6,11,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step152538 : Forces 14 118 14 [1,7,13,4,0,0,6,11,10,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step152539 : Forces 14 118 14 [1,7,0,4,13,0,6,11,10,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step178572 : Forces 14 118 16 [1,7,0,4,0,13,6,11,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178573 : Forces 14 118 16 [1,7,15,4,0,13,6,11,10,0,9,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step178574 : Forces 14 118 16 [1,7,0,4,15,13,6,11,10,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step178575 : Forces 14 118 16 [1,7,0,4,0,13,6,11,10,15,9,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step169574 : Forces 14 118 15 [1,7,0,4,0,13,6,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178573⟩, True.intro⟩, step178574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152540 : Forces 14 118 14 [1,7,0,4,0,13,6,11,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169574
  decide +kernel

theorem step152541 : Forces 14 118 14 [1,7,0,4,0,0,6,11,10,13,9,3,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step117776 : Forces 14 118 13 [1,7,0,4,0,0,6,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step152537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152538⟩, True.intro⟩, step152539⟩, step152540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71055 : Forces 14 118 12 [1,7,0,4,0,0,6,11,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117776
  decide +kernel

theorem step71056 : Forces 14 118 12 [1,7,0,4,0,0,6,0,10,11,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c9a239482c518828c2),(357,p 0x4c941c89e294824418820c2),(358,p 0x4c941c89e294824318818c2)] ?_
  decide +kernel

theorem step37703 : Forces 14 118 11 [1,7,0,4,0,0,6,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step71051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71052⟩, True.intro⟩, step71053⟩, step71054⟩, True.intro⟩, step71055⟩, True.intro⟩, step71056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37704 : Forces 14 118 11 [1,7,0,4,0,0,6,0,0,10,9,3,2] [] Required := by
  refine priced 10000 [(1042,p 0x1b54941c89e39482c418820c2),(208,p 0x1554941c89e31482c418820c2),(208,p 0x154c841c79a314824418820c2),(625,p 0x21081a294a)] ?_
  decide +kernel

theorem step20327 : Forces 14 118 10 [1,7,0,4,0,0,6,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step37698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37699⟩, True.intro⟩, step37700⟩, step37701⟩, True.intro⟩, step37702⟩, step37703⟩, step37704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10785 : Forces 14 118 9 [1,7,0,4,0,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20321⟩, True.intro⟩, step20322⟩, step20323⟩, True.intro⟩, step20324⟩, step20325⟩, step20326⟩, step20327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4610 : Forces 14 118 8 [1,7,0,4,0,0,6,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step10785
  decide +kernel

theorem step4611 : Forces 14 118 8 [1,0,7,4,0,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(581,p 0x1b6db5ca41c9a2394818a3162882),(466,p 0xdb6aaa4a0e44f18a4122082),(348,p 0xdaaaa6420e3cd14a4122082),(117,p 0x36aa6990838f18a50e1882)] ?_
  decide +kernel

theorem step4612 : Forces 14 118 8 [1,0,0,4,7,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(169,p 0x1b6db5ca41c99062883106962882),(594,p 0x1b6db5ca41c99062873106962882),(169,p 0x1b6d754941c99062873105962882),(85,p 0x1b6d54c941c89062873105962882),(85,p 0x1ab59344841c38a1082)] ?_
  decide +kernel

theorem step4613 : Forces 14 118 8 [1,0,0,4,0,7,6,0,0,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1b6d754941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step10786 : Forces 14 118 9 [1,0,0,4,0,0,6,7,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d281493934472906962882),(2,p 0x1b6d529281293913c62904922082),(2,p 0x36aa64a503c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37705 : Forces 14 118 11 [1,8,0,4,0,0,6,7,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step37706 : Forces 14 118 11 [1,8,10,4,0,0,6,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db5494a04a4e44f18a40a51852882942),(1667,p 0xdaaa92940949c8962948)] ?_
  decide +kernel

theorem step37707 : Forces 14 118 11 [1,8,0,4,10,0,6,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(727,p 0x6db6ca4a0524e4c831441882c518828c2),(364,p 0x6db5ca4a04a4e44731439882c518828c2),(182,p 0x36a92948631818c6),(363,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step37708 : Forces 14 118 11 [1,8,0,4,0,10,6,7,0,0,0,3,2] [] Required := by
  refine priced 80 [(1,p 0x6db6cd4a0524e292626414834518828c2),(4,p 0x6db54a4a04a4e25262239482c418820c2),(6,p 0x6db54a4a04a4e25261e314824418820c2),(1,p 0x36daa525025271e314824418820c2)] ?_
  decide +kernel

theorem step71057 : Forces 14 118 12 [1,8,0,4,0,0,6,7,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71058 : Forces 14 118 12 [1,8,11,4,0,0,6,7,10,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step71059 : Forces 14 118 12 [1,8,0,4,11,0,6,7,10,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa48a520528e4c831441882c518828c2),(1,p 0x36d98a48a520528e4c831439882c518828c2),(1,p 0xd94a50631820c6)] ?_
  decide +kernel

theorem step71060 : Forces 14 118 12 [1,8,0,4,0,11,6,7,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step71061 : Forces 14 118 12 [1,8,0,4,0,0,6,7,10,11,0,3,2] [] Required := by
  refine priced 10002 [(637,p 0xd9ab50d5a49a239482c518828c2),(441,p 0xd9ab50c5a499e39482c418820c2),(49,p 0x6cd5a889a294824418820c2),(98,p 0xd5ac89a294824418820c2),(50,p 0xd5ac896294824418820c2)] ?_
  decide +kernel

theorem step117777 : Forces 14 118 13 [1,8,0,4,0,0,6,7,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117778 : Forces 14 118 13 [1,8,12,4,0,0,6,7,10,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117779 : Forces 14 118 13 [1,8,0,4,12,0,6,7,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step117780 : Forces 14 118 13 [1,8,0,4,0,12,6,7,10,0,11,3,2] [] Required := by
  refine priced 9998 [(222,p 0xd9aa48d5206a8e29462649483c618830c2),(889,p 0x36529229481e314824418820c2),(889,p 0x52942c529020c6)] ?_
  decide +kernel

theorem step117781 : Forces 14 118 13 [1,8,0,4,0,0,6,7,10,12,11,3,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step71062 : Forces 14 118 12 [1,8,0,4,0,0,6,7,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step117777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117778⟩, True.intro⟩, step117779⟩, step117780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37709 : Forces 14 118 11 [1,8,0,4,0,0,6,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71058⟩, True.intro⟩, step71059⟩, step71060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71061⟩, step71062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37710 : Forces 14 118 11 [1,8,0,4,0,0,6,7,0,10,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8d96940a49c9a241482c518828c2),(454,p 0x6cd5a8a94940a49c89e31482c418820c2),(455,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step37711 : Forces 14 118 11 [1,8,0,4,0,0,6,7,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step20328 : Forces 14 118 10 [1,8,0,4,0,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37706⟩, True.intro⟩, step37707⟩, step37708⟩, True.intro⟩, True.intro⟩, step37709⟩, step37710⟩, step37711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10787 : Forces 14 118 9 [1,8,0,4,0,0,6,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20328
  decide +kernel

theorem step10788 : Forces 14 118 9 [1,0,8,4,0,0,6,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(485,p 0xdb6d96940a49c9a2394818a3162882),(340,p 0xdb6a94940949c89e314814a3122082),(340,p 0x6db54a4a04a4e44f18a4122082),(243,p 0x6d55494a04a4e44d14a4122082),(97,p 0x36aa64a5034b14a4122082)] ?_
  decide +kernel

theorem step10789 : Forces 14 118 9 [1,0,0,4,8,0,6,7,0,0,0,3,2] [] Required := by
  refine priced 10003 [(96,p 0xdb6d9a940d49ca92628931089e3882),(673,p 0xdb6d96940a49c99062873106962882),(193,p 0xdb6a92940949c88e62873105962882)] ?_
  decide +kernel

theorem step10790 : Forces 14 118 9 [1,0,0,4,0,8,6,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0xdb6d9a940b49c524c4c929079a3082),(242,p 0xdb6a94940949c4a4c4472905922082),(970,p 0x6db54a4a04a4e3c62904922082),(121,p 0xd5ac992940529438a1082)] ?_
  decide +kernel

theorem step10791 : Forces 14 118 9 [1,0,0,4,0,0,6,7,8,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step10792 : Forces 14 118 9 [1,0,0,4,0,0,6,7,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d281493934472906962882),(1,p 0xd9ab51529281293913c62904922082)] ?_
  decide +kernel

theorem step10793 : Forces 14 118 9 [1,0,0,4,0,0,6,7,0,0,8,3,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step4614 : Forces 14 118 8 [1,0,0,4,0,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10787⟩, step10788⟩, True.intro⟩, step10789⟩, step10790⟩, True.intro⟩, True.intro⟩, step10791⟩, step10792⟩, step10793⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
