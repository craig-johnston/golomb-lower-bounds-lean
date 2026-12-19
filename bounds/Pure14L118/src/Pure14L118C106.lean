import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25148 : Forces 14 118 11 [1,6,9,0,0,4,0,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step46661 : Forces 14 118 12 [1,6,9,10,0,4,0,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step46662 : Forces 14 118 12 [1,6,9,10,11,4,0,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46663 : Forces 14 118 12 [1,6,9,10,0,4,11,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step46664 : Forces 14 118 12 [1,6,9,10,0,4,0,11,8,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step46665 : Forces 14 118 12 [1,6,9,10,0,4,0,0,8,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step46666 : Forces 14 118 12 [1,6,9,10,0,4,0,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25149 : Forces 14 118 11 [1,6,9,10,0,4,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step46661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46662⟩, True.intro⟩, step46663⟩, step46664⟩, True.intro⟩, step46665⟩, step46666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25150 : Forces 14 118 11 [1,6,9,0,10,4,0,0,8,0,0,2,3] [] Required := by
  refine priced 10002 [(176,p 0x6db354936a94730939478e41862083102),(176,p 0x6db35492ea94730939478e41862083102),(177,p 0x6db35492ea94730939478c41862083102),(132,p 0x6db35492a992730839478c41862083102),(1057,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step46667 : Forces 14 118 12 [1,6,9,0,0,4,10,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step85136 : Forces 14 118 13 [1,6,9,11,0,4,10,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85137 : Forces 14 118 13 [1,6,9,11,12,4,10,0,8,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step85138 : Forces 14 118 13 [1,6,9,11,0,4,10,12,8,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step85139 : Forces 14 118 13 [1,6,9,11,0,4,10,0,8,12,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step85140 : Forces 14 118 13 [1,6,9,11,0,4,10,0,8,0,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step46668 : Forces 14 118 12 [1,6,9,11,0,4,10,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85137⟩, True.intro⟩, True.intro⟩, step85138⟩, True.intro⟩, step85139⟩, step85140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46669 : Forces 14 118 12 [1,6,9,0,11,4,10,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46670 : Forces 14 118 12 [1,6,9,0,0,4,10,11,8,0,0,2,3] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa48c520528e29462678e41862083102),(357,p 0xdb2529229481e68841842082102),(1429,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step85141 : Forces 14 118 13 [1,6,9,0,0,4,10,0,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step132186 : Forces 14 118 14 [1,6,9,12,0,4,10,0,8,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step132187 : Forces 14 118 14 [1,6,9,12,13,4,10,0,8,11,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step132188 : Forces 14 118 14 [1,6,9,12,0,4,10,13,8,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step132189 : Forces 14 118 14 [1,6,9,12,0,4,10,0,8,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85142 : Forces 14 118 13 [1,6,9,12,0,4,10,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step132186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132187⟩, True.intro⟩, True.intro⟩, step132188⟩, True.intro⟩, True.intro⟩, step132189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85143 : Forces 14 118 13 [1,6,9,0,12,4,10,0,8,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step132190 : Forces 14 118 14 [1,6,9,0,0,4,10,12,8,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step132191 : Forces 14 118 14 [1,6,9,13,0,4,10,12,8,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step132192 : Forces 14 118 14 [1,6,9,0,13,4,10,12,8,11,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48c5a078c41862083102),(1333,p 0xc5ac2108)] ?_
  decide +kernel

theorem step132193 : Forces 14 118 14 [1,6,9,0,0,4,10,12,8,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85144 : Forces 14 118 13 [1,6,9,0,0,4,10,12,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step132190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132191⟩, step132192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85145 : Forces 14 118 13 [1,6,9,0,0,4,10,0,8,11,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step46671 : Forces 14 118 12 [1,6,9,0,0,4,10,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step85141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85142⟩, step85143⟩, True.intro⟩, True.intro⟩, step85144⟩, True.intro⟩, True.intro⟩, step85145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46672 : Forces 14 118 12 [1,6,9,0,0,4,10,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25151 : Forces 14 118 11 [1,6,9,0,0,4,10,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step46667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46668⟩, step46669⟩, True.intro⟩, True.intro⟩, step46670⟩, True.intro⟩, step46671⟩, step46672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46673 : Forces 14 118 12 [1,6,9,0,0,4,0,10,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step85146 : Forces 14 118 13 [1,6,9,11,0,4,0,10,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step85147 : Forces 14 118 13 [1,6,9,11,12,4,0,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step85148 : Forces 14 118 13 [1,6,9,11,0,4,12,10,8,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step85149 : Forces 14 118 13 [1,6,9,11,0,4,0,10,8,12,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step85150 : Forces 14 118 13 [1,6,9,11,0,4,0,10,8,0,12,2,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step46674 : Forces 14 118 12 [1,6,9,11,0,4,0,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85147⟩, True.intro⟩, step85148⟩, True.intro⟩, True.intro⟩, step85149⟩, step85150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46675 : Forces 14 118 12 [1,6,9,0,11,4,0,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46676 : Forces 14 118 12 [1,6,9,0,0,4,11,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step85151 : Forces 14 118 13 [1,6,9,0,0,4,0,10,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step132194 : Forces 14 118 14 [1,6,9,12,0,4,0,10,8,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step132195 : Forces 14 118 14 [1,6,9,12,13,4,0,10,8,11,0,2,3] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step132196 : Forces 14 118 14 [1,6,9,12,0,4,13,10,8,11,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step132197 : Forces 14 118 14 [1,6,9,12,0,4,0,10,8,11,13,2,3] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step85152 : Forces 14 118 13 [1,6,9,12,0,4,0,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step132194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132195⟩, True.intro⟩, step132196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85153 : Forces 14 118 13 [1,6,9,0,12,4,0,10,8,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step85154 : Forces 14 118 13 [1,6,9,0,0,4,12,10,8,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85155 : Forces 14 118 13 [1,6,9,0,0,4,0,10,8,11,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step46677 : Forces 14 118 12 [1,6,9,0,0,4,0,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step85151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85152⟩, step85153⟩, True.intro⟩, step85154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46678 : Forces 14 118 12 [1,6,9,0,0,4,0,10,8,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25152 : Forces 14 118 11 [1,6,9,0,0,4,0,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step46673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46674⟩, step46675⟩, True.intro⟩, step46676⟩, True.intro⟩, True.intro⟩, step46677⟩, step46678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46679 : Forces 14 118 12 [1,6,9,0,0,4,0,0,8,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step85156 : Forces 14 118 13 [1,6,9,11,0,4,0,0,8,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step85157 : Forces 14 118 13 [1,6,9,11,12,4,0,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step85158 : Forces 14 118 13 [1,6,9,11,0,4,12,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85159 : Forces 14 118 13 [1,6,9,11,0,4,0,12,8,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step85160 : Forces 14 118 13 [1,6,9,11,0,4,0,0,8,10,12,2,3] [] Required := by
  refine collision 0 4 9 13 27 ?_
  decide +kernel

theorem step46680 : Forces 14 118 12 [1,6,9,11,0,4,0,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step85156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85157⟩, True.intro⟩, step85158⟩, step85159⟩, True.intro⟩, True.intro⟩, step85160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46681 : Forces 14 118 12 [1,6,9,0,11,4,0,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46682 : Forces 14 118 12 [1,6,9,0,0,4,11,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step85161 : Forces 14 118 13 [1,6,9,0,0,4,0,11,8,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step132198 : Forces 14 118 14 [1,6,9,12,0,4,0,11,8,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step132199 : Forces 14 118 14 [1,6,9,12,13,4,0,11,8,10,0,2,3] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step132200 : Forces 14 118 14 [1,6,9,12,0,4,13,11,8,10,0,2,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step132201 : Forces 14 118 14 [1,6,9,12,0,4,0,11,8,10,13,2,3] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step85162 : Forces 14 118 13 [1,6,9,12,0,4,0,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step132198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132199⟩, True.intro⟩, step132200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85163 : Forces 14 118 13 [1,6,9,0,12,4,0,11,8,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step85164 : Forces 14 118 13 [1,6,9,0,0,4,12,11,8,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85165 : Forces 14 118 13 [1,6,9,0,0,4,0,11,8,10,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step46683 : Forces 14 118 12 [1,6,9,0,0,4,0,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step85161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85162⟩, step85163⟩, True.intro⟩, step85164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46684 : Forces 14 118 12 [1,6,9,0,0,4,0,0,8,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25153 : Forces 14 118 11 [1,6,9,0,0,4,0,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step46679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46680⟩, step46681⟩, True.intro⟩, step46682⟩, step46683⟩, True.intro⟩, True.intro⟩, step46684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25154 : Forces 14 118 11 [1,6,9,0,0,4,0,0,8,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13290 : Forces 14 118 10 [1,6,9,0,0,4,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25149⟩, step25150⟩, True.intro⟩, step25151⟩, step25152⟩, True.intro⟩, step25153⟩, step25154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25155 : Forces 14 118 11 [1,6,0,9,0,4,0,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step46685 : Forces 14 118 12 [1,6,10,9,0,4,0,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step46686 : Forces 14 118 12 [1,6,10,9,11,4,0,0,8,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step85166 : Forces 14 118 13 [1,6,10,9,0,4,11,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85167 : Forces 14 118 13 [1,6,10,9,12,4,11,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step85168 : Forces 14 118 13 [1,6,10,9,0,4,11,12,8,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6d529491a2948)] ?_
  decide +kernel

theorem step132202 : Forces 14 118 14 [1,6,10,9,0,4,11,0,8,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step132203 : Forces 14 118 14 [1,6,10,9,13,4,11,0,8,12,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step160322 : Forces 14 118 15 [1,6,10,9,0,4,11,13,8,12,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step160323 : Forces 14 118 15 [1,6,10,9,14,4,11,13,8,12,0,2,3] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step160324 : Forces 14 118 15 [1,6,10,9,0,4,11,13,8,12,14,2,3] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step132204 : Forces 14 118 14 [1,6,10,9,0,4,11,13,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step160322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132205 : Forces 14 118 14 [1,6,10,9,0,4,11,0,8,12,13,2,3] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step85169 : Forces 14 118 13 [1,6,10,9,0,4,11,0,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step132202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132203⟩, True.intro⟩, True.intro⟩, step132204⟩, True.intro⟩, True.intro⟩, step132205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85170 : Forces 14 118 13 [1,6,10,9,0,4,11,0,8,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46687 : Forces 14 118 12 [1,6,10,9,0,4,11,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85167⟩, True.intro⟩, True.intro⟩, step85168⟩, True.intro⟩, step85169⟩, step85170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46688 : Forces 14 118 12 [1,6,10,9,0,4,0,11,8,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step46689 : Forces 14 118 12 [1,6,10,9,0,4,0,0,8,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step46690 : Forces 14 118 12 [1,6,10,9,0,4,0,0,8,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25156 : Forces 14 118 11 [1,6,10,9,0,4,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step46685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46686⟩, True.intro⟩, step46687⟩, step46688⟩, True.intro⟩, step46689⟩, step46690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25157 : Forces 14 118 11 [1,6,0,9,10,4,0,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x6db354932a92730939441c834618830c2),(227,p 0x6db35492ea92730839439c834518828c2),(227,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step46691 : Forces 14 118 12 [1,6,0,9,0,4,10,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85171 : Forces 14 118 13 [1,6,11,9,0,4,10,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85172 : Forces 14 118 13 [1,6,11,9,12,4,10,0,8,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step85173 : Forces 14 118 13 [1,6,11,9,0,4,10,12,8,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step85174 : Forces 14 118 13 [1,6,11,9,0,4,10,0,8,12,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step85175 : Forces 14 118 13 [1,6,11,9,0,4,10,0,8,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46692 : Forces 14 118 12 [1,6,11,9,0,4,10,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85172⟩, True.intro⟩, True.intro⟩, step85173⟩, True.intro⟩, step85174⟩, step85175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46693 : Forces 14 118 12 [1,6,0,9,11,4,10,0,8,0,0,2,3] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(454,p 0x1b6cd524a928389418420a34418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step85176 : Forces 14 118 13 [1,6,0,9,0,4,10,11,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step85177 : Forces 14 118 13 [1,6,12,9,0,4,10,11,8,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step85178 : Forces 14 118 13 [1,6,0,9,12,4,10,11,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step85179 : Forces 14 118 13 [1,6,0,9,0,4,10,11,8,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step85180 : Forces 14 118 13 [1,6,0,9,0,4,10,11,8,0,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step46694 : Forces 14 118 12 [1,6,0,9,0,4,10,11,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85177⟩, True.intro⟩, step85178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85179⟩, step85180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85181 : Forces 14 118 13 [1,6,0,9,0,4,10,0,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85182 : Forces 14 118 13 [1,6,12,9,0,4,10,0,8,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step85183 : Forces 14 118 13 [1,6,0,9,12,4,10,0,8,11,0,2,3] [] Required := by
  refine priced 82 [(3,p 0xd9ab50d5a4a94838a418420a34618830c2),(1,p 0xd9ab50d5a4a94838a418420a34418820c2),(2,p 0x6cd5a86ad254941c4a0c2c418820c2),(4,p 0x6cd5a85ad254941c4a0c24418820c2)] ?_
  decide +kernel

theorem step85184 : Forces 14 118 13 [1,6,0,9,0,4,10,12,8,11,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step85185 : Forces 14 118 13 [1,6,0,9,0,4,10,0,8,11,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step46695 : Forces 14 118 12 [1,6,0,9,0,4,10,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step85181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85182⟩, True.intro⟩, step85183⟩, True.intro⟩, True.intro⟩, step85184⟩, True.intro⟩, True.intro⟩, step85185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85186 : Forces 14 118 13 [1,6,0,9,0,4,10,0,8,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85187 : Forces 14 118 13 [1,6,12,9,0,4,10,0,8,0,11,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e21061e3148),(1428,p 0x14a508420314a)] ?_
  decide +kernel

theorem step85188 : Forces 14 118 13 [1,6,0,9,12,4,10,0,8,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step173521 : Forces 14 118 16 [1,6,0,9,0,4,10,12,8,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173522 : Forces 14 118 16 [1,6,15,9,0,4,10,12,8,0,11,2,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step184857 : Forces 14 118 18 [1,6,0,9,15,4,10,12,8,0,11,2,3] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184858 : Forces 14 118 18 [1,6,17,9,15,4,10,12,8,0,11,2,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step184859 : Forces 14 118 18 [1,6,0,9,15,4,10,12,8,17,11,2,3] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step180591 : Forces 14 118 17 [1,6,0,9,15,4,10,12,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step184857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173523 : Forces 14 118 16 [1,6,0,9,15,4,10,12,8,0,11,2,3] [] Required := by
  refine advance 10 13 ?_ step180591
  decide +kernel

theorem step173524 : Forces 14 118 16 [1,6,0,9,0,4,10,12,8,15,11,2,3] [] Required := by
  refine collision 5 8 9 11 26 ?_
  decide +kernel

theorem step160325 : Forces 14 118 15 [1,6,0,9,0,4,10,12,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step173521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173522⟩, True.intro⟩, step173523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132206 : Forces 14 118 14 [1,6,0,9,0,4,10,12,8,0,11,2,3] [] Required := by
  refine advance 5 7 ?_ step160325
  decide +kernel

theorem step85189 : Forces 14 118 13 [1,6,0,9,0,4,10,12,8,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132206
  decide +kernel

theorem step85190 : Forces 14 118 13 [1,6,0,9,0,4,10,0,8,12,11,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x264a0e21061e314824418820c2),(1428,p 0x10840629418c6)] ?_
  decide +kernel

theorem step46696 : Forces 14 118 12 [1,6,0,9,0,4,10,0,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step85186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85187⟩, True.intro⟩, step85188⟩, True.intro⟩, True.intro⟩, step85189⟩, True.intro⟩, step85190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25158 : Forces 14 118 11 [1,6,0,9,0,4,10,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step46691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46692⟩, True.intro⟩, step46693⟩, True.intro⟩, True.intro⟩, step46694⟩, True.intro⟩, step46695⟩, step46696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46697 : Forces 14 118 12 [1,6,0,9,0,4,0,10,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step46698 : Forces 14 118 12 [1,6,11,9,0,4,0,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step46699 : Forces 14 118 12 [1,6,0,9,11,4,0,10,8,0,0,2,3] [] Required := by
  refine priced 10000 [(323,p 0x36d9aa48d520a94730939449c83c618830c2),(215,p 0x36d9aa48b520a92730839439c834618830c2),(107,p 0x36d9aa48b520a92730839439c834518828c2),(215,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step85191 : Forces 14 118 13 [1,6,0,9,0,4,11,10,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step85192 : Forces 14 118 13 [1,6,12,9,0,4,11,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step85193 : Forces 14 118 13 [1,6,0,9,12,4,11,10,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step85194 : Forces 14 118 13 [1,6,0,9,0,4,11,10,8,12,0,2,3] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step132207 : Forces 14 118 14 [1,6,0,9,0,4,11,10,8,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step132208 : Forces 14 118 14 [1,6,13,9,0,4,11,10,8,0,12,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step132209 : Forces 14 118 14 [1,6,0,9,13,4,11,10,8,0,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step132210 : Forces 14 118 14 [1,6,0,9,0,4,11,10,8,13,12,2,3] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step85195 : Forces 14 118 13 [1,6,0,9,0,4,11,10,8,0,12,2,3] [] Required := by
  refine splitGap ?_ step132207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132208⟩, True.intro⟩, step132209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46700 : Forces 14 118 12 [1,6,0,9,0,4,11,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85192⟩, True.intro⟩, step85193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85194⟩, step85195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46701 : Forces 14 118 12 [1,6,0,9,0,4,0,10,8,11,0,2,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad4356918b41528e622394834618830c2),(555,p 0x1b356a16b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step85196 : Forces 14 118 13 [1,6,0,9,0,4,0,10,8,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step85197 : Forces 14 118 13 [1,6,12,9,0,4,0,10,8,0,11,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step85198 : Forces 14 118 13 [1,6,0,9,12,4,0,10,8,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step85199 : Forces 14 118 13 [1,6,0,9,0,4,12,10,8,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step85200 : Forces 14 118 13 [1,6,0,9,0,4,0,10,8,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step46702 : Forces 14 118 12 [1,6,0,9,0,4,0,10,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step85196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85197⟩, True.intro⟩, step85198⟩, True.intro⟩, step85199⟩, True.intro⟩, True.intro⟩, step85200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25159 : Forces 14 118 11 [1,6,0,9,0,4,0,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step46697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46698⟩, True.intro⟩, step46699⟩, True.intro⟩, step46700⟩, True.intro⟩, True.intro⟩, step46701⟩, step46702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25160 : Forces 14 118 11 [1,6,0,9,0,4,0,0,8,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step46703 : Forces 14 118 12 [1,6,0,9,0,4,0,0,8,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step46704 : Forces 14 118 12 [1,6,11,9,0,4,0,0,8,0,10,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x3652924d120e61a3148),(1666,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step46705 : Forces 14 118 12 [1,6,0,9,11,4,0,0,8,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46706 : Forces 14 118 12 [1,6,0,9,0,4,11,0,8,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step132211 : Forces 14 118 14 [1,6,0,9,0,4,0,11,8,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132212 : Forces 14 118 14 [1,6,13,9,0,4,0,11,8,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step160326 : Forces 14 118 15 [1,6,0,9,13,4,0,11,8,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160327 : Forces 14 118 15 [1,6,14,9,13,4,0,11,8,0,10,2,3] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step180592 : Forces 14 118 17 [1,6,0,9,13,4,14,11,8,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180593 : Forces 14 118 17 [1,6,16,9,13,4,14,11,8,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step180594 : Forces 14 118 17 [1,6,0,9,13,4,14,11,8,16,10,2,3] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step173525 : Forces 14 118 16 [1,6,0,9,13,4,14,11,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step180592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160328 : Forces 14 118 15 [1,6,0,9,13,4,14,11,8,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173525
  decide +kernel

theorem step160329 : Forces 14 118 15 [1,6,0,9,13,4,0,11,8,14,10,2,3] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step132213 : Forces 14 118 14 [1,6,0,9,13,4,0,11,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step160326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160328⟩, True.intro⟩, True.intro⟩, step160329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160330 : Forces 14 118 15 [1,6,0,9,0,4,13,11,8,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step180595 : Forces 14 118 17 [1,6,14,9,0,4,13,11,8,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0x366a922d4814a3911ca40c51852882942),(2,p 0x36529229481e3148),(2,p 0xa528314a)] ?_
  decide +kernel

theorem step180596 : Forces 14 118 17 [1,6,14,9,16,4,13,11,8,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step180597 : Forces 14 118 17 [1,6,14,9,0,4,13,11,8,16,10,2,3] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step173526 : Forces 14 118 16 [1,6,14,9,0,4,13,11,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step180595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160331 : Forces 14 118 15 [1,6,14,9,0,4,13,11,8,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173526
  decide +kernel

theorem step180598 : Forces 14 118 17 [1,6,0,9,14,4,13,11,8,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180599 : Forces 14 118 17 [1,6,16,9,14,4,13,11,8,0,10,2,3] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step180600 : Forces 14 118 17 [1,6,0,9,14,4,13,11,8,16,10,2,3] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step173527 : Forces 14 118 16 [1,6,0,9,14,4,13,11,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step180598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160332 : Forces 14 118 15 [1,6,0,9,14,4,13,11,8,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173527
  decide +kernel

theorem step160333 : Forces 14 118 15 [1,6,0,9,0,4,13,11,8,14,10,2,3] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step132214 : Forces 14 118 14 [1,6,0,9,0,4,13,11,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step160330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160331⟩, True.intro⟩, step160332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132215 : Forces 14 118 14 [1,6,0,9,0,4,0,11,8,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step85201 : Forces 14 118 13 [1,6,0,9,0,4,0,11,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step132211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132212⟩, True.intro⟩, step132213⟩, True.intro⟩, step132214⟩, True.intro⟩, True.intro⟩, step132215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46707 : Forces 14 118 12 [1,6,0,9,0,4,0,11,8,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85201
  decide +kernel

theorem step46708 : Forces 14 118 12 [1,6,0,9,0,4,0,0,8,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step25161 : Forces 14 118 11 [1,6,0,9,0,4,0,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step46703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46704⟩, True.intro⟩, step46705⟩, True.intro⟩, step46706⟩, step46707⟩, True.intro⟩, step46708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13291 : Forces 14 118 10 [1,6,0,9,0,4,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25156⟩, True.intro⟩, step25157⟩, True.intro⟩, step25158⟩, step25159⟩, True.intro⟩, step25160⟩, step25161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25162 : Forces 14 118 11 [1,6,0,0,9,4,0,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step25163 : Forces 14 118 11 [1,6,10,0,9,4,0,0,8,0,0,2,3] [] Required := by
  refine priced 10002 [(176,p 0x6db354936a94730939478e41862083102),(176,p 0x6db35492ea94730939478e41862083102),(177,p 0x6db35492ea94730939478c41862083102),(132,p 0x6db35492a992730839478c41862083102),(1057,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step25164 : Forces 14 118 11 [1,6,0,10,9,4,0,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x6db354932a92730939441c834618830c2),(227,p 0x6db35492ea92730839439c834518828c2),(227,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step46709 : Forces 14 118 12 [1,6,0,0,9,4,10,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step46710 : Forces 14 118 12 [1,6,11,0,9,4,10,0,8,0,0,2,3] [] Required := by
  refine priced 33 [(2,p 0x36d9aa495290714830941478e41862083102),(2,p 0x1b54a52499083884182108),(3,p 0x36a94a4884202108)] ?_
  decide +kernel

theorem step46711 : Forces 14 118 12 [1,6,0,11,9,4,10,0,8,0,0,2,3] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(454,p 0x1b6cd524a928389418420a34418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step46712 : Forces 14 118 12 [1,6,0,0,9,4,10,11,8,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x36d9aa48d520528e294614a2913c618830c2),(1,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step46713 : Forces 14 118 12 [1,6,0,0,9,4,10,0,8,11,0,2,3] [] Required := by
  refine priced 10000 [(563,p 0x366ad4356932520e290612828f34618830c2),(282,p 0x366ad435692a4a0e250610828f2c418820c2),(423,p 0x356b1084091c318818c2)] ?_
  decide +kernel

theorem step46714 : Forces 14 118 12 [1,6,0,0,9,4,10,0,8,0,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step25165 : Forces 14 118 11 [1,6,0,0,9,4,10,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step46709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46710⟩, step46711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46712⟩, True.intro⟩, step46713⟩, step46714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25166 : Forces 14 118 11 [1,6,0,0,9,4,0,10,8,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step25167 : Forces 14 118 11 [1,6,0,0,9,4,0,0,8,10,0,2,3] [] Required := by
  refine priced 9999 [(622,p 0x6cd5a86ad265528e612728f34618830c2),(125,p 0x6cd5a86ad255324e610728f34418820c2),(41,p 0x6cd5a862d24d11ce60e728d24318818c2),(166,p 0x3662d44d11ce60e728b1c318818c2),(291,p 0x356b2278e73091c318818c2)] ?_
  decide +kernel

theorem step25168 : Forces 14 118 11 [1,6,0,0,9,4,0,0,8,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a5111ce71218c6)] ?_
  decide +kernel

theorem step13292 : Forces 14 118 10 [1,6,0,0,9,4,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25163⟩, step25164⟩, True.intro⟩, True.intro⟩, step25165⟩, step25166⟩, True.intro⟩, step25167⟩, step25168⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
