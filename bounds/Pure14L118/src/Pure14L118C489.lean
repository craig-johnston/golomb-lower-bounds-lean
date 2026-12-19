import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32638 : Forces 14 118 11 [1,3,0,0,0,8,0,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32639 : Forces 14 118 11 [1,3,10,0,0,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step61668 : Forces 14 118 12 [1,3,0,10,0,8,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step61669 : Forces 14 118 12 [1,3,11,10,0,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step106690 : Forces 14 118 13 [1,3,0,10,11,8,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step106691 : Forces 14 118 13 [1,3,12,10,11,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step146176 : Forces 14 118 14 [1,3,0,10,11,8,12,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146177 : Forces 14 118 14 [1,3,13,10,11,8,12,6,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step146178 : Forces 14 118 14 [1,3,0,10,11,8,12,6,9,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146179 : Forces 14 118 14 [1,3,0,10,11,8,12,6,9,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106692 : Forces 14 118 13 [1,3,0,10,11,8,12,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step146176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146178⟩, step146179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106693 : Forces 14 118 13 [1,3,0,10,11,8,0,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step106694 : Forces 14 118 13 [1,3,0,10,11,8,0,6,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61670 : Forces 14 118 12 [1,3,0,10,11,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106692⟩, True.intro⟩, True.intro⟩, step106693⟩, step106694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106695 : Forces 14 118 13 [1,3,0,10,0,8,11,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step106696 : Forces 14 118 13 [1,3,12,10,0,8,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step146180 : Forces 14 118 14 [1,3,0,10,12,8,11,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146181 : Forces 14 118 14 [1,3,13,10,12,8,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step146182 : Forces 14 118 14 [1,3,0,10,12,8,11,6,9,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146183 : Forces 14 118 14 [1,3,0,10,12,8,11,6,9,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106697 : Forces 14 118 13 [1,3,0,10,12,8,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step146180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146182⟩, step146183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146184 : Forces 14 118 14 [1,3,0,10,0,8,11,6,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146185 : Forces 14 118 14 [1,3,13,10,0,8,11,6,9,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step146186 : Forces 14 118 14 [1,3,0,10,13,8,11,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146187 : Forces 14 118 14 [1,3,0,10,0,8,11,6,9,12,13,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step106698 : Forces 14 118 13 [1,3,0,10,0,8,11,6,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step146184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146185⟩, True.intro⟩, step146186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106699 : Forces 14 118 13 [1,3,0,10,0,8,11,6,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61671 : Forces 14 118 12 [1,3,0,10,0,8,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106696⟩, True.intro⟩, step106697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106698⟩, step106699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106700 : Forces 14 118 13 [1,3,0,10,0,8,0,6,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step106701 : Forces 14 118 13 [1,3,12,10,0,8,0,6,9,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step106702 : Forces 14 118 13 [1,3,0,10,12,8,0,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step106703 : Forces 14 118 13 [1,3,0,10,0,8,12,6,9,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step106704 : Forces 14 118 13 [1,3,0,10,0,8,0,6,9,11,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61672 : Forces 14 118 12 [1,3,0,10,0,8,0,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step106700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106701⟩, True.intro⟩, step106702⟩, True.intro⟩, step106703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106705 : Forces 14 118 13 [1,3,0,10,0,8,0,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step106706 : Forces 14 118 13 [1,3,12,10,0,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146188 : Forces 14 118 14 [1,3,0,10,12,8,0,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146189 : Forces 14 118 14 [1,3,13,10,12,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step166648 : Forces 14 118 15 [1,3,0,10,12,8,13,6,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166649 : Forces 14 118 15 [1,3,14,10,12,8,13,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step166650 : Forces 14 118 15 [1,3,0,10,12,8,13,6,9,14,11,5,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step146190 : Forces 14 118 14 [1,3,0,10,12,8,13,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step166648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146191 : Forces 14 118 14 [1,3,0,10,12,8,0,6,9,13,11,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step106707 : Forces 14 118 13 [1,3,0,10,12,8,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step146188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146190⟩, True.intro⟩, True.intro⟩, step146191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106708 : Forces 14 118 13 [1,3,0,10,0,8,12,6,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step106709 : Forces 14 118 13 [1,3,0,10,0,8,0,6,9,12,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61673 : Forces 14 118 12 [1,3,0,10,0,8,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step106705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106706⟩, True.intro⟩, step106707⟩, True.intro⟩, step106708⟩, True.intro⟩, True.intro⟩, step106709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32640 : Forces 14 118 11 [1,3,0,10,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61669⟩, True.intro⟩, step61670⟩, True.intro⟩, step61671⟩, True.intro⟩, True.intro⟩, step61672⟩, step61673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61674 : Forces 14 118 12 [1,3,0,0,10,8,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step61675 : Forces 14 118 12 [1,3,11,0,10,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step106710 : Forces 14 118 13 [1,3,0,11,10,8,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step106711 : Forces 14 118 13 [1,3,12,11,10,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step106712 : Forces 14 118 13 [1,3,0,11,10,8,12,6,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106713 : Forces 14 118 13 [1,3,0,11,10,8,0,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step146192 : Forces 14 118 14 [1,3,0,11,10,8,0,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146193 : Forces 14 118 14 [1,3,13,11,10,8,0,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146194 : Forces 14 118 14 [1,3,0,11,10,8,13,6,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step146195 : Forces 14 118 14 [1,3,0,11,10,8,0,6,9,13,12,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step106714 : Forces 14 118 13 [1,3,0,11,10,8,0,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step146192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146194⟩, True.intro⟩, True.intro⟩, step146195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61676 : Forces 14 118 12 [1,3,0,11,10,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106712⟩, True.intro⟩, True.intro⟩, step106713⟩, step106714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106715 : Forces 14 118 13 [1,3,0,0,10,8,11,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step106716 : Forces 14 118 13 [1,3,12,0,10,8,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step146196 : Forces 14 118 14 [1,3,0,12,10,8,11,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146197 : Forces 14 118 14 [1,3,13,12,10,8,11,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step146198 : Forces 14 118 14 [1,3,0,12,10,8,11,6,9,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146199 : Forces 14 118 14 [1,3,0,12,10,8,11,6,9,0,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step106717 : Forces 14 118 13 [1,3,0,12,10,8,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step146196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146198⟩, step146199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106718 : Forces 14 118 13 [1,3,0,0,10,8,11,6,9,12,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x6cd5a86ad2356816b39134618830c2),(333,p 0x1ab5891c318818c2),(333,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step106719 : Forces 14 118 13 [1,3,0,0,10,8,11,6,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61677 : Forces 14 118 12 [1,3,0,0,10,8,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106716⟩, step106717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106718⟩, step106719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106720 : Forces 14 118 13 [1,3,0,0,10,8,0,6,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step106721 : Forces 14 118 13 [1,3,12,0,10,8,0,6,9,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step106722 : Forces 14 118 13 [1,3,0,12,10,8,0,6,9,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step106723 : Forces 14 118 13 [1,3,0,0,10,8,12,6,9,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step106724 : Forces 14 118 13 [1,3,0,0,10,8,0,6,9,11,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step61678 : Forces 14 118 12 [1,3,0,0,10,8,0,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step106720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106721⟩, step106722⟩, True.intro⟩, True.intro⟩, step106723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61679 : Forces 14 118 12 [1,3,0,0,10,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32641 : Forces 14 118 11 [1,3,0,0,10,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61675⟩, step61676⟩, True.intro⟩, True.intro⟩, step61677⟩, True.intro⟩, True.intro⟩, step61678⟩, step61679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61680 : Forces 14 118 12 [1,3,0,0,0,8,10,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step61681 : Forces 14 118 12 [1,3,11,0,0,8,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step106725 : Forces 14 118 13 [1,3,0,11,0,8,10,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step106726 : Forces 14 118 13 [1,3,12,11,0,8,10,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step146200 : Forces 14 118 14 [1,3,0,11,12,8,10,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146201 : Forces 14 118 14 [1,3,13,11,12,8,10,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step146202 : Forces 14 118 14 [1,3,0,11,12,8,10,6,9,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146203 : Forces 14 118 14 [1,3,0,11,12,8,10,6,9,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106727 : Forces 14 118 13 [1,3,0,11,12,8,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step146200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146202⟩, step146203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146204 : Forces 14 118 14 [1,3,0,11,0,8,10,6,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146205 : Forces 14 118 14 [1,3,13,11,0,8,10,6,9,12,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step146206 : Forces 14 118 14 [1,3,0,11,13,8,10,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146207 : Forces 14 118 14 [1,3,0,11,0,8,10,6,9,12,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106728 : Forces 14 118 13 [1,3,0,11,0,8,10,6,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step146204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146205⟩, True.intro⟩, step146206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146208 : Forces 14 118 14 [1,3,0,11,0,8,10,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146209 : Forces 14 118 14 [1,3,13,11,0,8,10,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146210 : Forces 14 118 14 [1,3,0,11,13,8,10,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step146211 : Forces 14 118 14 [1,3,0,11,0,8,10,6,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step106729 : Forces 14 118 13 [1,3,0,11,0,8,10,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step146208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146209⟩, True.intro⟩, step146210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61682 : Forces 14 118 12 [1,3,0,11,0,8,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106726⟩, True.intro⟩, step106727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106728⟩, step106729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106730 : Forces 14 118 13 [1,3,0,0,11,8,10,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step106731 : Forces 14 118 13 [1,3,12,0,11,8,10,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step146212 : Forces 14 118 14 [1,3,0,12,11,8,10,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146213 : Forces 14 118 14 [1,3,13,12,11,8,10,6,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step146214 : Forces 14 118 14 [1,3,0,12,11,8,10,6,9,13,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step146215 : Forces 14 118 14 [1,3,0,12,11,8,10,6,9,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106732 : Forces 14 118 13 [1,3,0,12,11,8,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step146212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146214⟩, step146215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106733 : Forces 14 118 13 [1,3,0,0,11,8,10,6,9,12,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x6cd5a86ad2356816b39134618830c2),(333,p 0x1ab5891c318818c2),(333,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step106734 : Forces 14 118 13 [1,3,0,0,11,8,10,6,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61683 : Forces 14 118 12 [1,3,0,0,11,8,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106731⟩, step106732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106733⟩, step106734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106735 : Forces 14 118 13 [1,3,0,0,0,8,10,6,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step106736 : Forces 14 118 13 [1,3,12,0,0,8,10,6,9,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step146216 : Forces 14 118 14 [1,3,0,12,0,8,10,6,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146217 : Forces 14 118 14 [1,3,13,12,0,8,10,6,9,11,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step146218 : Forces 14 118 14 [1,3,0,12,13,8,10,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step146219 : Forces 14 118 14 [1,3,0,12,0,8,10,6,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step106737 : Forces 14 118 13 [1,3,0,12,0,8,10,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step146216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146217⟩, True.intro⟩, step146218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106738 : Forces 14 118 13 [1,3,0,0,12,8,10,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step106739 : Forces 14 118 13 [1,3,0,0,0,8,10,6,9,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x44f34518828c2),(2,p 0x3cd24418820c2),(2,p 0x3491c318818c2)] ?_
  decide +kernel

theorem step61684 : Forces 14 118 12 [1,3,0,0,0,8,10,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step106735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106736⟩, step106737⟩, step106738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61685 : Forces 14 118 12 [1,3,0,0,0,8,10,6,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32642 : Forces 14 118 11 [1,3,0,0,0,8,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61681⟩, step61682⟩, step61683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61684⟩, step61685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61686 : Forces 14 118 12 [1,3,0,0,0,8,0,6,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step61687 : Forces 14 118 12 [1,3,11,0,0,8,0,6,9,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step106740 : Forces 14 118 13 [1,3,0,11,0,8,0,6,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step106741 : Forces 14 118 13 [1,3,12,11,0,8,0,6,9,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step106742 : Forces 14 118 13 [1,3,0,11,12,8,0,6,9,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step146220 : Forces 14 118 14 [1,3,0,11,0,8,12,6,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146221 : Forces 14 118 14 [1,3,13,11,0,8,12,6,9,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step146222 : Forces 14 118 14 [1,3,0,11,13,8,12,6,9,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146223 : Forces 14 118 14 [1,3,0,11,0,8,12,6,9,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106743 : Forces 14 118 13 [1,3,0,11,0,8,12,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step146220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146221⟩, True.intro⟩, step146222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106744 : Forces 14 118 13 [1,3,0,11,0,8,0,6,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61688 : Forces 14 118 12 [1,3,0,11,0,8,0,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step106740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106741⟩, True.intro⟩, step106742⟩, True.intro⟩, step106743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61689 : Forces 14 118 12 [1,3,0,0,11,8,0,6,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step61690 : Forces 14 118 12 [1,3,0,0,0,8,11,6,9,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step61691 : Forces 14 118 12 [1,3,0,0,0,8,0,6,9,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32643 : Forces 14 118 11 [1,3,0,0,0,8,0,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step61686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61687⟩, step61688⟩, step61689⟩, True.intro⟩, step61690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32644 : Forces 14 118 11 [1,3,0,0,0,8,0,6,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step17501 : Forces 14 118 10 [1,3,0,0,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step32638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32639⟩, step32640⟩, step32641⟩, True.intro⟩, step32642⟩, True.intro⟩, True.intro⟩, step32643⟩, step32644⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
