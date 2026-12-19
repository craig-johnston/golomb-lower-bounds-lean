import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11086 : Forces 14 118 9 [1,0,0,6,0,4,0,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38776 : Forces 14 118 11 [1,8,0,6,0,4,0,0,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step38777 : Forces 14 118 11 [1,8,10,6,0,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1b6cb524aa649cc3c62903146)] ?_
  decide +kernel

theorem step38778 : Forces 14 118 11 [1,8,0,6,10,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step38779 : Forces 14 118 11 [1,8,0,6,0,4,10,0,7,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step73767 : Forces 14 118 12 [1,8,0,6,0,4,0,10,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73768 : Forces 14 118 12 [1,8,11,6,0,4,0,10,7,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step73769 : Forces 14 118 12 [1,8,0,6,11,4,0,10,7,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step121169 : Forces 14 118 13 [1,8,0,6,0,4,11,10,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121170 : Forces 14 118 13 [1,8,12,6,0,4,11,10,7,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step121171 : Forces 14 118 13 [1,8,0,6,12,4,11,10,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step121172 : Forces 14 118 13 [1,8,0,6,0,4,11,10,7,12,0,3,2] [] Required := by
  refine priced 10001 [(267,p 0x6cd5a86ad235682641483c618830c2),(133,p 0x366ad435692239482c418820c2),(933,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step121173 : Forces 14 118 13 [1,8,0,6,0,4,11,10,7,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step73770 : Forces 14 118 12 [1,8,0,6,0,4,11,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step121169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121170⟩, True.intro⟩, step121171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121172⟩, step121173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73771 : Forces 14 118 12 [1,8,0,6,0,4,0,10,7,11,0,3,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0xd9ab51324e61e314824418820c2),(334,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step121174 : Forces 14 118 13 [1,8,0,6,0,4,0,10,7,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step154684 : Forces 14 118 14 [1,8,12,6,0,4,0,10,7,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154685 : Forces 14 118 14 [1,8,12,6,13,4,0,10,7,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step154686 : Forces 14 118 14 [1,8,12,6,0,4,13,10,7,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step154687 : Forces 14 118 14 [1,8,12,6,0,4,0,10,7,13,11,3,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step121175 : Forces 14 118 13 [1,8,12,6,0,4,0,10,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step154684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154685⟩, True.intro⟩, step154686⟩, True.intro⟩, True.intro⟩, step154687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121176 : Forces 14 118 13 [1,8,0,6,12,4,0,10,7,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121177 : Forces 14 118 13 [1,8,0,6,0,4,12,10,7,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121178 : Forces 14 118 13 [1,8,0,6,0,4,0,10,7,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73772 : Forces 14 118 12 [1,8,0,6,0,4,0,10,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step121174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121175⟩, True.intro⟩, step121176⟩, True.intro⟩, step121177⟩, True.intro⟩, True.intro⟩, step121178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38780 : Forces 14 118 11 [1,8,0,6,0,4,0,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step73767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73768⟩, True.intro⟩, step73769⟩, True.intro⟩, step73770⟩, True.intro⟩, True.intro⟩, step73771⟩, step73772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38781 : Forces 14 118 11 [1,8,0,6,0,4,0,0,7,10,0,3,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a86ad26d528e622414834618830c2),(445,p 0x6cd5a86ad255524e61e394834518828c2),(222,p 0x6cd5a86ad255524e61e39482c418820c2),(222,p 0x366ad455320e61a314824418820c2),(222,p 0x2239ce)] ?_
  decide +kernel

theorem step73773 : Forces 14 118 12 [1,8,0,6,0,4,0,0,7,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step73774 : Forces 14 118 12 [1,8,11,6,0,4,0,0,7,0,10,3,2] [] Required := by
  refine priced 10000 [(238,p 0x1b35492a992730f1ca40c51852882942),(476,p 0x6cd524aa649cc3c62902946),(1191,p 0x2e52924d120e61a3148)] ?_
  decide +kernel

theorem step73775 : Forces 14 118 12 [1,8,0,6,11,4,0,0,7,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step73776 : Forces 14 118 12 [1,8,0,6,0,4,11,0,7,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step121179 : Forces 14 118 13 [1,8,0,6,0,4,0,11,7,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121180 : Forces 14 118 13 [1,8,12,6,0,4,0,11,7,0,10,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step121181 : Forces 14 118 13 [1,8,0,6,12,4,0,11,7,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step170650 : Forces 14 118 15 [1,8,0,6,0,4,12,11,7,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170651 : Forces 14 118 15 [1,8,14,6,0,4,12,11,7,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step170652 : Forces 14 118 15 [1,8,0,6,14,4,12,11,7,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step170653 : Forces 14 118 15 [1,8,0,6,0,4,12,11,7,14,10,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step154688 : Forces 14 118 14 [1,8,0,6,0,4,12,11,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step170650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170651⟩, True.intro⟩, step170652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121182 : Forces 14 118 13 [1,8,0,6,0,4,12,11,7,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154688
  decide +kernel

theorem step121183 : Forces 14 118 13 [1,8,0,6,0,4,0,11,7,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73777 : Forces 14 118 12 [1,8,0,6,0,4,0,11,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step121179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121180⟩, True.intro⟩, step121181⟩, True.intro⟩, step121182⟩, True.intro⟩, True.intro⟩, step121183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73778 : Forces 14 118 12 [1,8,0,6,0,4,0,0,7,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step38782 : Forces 14 118 11 [1,8,0,6,0,4,0,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step73773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73774⟩, True.intro⟩, step73775⟩, True.intro⟩, step73776⟩, step73777⟩, True.intro⟩, step73778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20859 : Forces 14 118 10 [1,8,0,6,0,4,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step38776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38777⟩, True.intro⟩, step38778⟩, True.intro⟩, step38779⟩, step38780⟩, True.intro⟩, step38781⟩, step38782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11087 : Forces 14 118 9 [1,8,0,6,0,4,0,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20859
  decide +kernel

theorem step11088 : Forces 14 118 9 [1,0,8,6,0,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0xdb65a9255324e61e394818a3122082),(715,p 0xdb65a9255324e61a314818a3122082)] ?_
  decide +kernel

theorem step11089 : Forces 14 118 9 [1,0,0,6,8,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a925d524e61072873906962882),(217,p 0xd94a51344739838e1882)] ?_
  decide +kernel

theorem step11090 : Forces 14 118 9 [1,0,0,6,0,4,8,0,7,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step20860 : Forces 14 118 10 [1,0,0,6,0,4,0,8,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73779 : Forces 14 118 12 [1,9,0,6,0,4,0,8,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73780 : Forces 14 118 12 [1,9,11,6,0,4,0,8,7,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9229482649cc3c62903146)] ?_
  decide +kernel

theorem step73781 : Forces 14 118 12 [1,9,0,6,11,4,0,8,7,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step73782 : Forces 14 118 12 [1,9,0,6,0,4,11,8,7,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step73783 : Forces 14 118 12 [1,9,0,6,0,4,0,8,7,11,0,3,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0xd9ab51324e61e314824418820c2),(334,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step121184 : Forces 14 118 13 [1,9,0,6,0,4,0,8,7,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step154689 : Forces 14 118 14 [1,9,12,6,0,4,0,8,7,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154690 : Forces 14 118 14 [1,9,12,6,13,4,0,8,7,0,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step154691 : Forces 14 118 14 [1,9,12,6,0,4,13,8,7,0,11,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step154692 : Forces 14 118 14 [1,9,12,6,0,4,0,8,7,13,11,3,2] [] Required := by
  refine collision 1 4 9 12 27 ?_
  decide +kernel

theorem step121185 : Forces 14 118 13 [1,9,12,6,0,4,0,8,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step154689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154690⟩, True.intro⟩, step154691⟩, True.intro⟩, True.intro⟩, step154692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121186 : Forces 14 118 13 [1,9,0,6,12,4,0,8,7,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121187 : Forces 14 118 13 [1,9,0,6,0,4,12,8,7,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121188 : Forces 14 118 13 [1,9,0,6,0,4,0,8,7,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73784 : Forces 14 118 12 [1,9,0,6,0,4,0,8,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step121184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121185⟩, True.intro⟩, step121186⟩, True.intro⟩, step121187⟩, True.intro⟩, True.intro⟩, step121188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38783 : Forces 14 118 11 [1,9,0,6,0,4,0,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step73779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73780⟩, True.intro⟩, step73781⟩, True.intro⟩, step73782⟩, True.intro⟩, True.intro⟩, step73783⟩, step73784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20861 : Forces 14 118 10 [1,9,0,6,0,4,0,8,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38783
  decide +kernel

theorem step20862 : Forces 14 118 10 [1,0,9,6,0,4,0,8,7,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step20863 : Forces 14 118 10 [1,0,0,6,9,4,0,8,7,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step20864 : Forces 14 118 10 [1,0,0,6,0,4,9,8,7,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x6db35491aa40a51c528c4c929089a3082),(1053,p 0x1b6ca52452903c62904922082)] ?_
  decide +kernel

theorem step20865 : Forces 14 118 10 [1,0,0,6,0,4,0,8,7,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d682a49cc4472906962882),(1,p 0x1b356a2641cc3c62904922082)] ?_
  decide +kernel

theorem step20866 : Forces 14 118 10 [1,0,0,6,0,4,0,8,7,0,9,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step11091 : Forces 14 118 9 [1,0,0,6,0,4,0,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step20860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20861⟩, step20862⟩, True.intro⟩, step20863⟩, True.intro⟩, step20864⟩, True.intro⟩, True.intro⟩, step20865⟩, step20866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11092 : Forces 14 118 9 [1,0,0,6,0,4,0,0,7,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa49cc4472906962882),(1,p 0x6cd5a8aa641cc3c62904922082)] ?_
  decide +kernel

theorem step11093 : Forces 14 118 9 [1,0,0,6,0,4,0,0,7,0,8,3,2] [] Required := by
  refine priced 10006 [(132,p 0x6cd524daa49cc4c829079a3082),(263,p 0x6cd524aa649cc3c72906962882),(658,p 0x6cd524aa649cc3c72906922082),(394,p 0x4c739c38a1082),(527,p 0x111ce70a1082),(394,p 0x21080a1082)] ?_
  decide +kernel

theorem step4716 : Forces 14 118 8 [1,0,0,6,0,4,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step11086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11087⟩, step11088⟩, True.intro⟩, step11089⟩, True.intro⟩, step11090⟩, step11091⟩, True.intro⟩, step11092⟩, step11093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4717 : Forces 14 118 8 [1,0,0,6,0,4,0,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(208,p 0x1b356a36daa51cc44829069a3082),(209,p 0x1b356a36aaa49cc4472906962882),(208,p 0x1b356a36aa649cc3c72906922082),(625,p 0x1b356a2aaa641cc3c62904922082)] ?_
  decide +kernel

theorem step4718 : Forces 14 118 8 [1,0,0,6,0,4,0,0,0,0,7,3,2] [] Required := by
  refine priced 10002 [(187,p 0xdb6da649cc44829069a3082),(615,p 0xdb6aa649cc4472906922082),(440,p 0xdaa9a241cc3462904922082),(22,p 0xaa69a241cc34629048e1882),(110,p 0x1344739c38a1082),(637,p 0x4d11ce70a1082),(110,p 0x1321080a1082)] ?_
  decide +kernel

theorem step4719 : Forces 14 118 8 [1,0,0,0,6,4,0,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc20e51e6962882),(2,p 0x36daaaa641cc1ce51a4922082),(2,p 0x1b5534d11ce61238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20867 : Forces 14 118 10 [1,7,0,0,6,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step20868 : Forces 14 118 10 [1,7,9,0,6,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0xdb6daea92730939478c41862083102),(715,p 0x6d54d13c73982108),(357,p 0xcaa9a239ce),(357,p 0x2a9a239ce),(714,p 0xa5284210)] ?_
  decide +kernel

theorem step20869 : Forces 14 118 10 [1,7,0,9,6,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0xdb6db6a92730939441c834618830c2),(417,p 0xdb6daea92730839441c834618830c2),(208,p 0xdb6dae992730839441c834618830c2),(417,p 0x36aa689e39cc)] ?_
  decide +kernel

theorem step20870 : Forces 14 118 10 [1,7,0,0,6,4,9,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(735,p 0xdb6daa520e250612828f34518828c2),(221,p 0xdb6aa64a0e210610828d24318818c2),(147,p 0x36baa990838b1c318818c2),(147,p 0x36baa890838b1c318818c2),(147,p 0x36aa6890838b1c318818c2),(147,p 0x36aa689083891c318818c2)] ?_
  decide +kernel

theorem step73785 : Forces 14 118 12 [1,7,0,0,6,4,0,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step121189 : Forces 14 118 13 [1,7,11,0,6,4,0,9,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step121190 : Forces 14 118 13 [1,7,11,12,6,4,0,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step121191 : Forces 14 118 13 [1,7,11,0,6,4,12,9,0,0,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x36db65a50292714930949488e41862083102),(454,p 0x1b55525281a2106),(1364,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step154693 : Forces 14 118 14 [1,7,11,0,6,4,0,9,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step154694 : Forces 14 118 14 [1,7,11,13,6,4,0,9,12,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step154695 : Forces 14 118 14 [1,7,11,0,6,4,13,9,12,0,0,3,2] [] Required := by
  refine priced 10003 [(435,p 0xdb66a92314814a38a51888e41862083102),(1739,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step170654 : Forces 14 118 15 [1,7,11,0,6,4,0,9,12,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170655 : Forces 14 118 15 [1,7,11,14,6,4,0,9,12,13,0,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step170656 : Forces 14 118 15 [1,7,11,0,6,4,14,9,12,13,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step170657 : Forces 14 118 15 [1,7,11,0,6,4,0,9,12,13,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154696 : Forces 14 118 14 [1,7,11,0,6,4,0,9,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step170654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170655⟩, True.intro⟩, True.intro⟩, step170656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154697 : Forces 14 118 14 [1,7,11,0,6,4,0,9,12,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121192 : Forces 14 118 13 [1,7,11,0,6,4,0,9,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step154693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154694⟩, True.intro⟩, True.intro⟩, step154695⟩, True.intro⟩, True.intro⟩, step154696⟩, step154697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154698 : Forces 14 118 14 [1,7,11,0,6,4,0,9,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step154699 : Forces 14 118 14 [1,7,11,13,6,4,0,9,0,12,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step154700 : Forces 14 118 14 [1,7,11,0,6,4,13,9,0,12,0,3,2] [] Required := by
  refine priced 42 [(2,p 0x1b356a366a50292714930949488e41862083102),(3,p 0xd9ab51525281a2106)] ?_
  decide +kernel

theorem step170658 : Forces 14 118 15 [1,7,11,0,6,4,0,9,13,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170659 : Forces 14 118 15 [1,7,11,14,6,4,0,9,13,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step170660 : Forces 14 118 15 [1,7,11,0,6,4,14,9,13,12,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step170661 : Forces 14 118 15 [1,7,11,0,6,4,0,9,13,12,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154701 : Forces 14 118 14 [1,7,11,0,6,4,0,9,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step170658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170659⟩, True.intro⟩, True.intro⟩, step170660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154702 : Forces 14 118 14 [1,7,11,0,6,4,0,9,0,12,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121193 : Forces 14 118 13 [1,7,11,0,6,4,0,9,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step154698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154699⟩, True.intro⟩, True.intro⟩, step154700⟩, True.intro⟩, step154701⟩, True.intro⟩, step154702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121194 : Forces 14 118 13 [1,7,11,0,6,4,0,9,0,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step73786 : Forces 14 118 12 [1,7,11,0,6,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step121189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121190⟩, True.intro⟩, True.intro⟩, step121191⟩, True.intro⟩, step121192⟩, step121193⟩, step121194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73787 : Forces 14 118 12 [1,7,0,11,6,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db6cb4a0a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step73788 : Forces 14 118 12 [1,7,0,0,6,4,11,9,0,0,0,3,2] [] Required := by
  refine priced 9997 [(282,p 0x6db6cd4a0524e29261492913c618830c2),(113,p 0x6db6cc4a0524e29261292913c618830c2),(735,p 0xdb2a92940d24318818c2),(565,p 0xdaaa92940b1c318818c2),(226,p 0xa52818c6)] ?_
  decide +kernel

theorem step73789 : Forces 14 118 12 [1,7,0,0,6,4,0,9,11,0,0,3,2] [] Required := by
  refine priced 10004 [(444,p 0x6db35491aa41528e61272913c618830c2),(223,p 0x6db35491aa41528e612728f34618830c2),(444,p 0x6ca52878e73091c318818c2),(222,p 0xd94a50739c18c6)] ?_
  decide +kernel

theorem step73790 : Forces 14 118 12 [1,7,0,0,6,4,0,9,0,11,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x6cd5a8d9a941528e612729134618830c2),(555,p 0x6cd5a8a92941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step73791 : Forces 14 118 12 [1,7,0,0,6,4,0,9,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step38784 : Forces 14 118 11 [1,7,0,0,6,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73786⟩, step73787⟩, True.intro⟩, True.intro⟩, step73788⟩, True.intro⟩, step73789⟩, step73790⟩, step73791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20871 : Forces 14 118 10 [1,7,0,0,6,4,0,9,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step38784
  decide +kernel

theorem step73792 : Forces 14 118 12 [1,7,0,0,6,4,0,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step73793 : Forces 14 118 12 [1,7,11,0,6,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x6db354932a92730939478c41862083102),(715,p 0x6d529492678e73073942108)] ?_
  decide +kernel

theorem step73794 : Forces 14 118 12 [1,7,0,11,6,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x6db35492ea92730939441c834618830c2)] ?_
  decide +kernel

theorem step73795 : Forces 14 118 12 [1,7,0,0,6,4,11,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(423,p 0x6db354936520e29061282913c618830c2),(281,p 0x6db35492a4a0e250612828f34518828c2),(141,p 0x1b64a524990838b1c318818c2),(282,p 0x6d529491084091c318818c2),(422,p 0xc94a50842018c6)] ?_
  decide +kernel

theorem step73796 : Forces 14 118 12 [1,7,0,0,6,4,0,11,9,0,0,3,2] [] Required := by
  refine priced 10004 [(444,p 0x6db35491aa41528e61272913c618830c2),(223,p 0x6db35491aa41528e612728f34618830c2),(444,p 0x6ca52878e73091c318818c2),(222,p 0xd94a50739c18c6)] ?_
  decide +kernel

theorem step73797 : Forces 14 118 12 [1,7,0,0,6,4,0,0,9,11,0,3,2] [] Required := by
  refine priced 9998 [(323,p 0x6cd5a86ad26d528e612728f3c618830c2),(322,p 0x6cd5a86ad265528e612728f34618830c2),(645,p 0x365ad44cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step73798 : Forces 14 118 12 [1,7,0,0,6,4,0,0,9,0,11,3,2] [] Required := by
  refine priced 10004 [(345,p 0x366a926d528e612728f34618830c2),(345,p 0x366a9265524e612728f34618830c2),(344,p 0x294a2278e73091c318818c2),(690,p 0x529444f1ce61218c6)] ?_
  decide +kernel

theorem step38785 : Forces 14 118 11 [1,7,0,0,6,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73793⟩, step73794⟩, True.intro⟩, True.intro⟩, step73795⟩, step73796⟩, True.intro⟩, step73797⟩, step73798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20872 : Forces 14 118 10 [1,7,0,0,6,4,0,0,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step38785
  decide +kernel

theorem step73799 : Forces 14 118 12 [1,7,0,0,6,4,0,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step121195 : Forces 14 118 13 [1,7,11,0,6,4,0,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step121196 : Forces 14 118 13 [1,7,11,12,6,4,0,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step121197 : Forces 14 118 13 [1,7,11,0,6,4,12,0,0,9,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x366ad46d7290714830941488e41862083102),(5,p 0x6cd5a8aa6420e21061a2106)] ?_
  decide +kernel

theorem step154703 : Forces 14 118 14 [1,7,11,0,6,4,0,12,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step154704 : Forces 14 118 14 [1,7,11,13,6,4,0,12,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step154705 : Forces 14 118 14 [1,7,11,0,6,4,13,12,0,9,0,3,2] [] Required := by
  refine priced 42 [(2,p 0x1b356a366a50292714930949488e41862083102),(3,p 0xd9ab51525281a2106)] ?_
  decide +kernel

theorem step170662 : Forces 14 118 15 [1,7,11,0,6,4,0,12,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170663 : Forces 14 118 15 [1,7,11,14,6,4,0,12,13,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step170664 : Forces 14 118 15 [1,7,11,0,6,4,14,12,13,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step170665 : Forces 14 118 15 [1,7,11,0,6,4,0,12,13,9,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154706 : Forces 14 118 14 [1,7,11,0,6,4,0,12,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170663⟩, True.intro⟩, True.intro⟩, step170664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154707 : Forces 14 118 14 [1,7,11,0,6,4,0,12,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121198 : Forces 14 118 13 [1,7,11,0,6,4,0,12,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154704⟩, True.intro⟩, True.intro⟩, step154705⟩, True.intro⟩, step154706⟩, True.intro⟩, step154707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154708 : Forces 14 118 14 [1,7,11,0,6,4,0,0,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step154709 : Forces 14 118 14 [1,7,11,13,6,4,0,0,12,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step170666 : Forces 14 118 15 [1,7,11,0,6,4,13,0,12,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step170667 : Forces 14 118 15 [1,7,11,14,6,4,13,0,12,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step179256 : Forces 14 118 16 [1,7,11,0,6,4,13,14,12,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179257 : Forces 14 118 16 [1,7,11,15,6,4,13,14,12,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step179258 : Forces 14 118 16 [1,7,11,0,6,4,13,14,12,9,15,3,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step170668 : Forces 14 118 15 [1,7,11,0,6,4,13,14,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step179256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170669 : Forces 14 118 15 [1,7,11,0,6,4,13,0,12,9,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154710 : Forces 14 118 14 [1,7,11,0,6,4,13,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step170666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170668⟩, True.intro⟩, True.intro⟩, step170669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170670 : Forces 14 118 15 [1,7,11,0,6,4,0,13,12,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170671 : Forces 14 118 15 [1,7,11,14,6,4,0,13,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step170672 : Forces 14 118 15 [1,7,11,0,6,4,14,13,12,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step170673 : Forces 14 118 15 [1,7,11,0,6,4,0,13,12,9,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154711 : Forces 14 118 14 [1,7,11,0,6,4,0,13,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step170670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170671⟩, True.intro⟩, True.intro⟩, step170672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154712 : Forces 14 118 14 [1,7,11,0,6,4,0,0,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121199 : Forces 14 118 13 [1,7,11,0,6,4,0,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step154708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154709⟩, True.intro⟩, True.intro⟩, step154710⟩, step154711⟩, True.intro⟩, True.intro⟩, step154712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121200 : Forces 14 118 13 [1,7,11,0,6,4,0,0,0,9,12,3,2] [] Required := by
  refine priced 10002 [(244,p 0xdb6a92730939478c41862083102),(488,p 0xdaa992730839478c41852082902),(731,p 0xaa688e73073942908)] ?_
  decide +kernel

theorem step73800 : Forces 14 118 12 [1,7,11,0,6,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step121195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121196⟩, True.intro⟩, True.intro⟩, step121197⟩, step121198⟩, step121199⟩, True.intro⟩, step121200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73801 : Forces 14 118 12 [1,7,0,11,6,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8daea92730839439c834518828c2),(185,p 0x6cd5a8caa990730839439c834518828c2),(185,p 0x366ad455344839839ca24318818c2)] ?_
  decide +kernel

theorem step73802 : Forces 14 118 12 [1,7,0,0,6,4,11,0,0,9,0,3,2] [] Required := by
  refine priced 9999 [(317,p 0x6cd5a8db6520e29061482913c618830c2),(159,p 0x6cd5a8daa520e250612828f34618830c2),(794,p 0x366ad4553210710830d24318818c2),(159,p 0x4c842018c6),(634,p 0x94a418c6)] ?_
  decide +kernel

theorem step73803 : Forces 14 118 12 [1,7,0,0,6,4,0,11,0,9,0,3,2] [] Required := by
  refine priced 10005 [(278,p 0x6cd5a8d9a941528e61272913c618830c2),(278,p 0x6cd5a8d9a941528e612728f34618830c2),(555,p 0x6cd5a8a92941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step121201 : Forces 14 118 13 [1,7,0,0,6,4,0,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step121202 : Forces 14 118 13 [1,7,12,0,6,4,0,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step121203 : Forces 14 118 13 [1,7,0,12,6,4,0,0,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step121204 : Forces 14 118 13 [1,7,0,0,6,4,12,0,11,9,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad4356936520e29061282913c618830c2),(555,p 0x6cd5a8990838d1c318818c2)] ?_
  decide +kernel

theorem step121205 : Forces 14 118 13 [1,7,0,0,6,4,0,12,11,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step121206 : Forces 14 118 13 [1,7,0,0,6,4,0,0,11,9,12,3,2] [] Required := by
  refine priced 10002 [(465,p 0x6d524e612728f34618830c2),(233,p 0x55324e610728f34518828c2),(697,p 0x4d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step73804 : Forces 14 118 12 [1,7,0,0,6,4,0,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step121201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121202⟩, step121203⟩, True.intro⟩, True.intro⟩, step121204⟩, step121205⟩, True.intro⟩, True.intro⟩, step121206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73805 : Forces 14 118 12 [1,7,0,0,6,4,0,0,0,9,11,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d524e612728f34618830c2),(1,p 0x154d120e60e728d2c318818c2),(1,p 0x154d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step38786 : Forces 14 118 11 [1,7,0,0,6,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73800⟩, step73801⟩, True.intro⟩, True.intro⟩, step73802⟩, step73803⟩, step73804⟩, True.intro⟩, step73805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20873 : Forces 14 118 10 [1,7,0,0,6,4,0,0,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step38786
  decide +kernel

theorem step20874 : Forces 14 118 10 [1,7,0,0,6,4,0,0,0,0,9,3,2] [] Required := by
  refine priced 10004 [(345,p 0x6db6d524e612728f34618830c2),(345,p 0x6db55320e610728f34518828c2),(1724,p 0x55344f1ce61218c6),(689,p 0x154c842018c6)] ?_
  decide +kernel

theorem step11094 : Forces 14 118 9 [1,7,0,0,6,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20868⟩, step20869⟩, True.intro⟩, True.intro⟩, step20870⟩, step20871⟩, step20872⟩, step20873⟩, step20874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4720 : Forces 14 118 8 [1,7,0,0,6,4,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11094
  decide +kernel

theorem step4721 : Forces 14 118 8 [1,0,7,0,6,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(176,p 0x1b6db6d528e61272911c831a3082),(393,p 0x1b6db6d528e612728f1c831a3082),(41,p 0x1b6db55324e610728f18831a3082),(135,p 0x1b6d54d120e60e728d14830e1882),(651,p 0x36aa689e39cc10840e1882),(40,p 0x1755344f1ce60e1882),(298,p 0x529421080a1082)] ?_
  decide +kernel

theorem step4722 : Forces 14 118 8 [1,0,0,7,6,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(395,p 0x1b6db5d524e610728839069a3082),(131,p 0x1b6db5d524e61072873906962882),(395,p 0x1b6db5d324e61072873906962882),(263,p 0xd94a5111ce70a1082)] ?_
  decide +kernel

theorem step4723 : Forces 14 118 8 [1,0,0,0,6,4,7,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(288,p 0x1b6db54a41c520c25052279a3082),(168,p 0x1b6db54a41c520c25051e6962882),(288,p 0x1b6db54941c4a0c25051e6962882),(7,p 0x1b6d54c841c420c21051a48e1882),(204,p 0x1b6d54c841c420c21051a38e1882),(7,p 0x6db55121071a38e1882),(997,p 0x6554c842038a1082),(35,p 0x14a50842038a1082),(267,p 0x294a0a1082)] ?_
  decide +kernel

theorem step4724 : Forces 14 118 8 [1,0,0,0,6,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(134,p 0x1b6db35282a51cc24e52279a3082),(470,p 0x1b6db35282a49cc24e52269a3082),(336,p 0x1b6d525282241cc20e51a48e1882),(67,p 0xdaa99294111ce61238e1882),(268,p 0x32a92948739c38a1082),(806,p 0x38a1082)] ?_
  decide +kernel

theorem step4725 : Forces 14 118 8 [1,0,0,0,6,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x1b6cd524daa49cc24e51e69a3082),(208,p 0x1b6cd524aa649cc24e51e6962882),(208,p 0x1b6cd524aa649cc24e51e6922082),(417,p 0x1b54a52499e39cc1ce51238e1882)] ?_
  decide +kernel

theorem step4726 : Forces 14 118 8 [1,0,0,0,6,4,0,0,0,7,0,3,2] [] Required := by
  refine priced 999997 [(14035,p 0x1b356a36daa51cc28e52279a3082),(24561,p 0x1b356a36daa51cc24e51e79a3082),(17544,p 0x1b356a36aaa49cc20e51e6962882),(42106,p 0x1b356a2aaa241cc1ce51a58e1882),(21052,p 0x1b356a2a9a239cc1ce51638e1882),(49123,p 0x38a1082)] ?_
  decide +kernel

theorem step4727 : Forces 14 118 8 [1,0,0,0,6,4,0,0,0,0,7,3,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step2068 : Forces 14 118 7 [1,0,0,0,6,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4720⟩, step4721⟩, step4722⟩, True.intro⟩, True.intro⟩, step4723⟩, step4724⟩, step4725⟩, step4726⟩, step4727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4728 : Forces 14 118 8 [1,0,0,0,0,4,6,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94838941889e6962882),(2,p 0x36daaa92838841879a4922082),(2,p 0x1b5534c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
