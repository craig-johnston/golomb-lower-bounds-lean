import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10777 : Forces 14 118 9 [1,0,0,4,0,6,0,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37676 : Forces 14 118 11 [1,8,0,4,0,6,0,0,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step37677 : Forces 14 118 11 [1,8,10,4,0,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35492aa92730f1ca40c51852882942),(833,p 0x1b6ca524aa641cc3462902946),(417,p 0xdaa52924d120e61a3148)] ?_
  decide +kernel

theorem step37678 : Forces 14 118 11 [1,8,0,4,10,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step37679 : Forces 14 118 11 [1,8,0,4,0,6,10,0,7,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step70991 : Forces 14 118 12 [1,8,0,4,0,6,0,10,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step70992 : Forces 14 118 12 [1,8,11,4,0,6,0,10,7,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step70993 : Forces 14 118 12 [1,8,0,4,11,6,0,10,7,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step70994 : Forces 14 118 12 [1,8,0,4,0,6,11,10,7,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step70995 : Forces 14 118 12 [1,8,0,4,0,6,0,10,7,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step117720 : Forces 14 118 13 [1,8,0,4,0,6,0,10,7,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117721 : Forces 14 118 13 [1,8,12,4,0,6,0,10,7,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117722 : Forces 14 118 13 [1,8,0,4,12,6,0,10,7,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152520 : Forces 14 118 14 [1,8,0,4,0,6,12,10,7,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152521 : Forces 14 118 14 [1,8,13,4,0,6,12,10,7,0,11,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step152522 : Forces 14 118 14 [1,8,0,4,13,6,12,10,7,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step152523 : Forces 14 118 14 [1,8,0,4,0,6,12,10,7,13,11,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step117723 : Forces 14 118 13 [1,8,0,4,0,6,12,10,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step152520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152521⟩, True.intro⟩, step152522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117724 : Forces 14 118 13 [1,8,0,4,0,6,0,10,7,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70996 : Forces 14 118 12 [1,8,0,4,0,6,0,10,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step117720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117721⟩, True.intro⟩, step117722⟩, True.intro⟩, step117723⟩, True.intro⟩, True.intro⟩, step117724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37680 : Forces 14 118 11 [1,8,0,4,0,6,0,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step70991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70992⟩, True.intro⟩, step70993⟩, True.intro⟩, step70994⟩, True.intro⟩, True.intro⟩, step70995⟩, step70996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37681 : Forces 14 118 11 [1,8,0,4,0,6,0,0,7,10,0,3,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a86ad26d528e622414834618830c2),(445,p 0x6cd5a86ad255524e61e394834518828c2),(222,p 0x6cd5a86ad255524e61e39482c418820c2),(222,p 0x366ad455320e61a314824418820c2),(222,p 0x2239ce)] ?_
  decide +kernel

theorem step70997 : Forces 14 118 12 [1,8,0,4,0,6,0,0,7,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step70998 : Forces 14 118 12 [1,8,11,4,0,6,0,0,7,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70999 : Forces 14 118 12 [1,8,0,4,11,6,0,0,7,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117725 : Forces 14 118 13 [1,8,0,4,0,6,11,0,7,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117726 : Forces 14 118 13 [1,8,12,4,0,6,11,0,7,0,10,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa495250712830f1ca40a51852882942),(454,p 0x366a9254941c4a0c3c72902946),(909,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step117727 : Forces 14 118 13 [1,8,0,4,12,6,11,0,7,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a34518828c2),(1,p 0xa5284210),(1,p 0x4210)] ?_
  decide +kernel

theorem step169557 : Forces 14 118 15 [1,8,0,4,0,6,11,12,7,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169558 : Forces 14 118 15 [1,8,14,4,0,6,11,12,7,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step169559 : Forces 14 118 15 [1,8,0,4,14,6,11,12,7,0,10,3,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa48b520528e34518828c2),(1,p 0x6cd524529034518828c2)] ?_
  decide +kernel

theorem step169560 : Forces 14 118 15 [1,8,0,4,0,6,11,12,7,14,10,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step152524 : Forces 14 118 14 [1,8,0,4,0,6,11,12,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step169557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169558⟩, True.intro⟩, step169559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117728 : Forces 14 118 13 [1,8,0,4,0,6,11,12,7,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152524
  decide +kernel

theorem step117729 : Forces 14 118 13 [1,8,0,4,0,6,11,0,7,12,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step71000 : Forces 14 118 12 [1,8,0,4,0,6,11,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step117725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117726⟩, True.intro⟩, step117727⟩, True.intro⟩, True.intro⟩, step117728⟩, True.intro⟩, step117729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117730 : Forces 14 118 13 [1,8,0,4,0,6,0,11,7,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117731 : Forces 14 118 13 [1,8,12,4,0,6,0,11,7,0,10,3,2] [] Required := by
  refine priced 9998 [(1034,p 0x36629229482649cc3c62903146),(345,p 0xb94a49320e61a3148),(345,p 0xa94a4911ce61a3148)] ?_
  decide +kernel

theorem step117732 : Forces 14 118 13 [1,8,0,4,12,6,0,11,7,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step117733 : Forces 14 118 13 [1,8,0,4,0,6,12,11,7,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step117734 : Forces 14 118 13 [1,8,0,4,0,6,0,11,7,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71001 : Forces 14 118 12 [1,8,0,4,0,6,0,11,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step117730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117731⟩, True.intro⟩, step117732⟩, True.intro⟩, step117733⟩, True.intro⟩, True.intro⟩, step117734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71002 : Forces 14 118 12 [1,8,0,4,0,6,0,0,7,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step37682 : Forces 14 118 11 [1,8,0,4,0,6,0,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step70997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70998⟩, True.intro⟩, step70999⟩, True.intro⟩, step71000⟩, step71001⟩, True.intro⟩, step71002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20312 : Forces 14 118 10 [1,8,0,4,0,6,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step37676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37677⟩, True.intro⟩, step37678⟩, True.intro⟩, step37679⟩, step37680⟩, True.intro⟩, step37681⟩, step37682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10778 : Forces 14 118 9 [1,8,0,4,0,6,0,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20312
  decide +kernel

theorem step10779 : Forces 14 118 9 [1,0,8,4,0,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xdb66a925d324e61e394818a3162882),(625,p 0xdb66a9255324e61e394818a3162882),(157,p 0xdb66a9255324e61a314814a3122082),(468,p 0x6d529492a992730d14a4122082)] ?_
  decide +kernel

theorem step10780 : Forces 14 118 9 [1,0,0,4,8,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a925d524e61072873906962882),(217,p 0xd94a51344739838e1882)] ?_
  decide +kernel

theorem step10781 : Forces 14 118 9 [1,0,0,4,0,6,8,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(156,p 0xdb66a926cb41c520c4c929079a3082),(625,p 0xdb66a9254941c4a0c3c72906922082),(157,p 0xdb6629254941c4a0c3c72905922082),(156,p 0xdae52924c941c4a0c3c62904922082),(156,p 0xdaa52924c941c4a0c3452904922082)] ?_
  decide +kernel

theorem step20313 : Forces 14 118 10 [1,0,0,4,0,6,0,8,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step71003 : Forces 14 118 12 [1,9,0,4,0,6,0,8,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71004 : Forces 14 118 12 [1,9,11,4,0,6,0,8,7,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step71005 : Forces 14 118 12 [1,9,0,4,11,6,0,8,7,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step71006 : Forces 14 118 12 [1,9,0,4,0,6,11,8,7,0,0,3,2] [] Required := by
  refine priced 9998 [(270,p 0x36d9aa48d520528e29462649483c618830c2),(1014,p 0xdb6529229481e314824418820c2),(67,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step71007 : Forces 14 118 12 [1,9,0,4,0,6,0,8,7,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step117735 : Forces 14 118 13 [1,9,0,4,0,6,0,8,7,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117736 : Forces 14 118 13 [1,9,12,4,0,6,0,8,7,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117737 : Forces 14 118 13 [1,9,0,4,12,6,0,8,7,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step117738 : Forces 14 118 13 [1,9,0,4,0,6,12,8,7,0,11,3,2] [] Required := by
  refine priced 9999 [(261,p 0xd9aa48d520528e29462649483c618830c2),(869,p 0x365a9229481e31482c418820c2),(87,p 0x1729491a314824418820c2)] ?_
  decide +kernel

theorem step117739 : Forces 14 118 13 [1,9,0,4,0,6,0,8,7,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71008 : Forces 14 118 12 [1,9,0,4,0,6,0,8,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step117735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117736⟩, True.intro⟩, step117737⟩, True.intro⟩, step117738⟩, True.intro⟩, True.intro⟩, step117739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37683 : Forces 14 118 11 [1,9,0,4,0,6,0,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step71003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71004⟩, True.intro⟩, step71005⟩, True.intro⟩, step71006⟩, True.intro⟩, True.intro⟩, step71007⟩, step71008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20314 : Forces 14 118 10 [1,9,0,4,0,6,0,8,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37683
  decide +kernel

theorem step20315 : Forces 14 118 10 [1,0,9,4,0,6,0,8,7,0,0,3,2] [] Required := by
  refine priced 10001 [(476,p 0x6db354916a41524e622394818a3162882),(476,p 0x6db294914a41320e61a314814a3122082),(477,p 0x36c94a49320e61a314814a3122082)] ?_
  decide +kernel

theorem step20316 : Forces 14 118 10 [1,0,0,4,9,6,0,8,7,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step20317 : Forces 14 118 10 [1,0,0,4,0,6,9,8,7,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step20318 : Forces 14 118 10 [1,0,0,4,0,6,0,8,7,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x6cd5a86ad231682a49cc4482906962882),(416,p 0x366ad431692649cc3c72905922082),(417,p 0x1b316a2641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step20319 : Forces 14 118 10 [1,0,0,4,0,6,0,8,7,0,9,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step10782 : Forces 14 118 9 [1,0,0,4,0,6,0,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step20313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20314⟩, step20315⟩, True.intro⟩, step20316⟩, True.intro⟩, step20317⟩, True.intro⟩, True.intro⟩, step20318⟩, step20319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10783 : Forces 14 118 9 [1,0,0,4,0,6,0,0,7,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa49cc4472906962882),(1,p 0x6cd5a8aa641cc3c62904922082)] ?_
  decide +kernel

theorem step10784 : Forces 14 118 9 [1,0,0,4,0,6,0,0,7,0,8,3,2] [] Required := by
  refine priced 10004 [(33,p 0x6cd524dae51cc4c929079a3082),(492,p 0x6cd524ba649cc3c72906962882),(16,p 0x6cd524ba649cc3c72906922082),(492,p 0x6cd524aa649cc3c72906922082),(131,p 0x2678e730529438a1082),(328,p 0x98e738529438a1082),(131,p 0x4c739c38a1082),(754,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step4606 : Forces 14 118 8 [1,0,0,4,0,6,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step10777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10778⟩, step10779⟩, True.intro⟩, step10780⟩, True.intro⟩, step10781⟩, step10782⟩, True.intro⟩, step10783⟩, step10784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4607 : Forces 14 118 8 [1,0,0,4,0,6,0,0,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa49cc4472906962882),(1,p 0x1b356a2aaa641cc3c62904922082)] ?_
  decide +kernel

theorem step4608 : Forces 14 118 8 [1,0,0,4,0,6,0,0,0,0,7,3,2] [] Required := by
  refine priced 10001 [(446,p 0xdb6ca649cc4482906962882),(268,p 0xdb6aa649cc3c72906922082),(90,p 0xdaa9a649cc3c72905922082),(89,p 0xdaa9a641cc3462905922082),(357,p 0xdaa9a241cc3462904922082),(804,p 0x4d11ce70a1082)] ?_
  decide +kernel

theorem step4609 : Forces 14 118 8 [1,0,0,4,0,0,6,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b9483934472906962882),(2,p 0x36daaa9283913c62904922082),(2,p 0xdaa9a6420e3c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
