import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22439 : Forces 14 118 10 [3,1,0,8,0,6,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step22440 : Forces 14 118 10 [3,1,9,8,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xdb6daaa9273111ca40c51862883142),(3,p 0x1b5d54d120e61a2948),(1,p 0x1b5d54d11ce61a2948),(1,p 0xaa64210),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step22441 : Forces 14 118 10 [3,1,0,8,9,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(208,p 0xdb6db6a92730939441c834618830c2),(417,p 0xdb6daea92730839441c834618830c2),(208,p 0xdb6dae992730839441c834618830c2),(417,p 0x36aa689e39cc)] ?_
  decide +kernel

theorem step42198 : Forces 14 118 11 [3,1,0,8,0,6,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step42199 : Forces 14 118 11 [3,1,10,8,0,6,9,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(53,p 0x6db6d5290714831320a40e51872883942),(210,p 0x6db6d525071283111ca40e51872883942),(53,p 0x6db5d525071283111ca40e51872883942),(2421,p 0x1b5534c841c314a)] ?_
  decide +kernel

theorem step42200 : Forces 14 118 11 [3,1,0,8,10,6,9,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(222,p 0x6db6d72907128309414420834618830c2),(445,p 0x6db6d72907128309414420834618828c2),(222,p 0x6db6d52507128308414420834618828c2)] ?_
  decide +kernel

theorem step42201 : Forces 14 118 11 [3,1,0,8,0,6,9,10,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25261e394824418820c2)] ?_
  decide +kernel

theorem step80649 : Forces 14 118 12 [3,1,0,8,0,6,9,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step80650 : Forces 14 118 12 [3,1,11,8,0,6,9,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step80651 : Forces 14 118 12 [3,1,0,8,11,6,9,0,10,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa4972907128309414420834618830c2),(313,p 0x1b6cd524b948389418420a34518828c2),(313,p 0x1b6cd524a948389418420a34518828c2),(312,p 0xb5ac4210)] ?_
  decide +kernel

theorem step128710 : Forces 14 118 13 [3,1,0,8,0,6,9,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128711 : Forces 14 118 13 [3,1,12,8,0,6,9,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step128712 : Forces 14 118 13 [3,1,0,8,12,6,9,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step128713 : Forces 14 118 13 [3,1,0,8,0,6,9,11,10,12,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad22d6826414834618830c2),(476,p 0x366ad42d691e394824418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128714 : Forces 14 118 13 [3,1,0,8,0,6,9,11,10,0,12,5,2] [] Required := by
  refine priced 10002 [(556,p 0x365a92294822394824418820c2),(555,p 0x365a9229481e394824418820c2),(556,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step80652 : Forces 14 118 12 [3,1,0,8,0,6,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step128710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128711⟩, True.intro⟩, step128712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128713⟩, step128714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128715 : Forces 14 118 13 [3,1,0,8,0,6,9,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128716 : Forces 14 118 13 [3,1,12,8,0,6,9,0,10,11,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step128717 : Forces 14 118 13 [3,1,0,8,12,6,9,0,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128718 : Forces 14 118 13 [3,1,0,8,0,6,9,12,10,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step128719 : Forces 14 118 13 [3,1,0,8,0,6,9,0,10,11,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80653 : Forces 14 118 12 [3,1,0,8,0,6,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step128715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128716⟩, True.intro⟩, step128717⟩, True.intro⟩, True.intro⟩, step128718⟩, True.intro⟩, True.intro⟩, step128719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128720 : Forces 14 118 13 [3,1,0,8,0,6,9,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128721 : Forces 14 118 13 [3,1,12,8,0,6,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128722 : Forces 14 118 13 [3,1,0,8,12,6,9,0,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step158578 : Forces 14 118 14 [3,1,0,8,0,6,9,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158579 : Forces 14 118 14 [3,1,13,8,0,6,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step158580 : Forces 14 118 14 [3,1,0,8,13,6,9,12,10,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step158581 : Forces 14 118 14 [3,1,0,8,0,6,9,12,10,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step128723 : Forces 14 118 13 [3,1,0,8,0,6,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step158578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158579⟩, True.intro⟩, step158580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128724 : Forces 14 118 13 [3,1,0,8,0,6,9,0,10,12,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80654 : Forces 14 118 12 [3,1,0,8,0,6,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step128720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128721⟩, True.intro⟩, step128722⟩, True.intro⟩, True.intro⟩, step128723⟩, True.intro⟩, step128724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42202 : Forces 14 118 11 [3,1,0,8,0,6,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80650⟩, True.intro⟩, step80651⟩, True.intro⟩, True.intro⟩, step80652⟩, True.intro⟩, step80653⟩, step80654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42203 : Forces 14 118 11 [3,1,0,8,0,6,9,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x6cd5a8dae520e290622394834618830c2),(263,p 0x6cd5a8daa520e25062239482c518820c2),(263,p 0x6cd5a8baa4a0e21061e394824418820c2),(527,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step42204 : Forces 14 118 11 [3,1,0,8,0,6,9,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step22442 : Forces 14 118 10 [3,1,0,8,0,6,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42199⟩, True.intro⟩, step42200⟩, True.intro⟩, True.intro⟩, step42201⟩, step42202⟩, step42203⟩, step42204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42205 : Forces 14 118 11 [3,1,0,8,0,6,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step42206 : Forces 14 118 11 [3,1,10,8,0,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(1333,p 0xdb6a94941320e61e3148),(667,p 0xdaaa9294111ce61a3148),(667,p 0x5494a4294a)] ?_
  decide +kernel

theorem step42207 : Forces 14 118 11 [3,1,0,8,10,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step80655 : Forces 14 118 12 [3,1,0,8,0,6,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step80656 : Forces 14 118 12 [3,1,11,8,0,6,10,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step80657 : Forces 14 118 12 [3,1,0,8,11,6,10,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step80658 : Forces 14 118 12 [3,1,0,8,0,6,10,9,11,0,0,5,2] [] Required := by
  refine priced 10002 [(111,p 0x36d9aa48c520528e294626414834618830c2),(556,p 0xdb65a92294822394824418820c2),(666,p 0xdb6529229481e314824418820c2),(223,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step80659 : Forces 14 118 12 [3,1,0,8,0,6,10,9,0,11,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0x366ad46cd4a05a4e292626414834618830c2),(111,p 0x366ad46cb4a0524e292626414834618830c2),(1000,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step80660 : Forces 14 118 12 [3,1,0,8,0,6,10,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42208 : Forces 14 118 11 [3,1,0,8,0,6,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80656⟩, True.intro⟩, step80657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80658⟩, step80659⟩, step80660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80661 : Forces 14 118 12 [3,1,0,8,0,6,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step80662 : Forces 14 118 12 [3,1,11,8,0,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step80663 : Forces 14 118 12 [3,1,0,8,11,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step128725 : Forces 14 118 13 [3,1,0,8,0,6,11,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128726 : Forces 14 118 13 [3,1,12,8,0,6,11,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step128727 : Forces 14 118 13 [3,1,0,8,12,6,11,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step128728 : Forces 14 118 13 [3,1,0,8,0,6,11,9,10,12,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad22d6826414834618830c2),(476,p 0x366ad42d691e394824418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128729 : Forces 14 118 13 [3,1,0,8,0,6,11,9,10,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step80664 : Forces 14 118 12 [3,1,0,8,0,6,11,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step128725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128726⟩, True.intro⟩, step128727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128728⟩, step128729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80665 : Forces 14 118 12 [3,1,0,8,0,6,0,9,10,11,0,5,2] [] Required := by
  refine priced 10002 [(175,p 0x366ad435691ab41728e626414834618830c2),(176,p 0x366ad435691ab41528e622394834618830c2),(88,p 0x366ad4356916b41524e622394834618830c2),(789,p 0xd9ab51320e61e314824418820c2)] ?_
  decide +kernel

theorem step128730 : Forces 14 118 13 [3,1,0,8,0,6,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128731 : Forces 14 118 13 [3,1,12,8,0,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128732 : Forces 14 118 13 [3,1,0,8,12,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step128733 : Forces 14 118 13 [3,1,0,8,0,6,12,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step128734 : Forces 14 118 13 [3,1,0,8,0,6,0,9,10,12,11,5,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step80666 : Forces 14 118 12 [3,1,0,8,0,6,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step128730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128731⟩, True.intro⟩, step128732⟩, True.intro⟩, step128733⟩, True.intro⟩, True.intro⟩, step128734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42209 : Forces 14 118 11 [3,1,0,8,0,6,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80662⟩, True.intro⟩, step80663⟩, True.intro⟩, step80664⟩, True.intro⟩, True.intro⟩, step80665⟩, step80666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42210 : Forces 14 118 11 [3,1,0,8,0,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step80667 : Forces 14 118 12 [3,1,0,8,0,6,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step80668 : Forces 14 118 12 [3,1,11,8,0,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step80669 : Forces 14 118 12 [3,1,0,8,11,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step80670 : Forces 14 118 12 [3,1,0,8,0,6,11,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step128735 : Forces 14 118 13 [3,1,0,8,0,6,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128736 : Forces 14 118 13 [3,1,12,8,0,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step128737 : Forces 14 118 13 [3,1,0,8,12,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step158582 : Forces 14 118 14 [3,1,0,8,0,6,12,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158583 : Forces 14 118 14 [3,1,13,8,0,6,12,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158584 : Forces 14 118 14 [3,1,0,8,13,6,12,9,11,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step158585 : Forces 14 118 14 [3,1,0,8,0,6,12,9,11,13,10,5,2] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step128738 : Forces 14 118 13 [3,1,0,8,0,6,12,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step158582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158583⟩, True.intro⟩, step158584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128739 : Forces 14 118 13 [3,1,0,8,0,6,0,9,11,12,10,5,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step80671 : Forces 14 118 12 [3,1,0,8,0,6,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step128735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128736⟩, True.intro⟩, step128737⟩, True.intro⟩, step128738⟩, True.intro⟩, True.intro⟩, step128739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80672 : Forces 14 118 12 [3,1,0,8,0,6,0,9,0,11,10,5,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a941728e626414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step42211 : Forces 14 118 11 [3,1,0,8,0,6,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step80667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80668⟩, True.intro⟩, step80669⟩, True.intro⟩, step80670⟩, True.intro⟩, step80671⟩, step80672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22443 : Forces 14 118 10 [3,1,0,8,0,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42206⟩, True.intro⟩, step42207⟩, True.intro⟩, step42208⟩, True.intro⟩, step42209⟩, step42210⟩, step42211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42212 : Forces 14 118 11 [3,1,0,8,0,6,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step42213 : Forces 14 118 11 [3,1,10,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xdae52924d11ce61a3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step42214 : Forces 14 118 11 [3,1,0,8,10,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db35492ea92730939439c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492e992730839439c834518828c2),(625,p 0xb5ac4210)] ?_
  decide +kernel

theorem step80673 : Forces 14 118 12 [3,1,0,8,0,6,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step80674 : Forces 14 118 12 [3,1,11,8,0,6,10,0,9,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x36b94a49321071a2948),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step80675 : Forces 14 118 12 [3,1,0,8,11,6,10,0,9,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa4972907128309414420834618830c2),(313,p 0x1b6cd524b948389418420a34518828c2),(313,p 0x1b6cd524a948389418420a34518828c2),(312,p 0xb5ac4210)] ?_
  decide +kernel

theorem step128740 : Forces 14 118 13 [3,1,0,8,0,6,10,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128741 : Forces 14 118 13 [3,1,12,8,0,6,10,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step128742 : Forces 14 118 13 [3,1,0,8,12,6,10,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step128743 : Forces 14 118 13 [3,1,0,8,0,6,10,11,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step158586 : Forces 14 118 14 [3,1,0,8,0,6,10,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158587 : Forces 14 118 14 [3,1,13,8,0,6,10,11,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step158588 : Forces 14 118 14 [3,1,0,8,13,6,10,11,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step158589 : Forces 14 118 14 [3,1,0,8,0,6,10,11,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step128744 : Forces 14 118 13 [3,1,0,8,0,6,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step158586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158587⟩, True.intro⟩, step158588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80676 : Forces 14 118 12 [3,1,0,8,0,6,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step128740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128741⟩, True.intro⟩, step128742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128743⟩, step128744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80677 : Forces 14 118 12 [3,1,0,8,0,6,10,0,9,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x366ad435692e520e290622394834618828c2),(1,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80678 : Forces 14 118 12 [3,1,0,8,0,6,10,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42215 : Forces 14 118 11 [3,1,0,8,0,6,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step80673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80674⟩, True.intro⟩, step80675⟩, True.intro⟩, True.intro⟩, step80676⟩, True.intro⟩, step80677⟩, step80678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80679 : Forces 14 118 12 [3,1,0,8,0,6,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step80680 : Forces 14 118 12 [3,1,11,8,0,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step80681 : Forces 14 118 12 [3,1,0,8,11,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step128745 : Forces 14 118 13 [3,1,0,8,0,6,11,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128746 : Forces 14 118 13 [3,1,12,8,0,6,11,10,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step128747 : Forces 14 118 13 [3,1,0,8,12,6,11,10,9,0,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520528e34618830c2),(357,p 0xdaa529224318818c2),(358,p 0x5ad6)] ?_
  decide +kernel

theorem step128748 : Forces 14 118 13 [3,1,0,8,0,6,11,10,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step128749 : Forces 14 118 13 [3,1,0,8,0,6,11,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step80682 : Forces 14 118 12 [3,1,0,8,0,6,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step128745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128746⟩, True.intro⟩, step128747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128748⟩, step128749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80683 : Forces 14 118 12 [3,1,0,8,0,6,0,10,9,11,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad435691ab41528e626414834618830c2),(209,p 0x366ad435691ab41528e622394834618830c2),(833,p 0xd9ab51320e61e314824418820c2)] ?_
  decide +kernel

theorem step128750 : Forces 14 118 13 [3,1,0,8,0,6,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128751 : Forces 14 118 13 [3,1,12,8,0,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128752 : Forces 14 118 13 [3,1,0,8,12,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step128753 : Forces 14 118 13 [3,1,0,8,0,6,12,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step128754 : Forces 14 118 13 [3,1,0,8,0,6,0,10,9,12,11,5,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step80684 : Forces 14 118 12 [3,1,0,8,0,6,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step128750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128751⟩, True.intro⟩, step128752⟩, True.intro⟩, step128753⟩, True.intro⟩, True.intro⟩, step128754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42216 : Forces 14 118 11 [3,1,0,8,0,6,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step80679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80680⟩, True.intro⟩, step80681⟩, True.intro⟩, step80682⟩, True.intro⟩, True.intro⟩, step80683⟩, step80684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42217 : Forces 14 118 11 [3,1,0,8,0,6,0,0,9,10,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a86ad25d528e622394834618830c2),(555,p 0x6cd5a862d255324e61e314824418820c2)] ?_
  decide +kernel

theorem step80685 : Forces 14 118 12 [3,1,0,8,0,6,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step80686 : Forces 14 118 12 [3,1,11,8,0,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step80687 : Forces 14 118 12 [3,1,0,8,11,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step80688 : Forces 14 118 12 [3,1,0,8,0,6,11,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step128755 : Forces 14 118 13 [3,1,0,8,0,6,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128756 : Forces 14 118 13 [3,1,12,8,0,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step128757 : Forces 14 118 13 [3,1,0,8,12,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step158590 : Forces 14 118 14 [3,1,0,8,0,6,12,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158591 : Forces 14 118 14 [3,1,13,8,0,6,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step172647 : Forces 14 118 15 [3,1,0,8,13,6,12,11,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step172648 : Forces 14 118 15 [3,1,14,8,13,6,12,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step172649 : Forces 14 118 15 [3,1,0,8,13,6,12,11,9,14,10,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step158592 : Forces 14 118 14 [3,1,0,8,13,6,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step172647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158593 : Forces 14 118 14 [3,1,0,8,0,6,12,11,9,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step128758 : Forces 14 118 13 [3,1,0,8,0,6,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step158590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158591⟩, True.intro⟩, step158592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128759 : Forces 14 118 13 [3,1,0,8,0,6,0,11,9,12,10,5,2] [] Required := by
  refine priced 10003 [(227,p 0x1528e626394834618830c2),(228,p 0x1524e622394834618830c2),(454,p 0x1324e61e314824418820c2),(227,p 0x1120e61e314824418818c2),(228,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80689 : Forces 14 118 12 [3,1,0,8,0,6,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step128755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128756⟩, True.intro⟩, step128757⟩, True.intro⟩, step128758⟩, True.intro⟩, True.intro⟩, step128759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80690 : Forces 14 118 12 [3,1,0,8,0,6,0,0,9,11,10,5,2] [] Required := by
  refine priced 10001 [(113,p 0x6d528e62a394834618830c2),(440,p 0x5d524e622394834518828c2),(11,p 0x55320e622314824418820c2),(599,p 0x55320e61e314824418820c2),(11,p 0x55120e61e294824318818c2),(130,p 0x113c7398314a1c318818c2),(50,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step42218 : Forces 14 118 11 [3,1,0,8,0,6,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step80685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80686⟩, True.intro⟩, step80687⟩, True.intro⟩, step80688⟩, step80689⟩, True.intro⟩, step80690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22444 : Forces 14 118 10 [3,1,0,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42213⟩, True.intro⟩, step42214⟩, True.intro⟩, step42215⟩, step42216⟩, True.intro⟩, step42217⟩, step42218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22445 : Forces 14 118 10 [3,1,0,8,0,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 10004 [(108,p 0xd9ab51b6d528e626414834618830c2),(161,p 0xd9ab51b5d528e622414834618830c2),(161,p 0xd9ab51b5d524e622394834618830c2),(645,p 0xd9ab51755320e61e314824418820c2),(162,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step42219 : Forces 14 118 11 [3,1,0,8,0,6,0,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step42220 : Forces 14 118 11 [3,1,10,8,0,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step42221 : Forces 14 118 11 [3,1,0,8,10,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step42222 : Forces 14 118 11 [3,1,0,8,0,6,10,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step80691 : Forces 14 118 12 [3,1,0,8,0,6,0,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step80692 : Forces 14 118 12 [3,1,11,8,0,6,0,10,0,0,9,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x32a9294111ce61a3148),(1666,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step80693 : Forces 14 118 12 [3,1,0,8,11,6,0,10,0,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1b6cd4a0a92730939441c834618830c2),(555,p 0xdaa4a504c839839ca24418820c2)] ?_
  decide +kernel

theorem step128760 : Forces 14 118 13 [3,1,0,8,0,6,11,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step128761 : Forces 14 118 13 [3,1,12,8,0,6,11,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128762 : Forces 14 118 13 [3,1,0,8,12,6,11,10,0,0,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step158594 : Forces 14 118 14 [3,1,0,8,0,6,11,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158595 : Forces 14 118 14 [3,1,13,8,0,6,11,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158596 : Forces 14 118 14 [3,1,0,8,13,6,11,10,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step158597 : Forces 14 118 14 [3,1,0,8,0,6,11,10,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step128763 : Forces 14 118 13 [3,1,0,8,0,6,11,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step158594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158595⟩, True.intro⟩, step158596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128764 : Forces 14 118 13 [3,1,0,8,0,6,11,10,0,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step80694 : Forces 14 118 12 [3,1,0,8,0,6,11,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step128760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128761⟩, True.intro⟩, step128762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128763⟩, step128764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128765 : Forces 14 118 13 [3,1,0,8,0,6,0,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128766 : Forces 14 118 13 [3,1,12,8,0,6,0,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158598 : Forces 14 118 14 [3,1,0,8,12,6,0,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step158599 : Forces 14 118 14 [3,1,13,8,12,6,0,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180285 : Forces 14 118 16 [3,1,0,8,12,6,13,10,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180286 : Forces 14 118 16 [3,1,15,8,12,6,13,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180287 : Forces 14 118 16 [3,1,0,8,12,6,13,10,11,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step172650 : Forces 14 118 15 [3,1,0,8,12,6,13,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step180285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158600 : Forces 14 118 14 [3,1,0,8,12,6,13,10,11,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172650
  decide +kernel

theorem step158601 : Forces 14 118 14 [3,1,0,8,12,6,0,10,11,13,9,5,2] [] Required := by
  refine priced 9998 [(417,p 0xa92730939441c834618830c2),(416,p 0x992730839441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step128767 : Forces 14 118 13 [3,1,0,8,12,6,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step158598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158600⟩, True.intro⟩, True.intro⟩, step158601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158602 : Forces 14 118 14 [3,1,0,8,0,6,12,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158603 : Forces 14 118 14 [3,1,13,8,0,6,12,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158604 : Forces 14 118 14 [3,1,0,8,13,6,12,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step158605 : Forces 14 118 14 [3,1,0,8,0,6,12,10,11,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step128768 : Forces 14 118 13 [3,1,0,8,0,6,12,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step158602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158603⟩, True.intro⟩, step158604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128769 : Forces 14 118 13 [3,1,0,8,0,6,0,10,11,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step80695 : Forces 14 118 12 [3,1,0,8,0,6,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step128765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128766⟩, True.intro⟩, step128767⟩, True.intro⟩, step128768⟩, True.intro⟩, True.intro⟩, step128769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80696 : Forces 14 118 12 [3,1,0,8,0,6,0,10,0,11,9,5,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2),(833,p 0x12948739c294a)] ?_
  decide +kernel

theorem step42223 : Forces 14 118 11 [3,1,0,8,0,6,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step80691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80692⟩, True.intro⟩, step80693⟩, True.intro⟩, step80694⟩, True.intro⟩, step80695⟩, step80696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80697 : Forces 14 118 12 [3,1,0,8,0,6,0,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step80698 : Forces 14 118 12 [3,1,11,8,0,6,0,0,10,0,9,5,2] [] Required := by
  refine priced 10001 [(1429,p 0xb94a493447398314a),(1428,p 0xb94a4933c7398314a),(1429,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step80699 : Forces 14 118 12 [3,1,0,8,11,6,0,0,10,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492e992730839439c834618828c2),(1,p 0x1b35492e992730839439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step128770 : Forces 14 118 13 [3,1,0,8,0,6,11,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128771 : Forces 14 118 13 [3,1,12,8,0,6,11,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128772 : Forces 14 118 13 [3,1,0,8,12,6,11,0,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step158606 : Forces 14 118 14 [3,1,0,8,0,6,11,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158607 : Forces 14 118 14 [3,1,13,8,0,6,11,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180288 : Forces 14 118 16 [3,1,0,8,13,6,11,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180289 : Forces 14 118 16 [3,1,15,8,13,6,11,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180290 : Forces 14 118 16 [3,1,0,8,13,6,11,12,10,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step172651 : Forces 14 118 15 [3,1,0,8,13,6,11,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step180288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158608 : Forces 14 118 14 [3,1,0,8,13,6,11,12,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172651
  decide +kernel

theorem step158609 : Forces 14 118 14 [3,1,0,8,0,6,11,12,10,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step128773 : Forces 14 118 13 [3,1,0,8,0,6,11,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step158606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158607⟩, True.intro⟩, step158608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128774 : Forces 14 118 13 [3,1,0,8,0,6,11,0,10,12,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80700 : Forces 14 118 12 [3,1,0,8,0,6,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step128770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128771⟩, True.intro⟩, step128772⟩, True.intro⟩, True.intro⟩, step128773⟩, True.intro⟩, step128774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128775 : Forces 14 118 13 [3,1,0,8,0,6,0,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128776 : Forces 14 118 13 [3,1,12,8,0,6,0,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158610 : Forces 14 118 14 [3,1,0,8,12,6,0,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step158611 : Forces 14 118 14 [3,1,13,8,12,6,0,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180291 : Forces 14 118 16 [3,1,0,8,12,6,13,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180292 : Forces 14 118 16 [3,1,15,8,12,6,13,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180293 : Forces 14 118 16 [3,1,0,8,12,6,13,11,10,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step172652 : Forces 14 118 15 [3,1,0,8,12,6,13,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step180291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158612 : Forces 14 118 14 [3,1,0,8,12,6,13,11,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172652
  decide +kernel

theorem step158613 : Forces 14 118 14 [3,1,0,8,12,6,0,11,10,13,9,5,2] [] Required := by
  refine priced 9998 [(417,p 0xa92730939441c834618830c2),(416,p 0x992730839441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step128777 : Forces 14 118 13 [3,1,0,8,12,6,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step158610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158612⟩, True.intro⟩, True.intro⟩, step158613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158614 : Forces 14 118 14 [3,1,0,8,0,6,12,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158615 : Forces 14 118 14 [3,1,13,8,0,6,12,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158616 : Forces 14 118 14 [3,1,0,8,13,6,12,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step158617 : Forces 14 118 14 [3,1,0,8,0,6,12,11,10,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step128778 : Forces 14 118 13 [3,1,0,8,0,6,12,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step158614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158615⟩, True.intro⟩, step158616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128779 : Forces 14 118 13 [3,1,0,8,0,6,0,11,10,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step80701 : Forces 14 118 12 [3,1,0,8,0,6,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step128775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128776⟩, True.intro⟩, step128777⟩, True.intro⟩, step128778⟩, True.intro⟩, True.intro⟩, step128779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80702 : Forces 14 118 12 [3,1,0,8,0,6,0,0,10,11,9,5,2] [] Required := by
  refine priced 10002 [(31,p 0x5d528e622394834518828c2),(550,p 0x5d524e622394834518828c2),(31,p 0x55524e62231482c418820c2),(137,p 0x55320e61e31482c418820c2),(352,p 0x55320e61e314824418820c2),(107,p 0x55120e61e294824318818c2),(31,p 0x113c7398294a1c318818c2),(351,p 0x88e738529418c6),(31,p 0x842018c6)] ?_
  decide +kernel

theorem step42224 : Forces 14 118 11 [3,1,0,8,0,6,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step80697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80698⟩, True.intro⟩, step80699⟩, True.intro⟩, step80700⟩, step80701⟩, True.intro⟩, step80702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42225 : Forces 14 118 11 [3,1,0,8,0,6,0,0,0,10,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x174d120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step22446 : Forces 14 118 10 [3,1,0,8,0,6,0,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42220⟩, True.intro⟩, step42221⟩, True.intro⟩, step42222⟩, step42223⟩, step42224⟩, step42225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12133 : Forces 14 118 9 [3,1,0,8,0,6,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22440⟩, True.intro⟩, step22441⟩, True.intro⟩, step22442⟩, step22443⟩, step22444⟩, step22445⟩, step22446⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
