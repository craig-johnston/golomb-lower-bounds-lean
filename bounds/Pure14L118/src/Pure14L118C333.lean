import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30163 : Forces 14 118 11 [1,3,0,7,0,9,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step30164 : Forces 14 118 11 [1,3,10,7,0,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 10003 [(676,p 0x6db35492ea92730f1ca40c51862883142),(135,p 0xdae52924d11ce61a2948),(270,p 0x36a94a493447398314a),(676,p 0x32a94a493447398294a),(135,p 0xc94a513447398294a),(135,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step30165 : Forces 14 118 11 [1,3,0,7,10,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step55569 : Forces 14 118 12 [1,3,0,7,0,9,10,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55570 : Forces 14 118 12 [1,3,11,7,0,9,10,0,5,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa495290712830f1ca40c51852882942),(1,p 0x6d72949264a0e21061a2948)] ?_
  decide +kernel

theorem step95829 : Forces 14 118 13 [1,3,0,7,11,9,10,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step95830 : Forces 14 118 13 [1,3,12,7,11,9,10,0,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step95831 : Forces 14 118 13 [1,3,0,7,11,9,10,12,5,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step95832 : Forces 14 118 13 [1,3,0,7,11,9,10,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step95833 : Forces 14 118 13 [1,3,0,7,11,9,10,0,5,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step55571 : Forces 14 118 12 [1,3,0,7,11,9,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95831⟩, True.intro⟩, step95832⟩, step95833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95834 : Forces 14 118 13 [1,3,0,7,0,9,10,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95835 : Forces 14 118 13 [1,3,12,7,0,9,10,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step95836 : Forces 14 118 13 [1,3,0,7,12,9,10,11,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step137825 : Forces 14 118 14 [1,3,0,7,0,9,10,11,5,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step137826 : Forces 14 118 14 [1,3,13,7,0,9,10,11,5,12,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step137827 : Forces 14 118 14 [1,3,0,7,13,9,10,11,5,12,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad02c518828c2),(278,p 0x366ad42c518828c2)] ?_
  decide +kernel

theorem step137828 : Forces 14 118 14 [1,3,0,7,0,9,10,11,5,12,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step95837 : Forces 14 118 13 [1,3,0,7,0,9,10,11,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step137825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137826⟩, True.intro⟩, step137827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137829 : Forces 14 118 14 [1,3,0,7,0,9,10,11,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137830 : Forces 14 118 14 [1,3,13,7,0,9,10,11,5,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step137831 : Forces 14 118 14 [1,3,0,7,13,9,10,11,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step137832 : Forces 14 118 14 [1,3,0,7,0,9,10,11,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step95838 : Forces 14 118 13 [1,3,0,7,0,9,10,11,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step137829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137830⟩, True.intro⟩, step137831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55572 : Forces 14 118 12 [1,3,0,7,0,9,10,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95835⟩, True.intro⟩, step95836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95837⟩, step95838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55573 : Forces 14 118 12 [1,3,0,7,0,9,10,0,5,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step55574 : Forces 14 118 12 [1,3,0,7,0,9,10,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30166 : Forces 14 118 11 [1,3,0,7,0,9,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55570⟩, True.intro⟩, step55571⟩, True.intro⟩, True.intro⟩, step55572⟩, True.intro⟩, step55573⟩, step55574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55575 : Forces 14 118 12 [1,3,0,7,0,9,0,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step55576 : Forces 14 118 12 [1,3,11,7,0,9,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step55577 : Forces 14 118 12 [1,3,0,7,11,9,0,10,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step95839 : Forces 14 118 13 [1,3,0,7,0,9,11,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95840 : Forces 14 118 13 [1,3,12,7,0,9,11,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95841 : Forces 14 118 13 [1,3,0,7,12,9,11,10,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step137833 : Forces 14 118 14 [1,3,0,7,0,9,11,10,5,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step137834 : Forces 14 118 14 [1,3,13,7,0,9,11,10,5,12,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step137835 : Forces 14 118 14 [1,3,0,7,13,9,11,10,5,12,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step137836 : Forces 14 118 14 [1,3,0,7,0,9,11,10,5,12,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step95842 : Forces 14 118 13 [1,3,0,7,0,9,11,10,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step137833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137834⟩, True.intro⟩, step137835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95843 : Forces 14 118 13 [1,3,0,7,0,9,11,10,5,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step55578 : Forces 14 118 12 [1,3,0,7,0,9,11,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95840⟩, True.intro⟩, step95841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95842⟩, step95843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55579 : Forces 14 118 12 [1,3,0,7,0,9,0,10,5,11,0,6,2] [] Required := by
  refine priced 10002 [(217,p 0x366ad435691ab41528e626394834618830c2),(218,p 0x366ad4356916b41528e622394834518828c2),(435,p 0x366ad4356916b41524e61e39482c518828c2),(217,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step95844 : Forces 14 118 13 [1,3,0,7,0,9,0,10,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95845 : Forces 14 118 13 [1,3,12,7,0,9,0,10,5,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step95846 : Forces 14 118 13 [1,3,0,7,12,9,0,10,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step137837 : Forces 14 118 14 [1,3,0,7,0,9,12,10,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137838 : Forces 14 118 14 [1,3,13,7,0,9,12,10,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137839 : Forces 14 118 14 [1,3,0,7,13,9,12,10,5,0,11,6,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step137840 : Forces 14 118 14 [1,3,0,7,0,9,12,10,5,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step95847 : Forces 14 118 13 [1,3,0,7,0,9,12,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step137837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137838⟩, True.intro⟩, step137839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95848 : Forces 14 118 13 [1,3,0,7,0,9,0,10,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55580 : Forces 14 118 12 [1,3,0,7,0,9,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step95844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95845⟩, True.intro⟩, step95846⟩, True.intro⟩, step95847⟩, True.intro⟩, True.intro⟩, step95848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30167 : Forces 14 118 11 [1,3,0,7,0,9,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55576⟩, True.intro⟩, step55577⟩, True.intro⟩, step55578⟩, True.intro⟩, True.intro⟩, step55579⟩, step55580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30168 : Forces 14 118 11 [1,3,0,7,0,9,0,0,5,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d528e61e394834518828c2)] ?_
  decide +kernel

theorem step55581 : Forces 14 118 12 [1,3,0,7,0,9,0,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step55582 : Forces 14 118 12 [1,3,11,7,0,9,0,0,5,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step55583 : Forces 14 118 12 [1,3,0,7,11,9,0,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step95849 : Forces 14 118 13 [1,3,0,7,0,9,11,0,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95850 : Forces 14 118 13 [1,3,12,7,0,9,11,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step137841 : Forces 14 118 14 [1,3,0,7,12,9,11,0,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137842 : Forces 14 118 14 [1,3,13,7,12,9,11,0,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step137843 : Forces 14 118 14 [1,3,0,7,12,9,11,13,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step137844 : Forces 14 118 14 [1,3,0,7,12,9,11,0,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step95851 : Forces 14 118 13 [1,3,0,7,12,9,11,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step137841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137843⟩, True.intro⟩, step137844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137845 : Forces 14 118 14 [1,3,0,7,0,9,11,12,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137846 : Forces 14 118 14 [1,3,13,7,0,9,11,12,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step137847 : Forces 14 118 14 [1,3,0,7,13,9,11,12,5,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step137848 : Forces 14 118 14 [1,3,0,7,0,9,11,12,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step95852 : Forces 14 118 13 [1,3,0,7,0,9,11,12,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step137845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137846⟩, True.intro⟩, step137847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95853 : Forces 14 118 13 [1,3,0,7,0,9,11,0,5,12,10,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step55584 : Forces 14 118 12 [1,3,0,7,0,9,11,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step95849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95850⟩, True.intro⟩, step95851⟩, True.intro⟩, True.intro⟩, step95852⟩, True.intro⟩, step95853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55585 : Forces 14 118 12 [1,3,0,7,0,9,0,11,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step55586 : Forces 14 118 12 [1,3,0,7,0,9,0,0,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30169 : Forces 14 118 11 [1,3,0,7,0,9,0,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step55581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55582⟩, True.intro⟩, step55583⟩, True.intro⟩, step55584⟩, step55585⟩, True.intro⟩, step55586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16386 : Forces 14 118 10 [1,3,0,7,0,9,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30164⟩, True.intro⟩, step30165⟩, True.intro⟩, step30166⟩, step30167⟩, True.intro⟩, step30168⟩, step30169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30170 : Forces 14 118 11 [1,3,0,7,0,0,9,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30171 : Forces 14 118 11 [1,3,10,7,0,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(1429,p 0xdae52924c941c79e2948),(1428,p 0xdaa52924c841c79a2948)] ?_
  decide +kernel

theorem step55587 : Forces 14 118 12 [1,3,0,7,10,0,9,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55588 : Forces 14 118 12 [1,3,11,7,10,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step95854 : Forces 14 118 13 [1,3,0,7,10,11,9,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step95855 : Forces 14 118 13 [1,3,12,7,10,11,9,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step95856 : Forces 14 118 13 [1,3,0,7,10,11,9,12,5,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step95857 : Forces 14 118 13 [1,3,0,7,10,11,9,0,5,12,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step95858 : Forces 14 118 13 [1,3,0,7,10,11,9,0,5,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step55589 : Forces 14 118 12 [1,3,0,7,10,11,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95856⟩, True.intro⟩, step95857⟩, step95858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95859 : Forces 14 118 13 [1,3,0,7,10,0,9,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step95860 : Forces 14 118 13 [1,3,12,7,10,0,9,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step95861 : Forces 14 118 13 [1,3,0,7,10,12,9,11,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520528e34618830c2),(454,p 0x36d9aa48b520528e34518828c2)] ?_
  decide +kernel

theorem step95862 : Forces 14 118 13 [1,3,0,7,10,0,9,11,5,12,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step95863 : Forces 14 118 13 [1,3,0,7,10,0,9,11,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step55590 : Forces 14 118 12 [1,3,0,7,10,0,9,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95860⟩, True.intro⟩, True.intro⟩, step95861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95862⟩, step95863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55591 : Forces 14 118 12 [1,3,0,7,10,0,9,0,5,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step55592 : Forces 14 118 12 [1,3,0,7,10,0,9,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step30172 : Forces 14 118 11 [1,3,0,7,10,0,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55588⟩, True.intro⟩, True.intro⟩, step55589⟩, True.intro⟩, step55590⟩, True.intro⟩, step55591⟩, step55592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55593 : Forces 14 118 12 [1,3,0,7,0,10,9,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55594 : Forces 14 118 12 [1,3,11,7,0,10,9,0,5,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa495290712830f1ca40c51852882942),(1,p 0x6d72949264a0e21061a2948)] ?_
  decide +kernel

theorem step95864 : Forces 14 118 13 [1,3,0,7,11,10,9,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step95865 : Forces 14 118 13 [1,3,12,7,11,10,9,0,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step95866 : Forces 14 118 13 [1,3,0,7,11,10,9,12,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step95867 : Forces 14 118 13 [1,3,0,7,11,10,9,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step95868 : Forces 14 118 13 [1,3,0,7,11,10,9,0,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step55595 : Forces 14 118 12 [1,3,0,7,11,10,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95866⟩, True.intro⟩, step95867⟩, step95868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95869 : Forces 14 118 13 [1,3,0,7,0,10,9,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95870 : Forces 14 118 13 [1,3,12,7,0,10,9,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step95871 : Forces 14 118 13 [1,3,0,7,12,10,9,11,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step137849 : Forces 14 118 14 [1,3,0,7,0,10,9,11,5,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step137850 : Forces 14 118 14 [1,3,13,7,0,10,9,11,5,12,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step137851 : Forces 14 118 14 [1,3,0,7,13,10,9,11,5,12,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step137852 : Forces 14 118 14 [1,3,0,7,0,10,9,11,5,12,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step95872 : Forces 14 118 13 [1,3,0,7,0,10,9,11,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step137849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137850⟩, True.intro⟩, step137851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95873 : Forces 14 118 13 [1,3,0,7,0,10,9,11,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step55596 : Forces 14 118 12 [1,3,0,7,0,10,9,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95870⟩, True.intro⟩, step95871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95872⟩, step95873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55597 : Forces 14 118 12 [1,3,0,7,0,10,9,0,5,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step55598 : Forces 14 118 12 [1,3,0,7,0,10,9,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30173 : Forces 14 118 11 [1,3,0,7,0,10,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55594⟩, True.intro⟩, step55595⟩, True.intro⟩, True.intro⟩, step55596⟩, True.intro⟩, step55597⟩, step55598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55599 : Forces 14 118 12 [1,3,0,7,0,0,9,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step55600 : Forces 14 118 12 [1,3,11,7,0,0,9,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step95874 : Forces 14 118 13 [1,3,0,7,11,0,9,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step95875 : Forces 14 118 13 [1,3,12,7,11,0,9,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step137853 : Forces 14 118 14 [1,3,0,7,11,12,9,10,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step137854 : Forces 14 118 14 [1,3,13,7,11,12,9,10,5,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step137855 : Forces 14 118 14 [1,3,0,7,11,12,9,10,5,13,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step137856 : Forces 14 118 14 [1,3,0,7,11,12,9,10,5,0,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step95876 : Forces 14 118 13 [1,3,0,7,11,12,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step137853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137855⟩, step137856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95877 : Forces 14 118 13 [1,3,0,7,11,0,9,10,5,12,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step95878 : Forces 14 118 13 [1,3,0,7,11,0,9,10,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step55601 : Forces 14 118 12 [1,3,0,7,11,0,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95875⟩, True.intro⟩, True.intro⟩, step95876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95877⟩, step95878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95879 : Forces 14 118 13 [1,3,0,7,0,11,9,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95880 : Forces 14 118 13 [1,3,12,7,0,11,9,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95881 : Forces 14 118 13 [1,3,0,7,12,11,9,10,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step95882 : Forces 14 118 13 [1,3,0,7,0,11,9,10,5,12,0,6,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x6cd5a86ad22d682239482c518828c2),(1,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step95883 : Forces 14 118 13 [1,3,0,7,0,11,9,10,5,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step55602 : Forces 14 118 12 [1,3,0,7,0,11,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95880⟩, True.intro⟩, step95881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95882⟩, step95883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55603 : Forces 14 118 12 [1,3,0,7,0,0,9,10,5,11,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step55604 : Forces 14 118 12 [1,3,0,7,0,0,9,10,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30174 : Forces 14 118 11 [1,3,0,7,0,0,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55600⟩, True.intro⟩, step55601⟩, step55602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55603⟩, step55604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30175 : Forces 14 118 11 [1,3,0,7,0,0,9,0,5,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step55605 : Forces 14 118 12 [1,3,0,7,0,0,9,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step55606 : Forces 14 118 12 [1,3,11,7,0,0,9,0,5,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step55607 : Forces 14 118 12 [1,3,0,7,11,0,9,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step95884 : Forces 14 118 13 [1,3,0,7,0,11,9,0,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95885 : Forces 14 118 13 [1,3,12,7,0,11,9,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step137857 : Forces 14 118 14 [1,3,0,7,12,11,9,0,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137858 : Forces 14 118 14 [1,3,13,7,12,11,9,0,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step137859 : Forces 14 118 14 [1,3,0,7,12,11,9,13,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step137860 : Forces 14 118 14 [1,3,0,7,12,11,9,0,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step95886 : Forces 14 118 13 [1,3,0,7,12,11,9,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step137857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137859⟩, True.intro⟩, step137860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137861 : Forces 14 118 14 [1,3,0,7,0,11,9,12,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137862 : Forces 14 118 14 [1,3,13,7,0,11,9,12,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step137863 : Forces 14 118 14 [1,3,0,7,13,11,9,12,5,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step137864 : Forces 14 118 14 [1,3,0,7,0,11,9,12,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step95887 : Forces 14 118 13 [1,3,0,7,0,11,9,12,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step137861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137862⟩, True.intro⟩, step137863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95888 : Forces 14 118 13 [1,3,0,7,0,11,9,0,5,12,10,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step55608 : Forces 14 118 12 [1,3,0,7,0,11,9,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step95884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95885⟩, True.intro⟩, step95886⟩, True.intro⟩, True.intro⟩, step95887⟩, True.intro⟩, step95888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55609 : Forces 14 118 12 [1,3,0,7,0,0,9,11,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step55610 : Forces 14 118 12 [1,3,0,7,0,0,9,0,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30176 : Forces 14 118 11 [1,3,0,7,0,0,9,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step55605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55606⟩, True.intro⟩, step55607⟩, step55608⟩, True.intro⟩, step55609⟩, True.intro⟩, step55610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16387 : Forces 14 118 10 [1,3,0,7,0,0,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30171⟩, True.intro⟩, step30172⟩, step30173⟩, True.intro⟩, step30174⟩, True.intro⟩, step30175⟩, step30176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30177 : Forces 14 118 11 [1,3,0,7,0,0,0,9,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step30178 : Forces 14 118 11 [1,3,10,7,0,0,0,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step55611 : Forces 14 118 12 [1,3,0,7,10,0,0,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step55612 : Forces 14 118 12 [1,3,11,7,10,0,0,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step55613 : Forces 14 118 12 [1,3,0,7,10,11,0,9,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step95889 : Forces 14 118 13 [1,3,0,7,10,0,11,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step95890 : Forces 14 118 13 [1,3,12,7,10,0,11,9,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step95891 : Forces 14 118 13 [1,3,0,7,10,12,11,9,5,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step95892 : Forces 14 118 13 [1,3,0,7,10,0,11,9,5,12,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step95893 : Forces 14 118 13 [1,3,0,7,10,0,11,9,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step55614 : Forces 14 118 12 [1,3,0,7,10,0,11,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95890⟩, True.intro⟩, True.intro⟩, step95891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95892⟩, step95893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55615 : Forces 14 118 12 [1,3,0,7,10,0,0,9,5,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step55616 : Forces 14 118 12 [1,3,0,7,10,0,0,9,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step30179 : Forces 14 118 11 [1,3,0,7,10,0,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55612⟩, True.intro⟩, True.intro⟩, step55613⟩, step55614⟩, True.intro⟩, True.intro⟩, step55615⟩, step55616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55617 : Forces 14 118 12 [1,3,0,7,0,10,0,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step55618 : Forces 14 118 12 [1,3,11,7,0,10,0,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step55619 : Forces 14 118 12 [1,3,0,7,11,10,0,9,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step95894 : Forces 14 118 13 [1,3,0,7,0,10,11,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95895 : Forces 14 118 13 [1,3,12,7,0,10,11,9,5,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xdae529229481a3148)] ?_
  decide +kernel

theorem step95896 : Forces 14 118 13 [1,3,0,7,12,10,11,9,5,0,0,6,2] [] Required := by
  refine priced 9997 [(278,p 0x6db35491aa40a51c528c34618830c2),(555,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step95897 : Forces 14 118 13 [1,3,0,7,0,10,11,9,5,12,0,6,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x6cd5a86ad22d682239482c518828c2),(1,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step95898 : Forces 14 118 13 [1,3,0,7,0,10,11,9,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step55620 : Forces 14 118 12 [1,3,0,7,0,10,11,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95895⟩, True.intro⟩, step95896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95897⟩, step95898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55621 : Forces 14 118 12 [1,3,0,7,0,10,0,9,5,11,0,6,2] [] Required := by
  refine priced 10002 [(217,p 0x366ad435691ab41528e626394834618830c2),(218,p 0x366ad4356916b41528e622394834518828c2),(435,p 0x366ad4356916b41524e61e39482c518828c2),(217,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step95899 : Forces 14 118 13 [1,3,0,7,0,10,0,9,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95900 : Forces 14 118 13 [1,3,12,7,0,10,0,9,5,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step95901 : Forces 14 118 13 [1,3,0,7,12,10,0,9,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step137865 : Forces 14 118 14 [1,3,0,7,0,10,12,9,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137866 : Forces 14 118 14 [1,3,13,7,0,10,12,9,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step174888 : Forces 14 118 16 [1,3,0,7,13,10,12,9,5,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174889 : Forces 14 118 16 [1,3,15,7,13,10,12,9,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174890 : Forces 14 118 16 [1,3,0,7,13,10,12,9,5,15,11,6,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step163939 : Forces 14 118 15 [1,3,0,7,13,10,12,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step174888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137867 : Forces 14 118 14 [1,3,0,7,13,10,12,9,5,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step163939
  decide +kernel

theorem step137868 : Forces 14 118 14 [1,3,0,7,0,10,12,9,5,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step95902 : Forces 14 118 13 [1,3,0,7,0,10,12,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step137865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137866⟩, True.intro⟩, step137867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95903 : Forces 14 118 13 [1,3,0,7,0,10,0,9,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55622 : Forces 14 118 12 [1,3,0,7,0,10,0,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step95899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95900⟩, True.intro⟩, step95901⟩, True.intro⟩, step95902⟩, True.intro⟩, True.intro⟩, step95903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30180 : Forces 14 118 11 [1,3,0,7,0,10,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55618⟩, True.intro⟩, step55619⟩, True.intro⟩, step55620⟩, True.intro⟩, True.intro⟩, step55621⟩, step55622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55623 : Forces 14 118 12 [1,3,0,7,0,0,10,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step55624 : Forces 14 118 12 [1,3,11,7,0,0,10,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step95904 : Forces 14 118 13 [1,3,0,7,11,0,10,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step95905 : Forces 14 118 13 [1,3,12,7,11,0,10,9,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step137869 : Forces 14 118 14 [1,3,0,7,11,12,10,9,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step137870 : Forces 14 118 14 [1,3,13,7,11,12,10,9,5,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step137871 : Forces 14 118 14 [1,3,0,7,11,12,10,9,5,13,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step137872 : Forces 14 118 14 [1,3,0,7,11,12,10,9,5,0,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step95906 : Forces 14 118 13 [1,3,0,7,11,12,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step137869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137871⟩, step137872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95907 : Forces 14 118 13 [1,3,0,7,11,0,10,9,5,12,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step95908 : Forces 14 118 13 [1,3,0,7,11,0,10,9,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step55625 : Forces 14 118 12 [1,3,0,7,11,0,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95905⟩, True.intro⟩, True.intro⟩, step95906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95907⟩, step95908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95909 : Forces 14 118 13 [1,3,0,7,0,11,10,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95910 : Forces 14 118 13 [1,3,12,7,0,11,10,9,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step95911 : Forces 14 118 13 [1,3,0,7,12,11,10,9,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step95912 : Forces 14 118 13 [1,3,0,7,0,11,10,9,5,12,0,6,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x6cd5a86ad22d682239482c518828c2),(1,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step137873 : Forces 14 118 14 [1,3,0,7,0,11,10,9,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137874 : Forces 14 118 14 [1,3,13,7,0,11,10,9,5,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step137875 : Forces 14 118 14 [1,3,0,7,13,11,10,9,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step137876 : Forces 14 118 14 [1,3,0,7,0,11,10,9,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step95913 : Forces 14 118 13 [1,3,0,7,0,11,10,9,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step137873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137874⟩, True.intro⟩, step137875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55626 : Forces 14 118 12 [1,3,0,7,0,11,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95910⟩, True.intro⟩, step95911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95912⟩, step95913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55627 : Forces 14 118 12 [1,3,0,7,0,0,10,9,5,11,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step55628 : Forces 14 118 12 [1,3,0,7,0,0,10,9,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30181 : Forces 14 118 11 [1,3,0,7,0,0,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55624⟩, True.intro⟩, step55625⟩, step55626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55627⟩, step55628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30182 : Forces 14 118 11 [1,3,0,7,0,0,0,9,5,10,0,6,2] [] Required := by
  refine priced 10002 [(313,p 0x6cd5a86ad235682aaa2414834618830c2),(156,p 0x6cd5a86ad235682aaa2414834518828c2),(312,p 0x6cd5a86ad22d682a9a231482c518828c2),(313,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step55629 : Forces 14 118 12 [1,3,0,7,0,0,0,9,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step55630 : Forces 14 118 12 [1,3,11,7,0,0,0,9,5,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step55631 : Forces 14 118 12 [1,3,0,7,11,0,0,9,5,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step95914 : Forces 14 118 13 [1,3,0,7,0,11,0,9,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95915 : Forces 14 118 13 [1,3,12,7,0,11,0,9,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step137877 : Forces 14 118 14 [1,3,0,7,12,11,0,9,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step137878 : Forces 14 118 14 [1,3,13,7,12,11,0,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step174891 : Forces 14 118 16 [1,3,0,7,12,11,13,9,5,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174892 : Forces 14 118 16 [1,3,15,7,12,11,13,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174893 : Forces 14 118 16 [1,3,0,7,12,11,13,9,5,15,10,6,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step163940 : Forces 14 118 15 [1,3,0,7,12,11,13,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step174891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137879 : Forces 14 118 14 [1,3,0,7,12,11,13,9,5,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step163940
  decide +kernel

theorem step137880 : Forces 14 118 14 [1,3,0,7,12,11,0,9,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step95916 : Forces 14 118 13 [1,3,0,7,12,11,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step137877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137879⟩, True.intro⟩, True.intro⟩, step137880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137881 : Forces 14 118 14 [1,3,0,7,0,11,12,9,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137882 : Forces 14 118 14 [1,3,13,7,0,11,12,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step174894 : Forces 14 118 16 [1,3,0,7,13,11,12,9,5,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174895 : Forces 14 118 16 [1,3,15,7,13,11,12,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174896 : Forces 14 118 16 [1,3,0,7,13,11,12,9,5,15,10,6,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step163941 : Forces 14 118 15 [1,3,0,7,13,11,12,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step174894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137883 : Forces 14 118 14 [1,3,0,7,13,11,12,9,5,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step163941
  decide +kernel

theorem step137884 : Forces 14 118 14 [1,3,0,7,0,11,12,9,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step95917 : Forces 14 118 13 [1,3,0,7,0,11,12,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step137881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137882⟩, True.intro⟩, step137883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95918 : Forces 14 118 13 [1,3,0,7,0,11,0,9,5,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step55632 : Forces 14 118 12 [1,3,0,7,0,11,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step95914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95915⟩, True.intro⟩, step95916⟩, True.intro⟩, step95917⟩, True.intro⟩, True.intro⟩, step95918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95919 : Forces 14 118 13 [1,3,0,7,0,0,11,9,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step95920 : Forces 14 118 13 [1,3,12,7,0,0,11,9,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step137885 : Forces 14 118 14 [1,3,0,7,12,0,11,9,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137886 : Forces 14 118 14 [1,3,13,7,12,0,11,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step137887 : Forces 14 118 14 [1,3,0,7,12,13,11,9,5,0,10,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step137888 : Forces 14 118 14 [1,3,0,7,12,0,11,9,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step95921 : Forces 14 118 13 [1,3,0,7,12,0,11,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step137885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137886⟩, True.intro⟩, True.intro⟩, step137887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137889 : Forces 14 118 14 [1,3,0,7,0,12,11,9,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137890 : Forces 14 118 14 [1,3,13,7,0,12,11,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step137891 : Forces 14 118 14 [1,3,0,7,13,12,11,9,5,0,10,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step137892 : Forces 14 118 14 [1,3,0,7,0,12,11,9,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step95922 : Forces 14 118 13 [1,3,0,7,0,12,11,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step137889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137890⟩, True.intro⟩, step137891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95923 : Forces 14 118 13 [1,3,0,7,0,0,11,9,5,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step55633 : Forces 14 118 12 [1,3,0,7,0,0,11,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step95919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95920⟩, True.intro⟩, step95921⟩, step95922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55634 : Forces 14 118 12 [1,3,0,7,0,0,0,9,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30183 : Forces 14 118 11 [1,3,0,7,0,0,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step55629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55630⟩, True.intro⟩, step55631⟩, step55632⟩, step55633⟩, True.intro⟩, True.intro⟩, step55634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16388 : Forces 14 118 10 [1,3,0,7,0,0,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30178⟩, True.intro⟩, step30179⟩, step30180⟩, step30181⟩, True.intro⟩, True.intro⟩, step30182⟩, step30183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16389 : Forces 14 118 10 [1,3,0,7,0,0,0,0,5,9,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4baaaa2394834518828c2),(527,p 0xd9ab50d5a4aaa99e31482c518828c2)] ?_
  decide +kernel

end Pure14L118
