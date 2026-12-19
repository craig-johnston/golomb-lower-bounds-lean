import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5178 : Forces 15 137 11 [1,3,0,0,0,6,0,0,9,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa49cc44f34518828c2),(2,p 0x3a73165cb524aa641cc3cd24418820c2),(2,p 0x731854a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11723 : Forces 15 137 12 [1,3,10,0,0,6,0,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step11724 : Forces 15 137 12 [1,3,10,11,0,6,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0xe9cc59d31492ea92730f1ca40c51862883142),(909,p 0x1d398b2e5a9255320e61e3148),(454,p 0xa5284210)] ?_
  decide +kernel

theorem step21671 : Forces 15 137 13 [1,3,10,0,11,6,0,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step21672 : Forces 15 137 13 [1,3,10,12,11,6,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step21673 : Forces 15 137 13 [1,3,10,0,11,6,12,0,9,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step39138 : Forces 15 137 16 [1,3,10,0,11,6,0,12,9,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39139 : Forces 15 137 16 [1,3,10,15,11,6,0,12,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step39140 : Forces 15 137 16 [1,3,10,0,11,6,15,12,9,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step39141 : Forces 15 137 16 [1,3,10,0,11,6,0,12,9,15,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e624a94730939478c41862083102),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step39142 : Forces 15 137 16 [1,3,10,0,11,6,0,12,9,0,8,15,5,2] [] Required := by
  refine priced 10004 [(667,p 0xe9aa48b520a92730939478c41862083102),(666,p 0x5a943c73982108),(667,p 0x52943c73982108)] ?_
  decide +kernel

theorem step36320 : Forces 15 137 15 [1,3,10,0,11,6,0,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39139⟩, True.intro⟩, True.intro⟩, step39140⟩, True.intro⟩, True.intro⟩, step39141⟩, True.intro⟩, step39142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31023 : Forces 15 137 14 [1,3,10,0,11,6,0,12,9,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36320
  decide +kernel

theorem step21674 : Forces 15 137 13 [1,3,10,0,11,6,0,12,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31023
  decide +kernel

theorem step21675 : Forces 15 137 13 [1,3,10,0,11,6,0,0,9,12,8,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x74e62c731439892eb94730939478c41862083102),(83,p 0x74e62c731439892ea92730839478c41862083102),(250,p 0xe98c5913c73982108)] ?_
  decide +kernel

theorem step21676 : Forces 15 137 13 [1,3,10,0,11,6,0,0,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step11725 : Forces 15 137 12 [1,3,10,0,11,6,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21672⟩, True.intro⟩, True.intro⟩, step21673⟩, step21674⟩, True.intro⟩, step21675⟩, True.intro⟩, step21676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21677 : Forces 15 137 13 [1,3,10,0,0,6,11,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step21678 : Forces 15 137 13 [1,3,10,12,0,6,11,0,9,0,8,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e62ce9ca4972d071483131ca40e51872883942),(209,p 0x1d398b2e5a9254941c420c3c62902946),(833,p 0xe9cc5972d492a4a0e21061e3148),(208,p 0xe9cc5972d49264a0e21061e3148),(834,p 0x5294)] ?_
  decide +kernel

theorem step21679 : Forces 15 137 13 [1,3,10,0,12,6,11,0,9,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step21680 : Forces 15 137 13 [1,3,10,0,0,6,11,12,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9229481e68841842082102),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step21681 : Forces 15 137 13 [1,3,10,0,0,6,11,0,9,12,8,0,5,2] [] Required := by
  refine priced 164 [(3,p 0x74e62c731439892e5a0e2d062678c41862083102),(8,p 0x74e62c731439892e5a0e29062278c41862083102),(4,p 0x3a7316318a2a4a0e21061e58841842082102),(1,p 0x3a631625081a2108)] ?_
  decide +kernel

theorem step21682 : Forces 15 137 13 [1,3,10,0,0,6,11,0,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step11726 : Forces 15 137 12 [1,3,10,0,0,6,11,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21678⟩, step21679⟩, True.intro⟩, True.intro⟩, step21680⟩, True.intro⟩, step21681⟩, True.intro⟩, step21682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21683 : Forces 15 137 13 [1,3,10,0,0,6,0,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step21684 : Forces 15 137 13 [1,3,10,12,0,6,0,11,9,0,8,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62ce96a48b520a92731118a40c51862883142),(857,p 0xe9cc5972d4914a41320e61e3148),(571,p 0xe98c5972d4914a41120e61a3148)] ?_
  decide +kernel

theorem step39143 : Forces 15 137 16 [1,3,10,0,12,6,0,11,9,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39144 : Forces 15 137 16 [1,3,10,15,12,6,0,11,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step40878 : Forces 15 137 17 [1,3,10,0,12,6,15,11,9,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40879 : Forces 15 137 17 [1,3,10,16,12,6,15,11,9,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step40880 : Forces 15 137 17 [1,3,10,0,12,6,15,11,9,16,8,0,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step40881 : Forces 15 137 17 [1,3,10,0,12,6,15,11,9,0,8,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step39145 : Forces 15 137 16 [1,3,10,0,12,6,15,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step40878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40880⟩, True.intro⟩, step40881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40882 : Forces 15 137 17 [1,3,10,0,12,6,0,11,9,15,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40883 : Forces 15 137 17 [1,3,10,16,12,6,0,11,9,15,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839439c8),(2,p 0x3a73164c839839ca),(2,p 0x398c2239cc)] ?_
  decide +kernel

theorem step42175 : Forces 15 137 18 [1,3,10,0,12,6,16,11,9,15,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42176 : Forces 15 137 18 [1,3,10,17,12,6,16,11,9,15,8,0,5,2] [] Required := by
  refine collision 0 5 7 11 43 ?_
  decide +kernel

theorem step42177 : Forces 15 137 18 [1,3,10,0,12,6,16,11,9,15,8,17,5,2] [] Required := by
  refine collision 8 10 11 14 24 ?_
  decide +kernel

theorem step40884 : Forces 15 137 17 [1,3,10,0,12,6,16,11,9,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step42175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40885 : Forces 15 137 17 [1,3,10,0,12,6,0,11,9,15,8,16,5,2] [] Required := by
  refine collision 9 11 11 14 23 ?_
  decide +kernel

theorem step39146 : Forces 15 137 16 [1,3,10,0,12,6,0,11,9,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step40882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40883⟩, True.intro⟩, True.intro⟩, step40884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39147 : Forces 15 137 16 [1,3,10,0,12,6,0,11,9,0,8,15,5,2] [] Required := by
  refine collision 7 9 11 13 20 ?_
  decide +kernel

theorem step36321 : Forces 15 137 15 [1,3,10,0,12,6,0,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39144⟩, True.intro⟩, True.intro⟩, step39145⟩, True.intro⟩, True.intro⟩, step39146⟩, True.intro⟩, step39147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31024 : Forces 15 137 14 [1,3,10,0,12,6,0,11,9,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36321
  decide +kernel

theorem step21685 : Forces 15 137 13 [1,3,10,0,12,6,0,11,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31024
  decide +kernel

theorem step21686 : Forces 15 137 13 [1,3,10,0,0,6,12,11,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9229481e68841842082102),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step21687 : Forces 15 137 13 [1,3,10,0,0,6,0,11,9,12,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step21688 : Forces 15 137 13 [1,3,10,0,0,6,0,11,9,0,8,12,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step11727 : Forces 15 137 12 [1,3,10,0,0,6,0,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21684⟩, step21685⟩, True.intro⟩, step21686⟩, True.intro⟩, True.intro⟩, step21687⟩, True.intro⟩, step21688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11728 : Forces 15 137 12 [1,3,10,0,0,6,0,0,9,11,8,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0xe9cc58e62873125d728e62278c41862083102),(323,p 0x74e62c631455320e61e58841842082102),(322,p 0x44739c294a)] ?_
  decide +kernel

theorem step11729 : Forces 15 137 12 [1,3,10,0,0,6,0,0,9,0,8,11,5,2] [] Required := by
  refine priced 8 [(1,p 0x2e5a9255320e61e68841842082102),(1,p 0x2a529244f1ce61a2108),(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step5179 : Forces 15 137 11 [1,3,10,0,0,6,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step11723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11724⟩, step11725⟩, True.intro⟩, step11726⟩, step11727⟩, True.intro⟩, step11728⟩, True.intro⟩, step11729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5180 : Forces 15 137 11 [1,3,0,10,0,6,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 10001 [(68,p 0x1d398b3a72926572ce62641483c618830c2),(69,p 0x1d398b3a729265528e62641483c618830c2),(68,p 0x1d398b3a72925d528e626414834618830c2),(69,p 0x1d398b3a72925d528e622394834618830c2),(137,p 0x1d398b3a72925d524e622394834618830c2),(822,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step11730 : Forces 15 137 12 [1,3,0,0,10,6,0,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step21689 : Forces 15 137 13 [1,3,11,0,10,6,0,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step21690 : Forces 15 137 13 [1,3,11,12,10,6,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step21691 : Forces 15 137 13 [1,3,11,0,10,6,12,0,9,0,8,0,5,2] [] Required := by
  refine priced 9998 [(156,p 0x74e62ce9ca497290712830941478c41862083102),(469,p 0x74e62ce98a497290712830941478c41862083102),(312,p 0x3a73165cb524992838841868841842082102),(1563,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step31025 : Forces 15 137 14 [1,3,11,0,10,6,0,12,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31026 : Forces 15 137 14 [1,3,11,13,10,6,0,12,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31027 : Forces 15 137 14 [1,3,11,0,10,6,13,12,9,0,8,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cc59d314916a40a51c78c41862083102),(1539,p 0xc6305294),(769,p 0x6318)] ?_
  decide +kernel

theorem step31028 : Forces 15 137 14 [1,3,11,0,10,6,0,12,9,13,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step31029 : Forces 15 137 14 [1,3,11,0,10,6,0,12,9,0,8,13,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step21692 : Forces 15 137 13 [1,3,11,0,10,6,0,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31026⟩, True.intro⟩, True.intro⟩, step31027⟩, True.intro⟩, True.intro⟩, step31028⟩, True.intro⟩, step31029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21693 : Forces 15 137 13 [1,3,11,0,10,6,0,0,9,12,8,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x74e62c731439892eb94730939478c41862083102),(83,p 0x74e62c731439892ea92730839478c41862083102),(250,p 0xe98c5913c73982108)] ?_
  decide +kernel

theorem step21694 : Forces 15 137 13 [1,3,11,0,10,6,0,0,9,0,8,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x172d492688e730739468841842082102),(1,p 0xb94a4933c73982108),(2,p 0x52944c739c2108)] ?_
  decide +kernel

theorem step11731 : Forces 15 137 12 [1,3,11,0,10,6,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21690⟩, True.intro⟩, True.intro⟩, step21691⟩, step21692⟩, True.intro⟩, step21693⟩, True.intro⟩, step21694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11732 : Forces 15 137 12 [1,3,0,11,10,6,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0xe9cc59d31492ea92730939441c834618830c2),(313,p 0xe9cc59d31492ea92730839439c834518828c2),(312,p 0xe9cc59d31492e992730839439c834518828c2),(313,p 0x318c2239ce)] ?_
  decide +kernel

theorem step21695 : Forces 15 137 13 [1,3,0,0,10,6,11,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step21696 : Forces 15 137 13 [1,3,12,0,10,6,11,0,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step21697 : Forces 15 137 13 [1,3,0,12,10,6,11,0,9,0,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x74e62ce9ca497290712830941442083c618830c2)] ?_
  decide +kernel

theorem step21698 : Forces 15 137 13 [1,3,0,0,10,6,11,12,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step21699 : Forces 15 137 13 [1,3,0,0,10,6,11,0,9,12,8,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62c731439892e520e290612828f34618830c2),(370,p 0xe63099083891c318818c2)] ?_
  decide +kernel

theorem step21700 : Forces 15 137 13 [1,3,0,0,10,6,11,0,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step11733 : Forces 15 137 12 [1,3,0,0,10,6,11,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21696⟩, step21697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21698⟩, True.intro⟩, step21699⟩, True.intro⟩, step21700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21701 : Forces 15 137 13 [1,3,0,0,10,6,0,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step21702 : Forces 15 137 13 [1,3,12,0,10,6,0,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step21703 : Forces 15 137 13 [1,3,0,12,10,6,0,11,9,0,8,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step21704 : Forces 15 137 13 [1,3,0,0,10,6,12,11,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step21705 : Forces 15 137 13 [1,3,0,0,10,6,0,11,9,12,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step21706 : Forces 15 137 13 [1,3,0,0,10,6,0,11,9,0,8,12,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step11734 : Forces 15 137 12 [1,3,0,0,10,6,0,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21702⟩, step21703⟩, True.intro⟩, True.intro⟩, step21704⟩, True.intro⟩, True.intro⟩, step21705⟩, True.intro⟩, step21706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11735 : Forces 15 137 12 [1,3,0,0,10,6,0,0,9,11,8,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cc58e62873125d524e612728f34618830c2),(370,p 0x398c2688e73091c318818c2)] ?_
  decide +kernel

theorem step11736 : Forces 15 137 12 [1,3,0,0,10,6,0,0,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step5181 : Forces 15 137 11 [1,3,0,0,10,6,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step11730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11731⟩, step11732⟩, True.intro⟩, True.intro⟩, step11733⟩, step11734⟩, True.intro⟩, step11735⟩, True.intro⟩, step11736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11737 : Forces 15 137 12 [1,3,0,0,0,6,10,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step21707 : Forces 15 137 13 [1,3,11,0,0,6,10,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step21708 : Forces 15 137 13 [1,3,11,12,0,6,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e62ce9ca4972d071483131ca40e51872883942),(209,p 0x1d398b2e5a9254941c420c3c62902946),(833,p 0xe9cc5972d492a4a0e21061e3148),(208,p 0xe9cc5972d49264a0e21061e3148),(834,p 0x5294)] ?_
  decide +kernel

theorem step31030 : Forces 15 137 14 [1,3,11,0,12,6,10,0,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31031 : Forces 15 137 14 [1,3,11,13,12,6,10,0,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step31032 : Forces 15 137 14 [1,3,11,0,12,6,10,13,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1d398b3a6a922d4816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102),(645,p 0xc6305294)] ?_
  decide +kernel

theorem step31033 : Forces 15 137 14 [1,3,11,0,12,6,10,0,9,13,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0714830941478c41862083102),(1,p 0x6318)] ?_
  decide +kernel

theorem step31034 : Forces 15 137 14 [1,3,11,0,12,6,10,0,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step21709 : Forces 15 137 13 [1,3,11,0,12,6,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31032⟩, True.intro⟩, step31033⟩, True.intro⟩, step31034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21710 : Forces 15 137 13 [1,3,11,0,0,6,10,12,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9229481e68841842082102),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step21711 : Forces 15 137 13 [1,3,11,0,0,6,10,0,9,12,8,0,5,2] [] Required := by
  refine priced 164 [(3,p 0x74e62c731439892e5a0e2d062678c41862083102),(8,p 0x74e62c731439892e5a0e29062278c41862083102),(4,p 0x3a7316318a2a4a0e21061e58841842082102),(1,p 0x3a631625081a2108)] ?_
  decide +kernel

theorem step21712 : Forces 15 137 13 [1,3,11,0,0,6,10,0,9,0,8,12,5,2] [] Required := by
  refine priced 10001 [(833,p 0x192d492a4a0e21061e68841842082102),(834,p 0xb96a49321071e58841842082102),(833,p 0xa94a49321071a2108)] ?_
  decide +kernel

theorem step11738 : Forces 15 137 12 [1,3,11,0,0,6,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21708⟩, step21709⟩, True.intro⟩, True.intro⟩, step21710⟩, True.intro⟩, step21711⟩, True.intro⟩, step21712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11739 : Forces 15 137 12 [1,3,0,11,0,6,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step21713 : Forces 15 137 13 [1,3,0,0,11,6,10,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step21714 : Forces 15 137 13 [1,3,12,0,11,6,10,0,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step21715 : Forces 15 137 13 [1,3,0,12,11,6,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x74e62ce9ca497290712830941442083c618830c2)] ?_
  decide +kernel

theorem step21716 : Forces 15 137 13 [1,3,0,0,11,6,10,12,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step21717 : Forces 15 137 13 [1,3,0,0,11,6,10,0,9,12,8,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62c731439892e520e290612828f34618830c2),(370,p 0xe63099083891c318818c2)] ?_
  decide +kernel

theorem step21718 : Forces 15 137 13 [1,3,0,0,11,6,10,0,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step11740 : Forces 15 137 12 [1,3,0,0,11,6,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21714⟩, step21715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21716⟩, True.intro⟩, step21717⟩, True.intro⟩, step21718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11741 : Forces 15 137 12 [1,3,0,0,0,6,10,11,9,0,8,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step11742 : Forces 15 137 12 [1,3,0,0,0,6,10,0,9,11,8,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11743 : Forces 15 137 12 [1,3,0,0,0,6,10,0,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5182 : Forces 15 137 11 [1,3,0,0,0,6,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step11737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11738⟩, step11739⟩, step11740⟩, True.intro⟩, True.intro⟩, step11741⟩, True.intro⟩, step11742⟩, True.intro⟩, step11743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11744 : Forces 15 137 12 [1,3,0,0,0,6,0,10,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step21719 : Forces 15 137 13 [1,3,11,0,0,6,0,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step21720 : Forces 15 137 13 [1,3,11,12,0,6,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 10001 [(217,p 0x74e62ce98a48b52099273111ca40c51862883142),(218,p 0x74e62cb96a48b520992730f18a40a51852882942),(1087,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step31035 : Forces 15 137 14 [1,3,11,0,12,6,0,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31036 : Forces 15 137 14 [1,3,11,13,12,6,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31037 : Forces 15 137 14 [1,3,11,0,12,6,13,10,9,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step31038 : Forces 15 137 14 [1,3,11,0,12,6,0,10,9,13,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31039 : Forces 15 137 14 [1,3,11,0,12,6,0,10,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step21721 : Forces 15 137 13 [1,3,11,0,12,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31036⟩, True.intro⟩, True.intro⟩, step31037⟩, True.intro⟩, True.intro⟩, step31038⟩, True.intro⟩, step31039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21722 : Forces 15 137 13 [1,3,11,0,0,6,12,10,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9229481e68841842082102),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step21723 : Forces 15 137 13 [1,3,11,0,0,6,0,10,9,12,8,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21724 : Forces 15 137 13 [1,3,11,0,0,6,0,10,9,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11745 : Forces 15 137 12 [1,3,11,0,0,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21720⟩, step21721⟩, True.intro⟩, step21722⟩, True.intro⟩, True.intro⟩, step21723⟩, True.intro⟩, step21724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11746 : Forces 15 137 12 [1,3,0,11,0,6,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39491aa41728e626414834618830c2),(209,p 0xe9cc59d314916a41524e622394834618830c2),(833,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step21725 : Forces 15 137 13 [1,3,0,0,11,6,0,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31040 : Forces 15 137 14 [1,3,12,0,11,6,0,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31041 : Forces 15 137 14 [1,3,12,13,11,6,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31042 : Forces 15 137 14 [1,3,12,0,11,6,13,10,9,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step31043 : Forces 15 137 14 [1,3,12,0,11,6,0,10,9,13,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31044 : Forces 15 137 14 [1,3,12,0,11,6,0,10,9,0,8,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step21726 : Forces 15 137 13 [1,3,12,0,11,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31041⟩, True.intro⟩, True.intro⟩, step31042⟩, True.intro⟩, True.intro⟩, step31043⟩, True.intro⟩, step31044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21727 : Forces 15 137 13 [1,3,0,12,11,6,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step21728 : Forces 15 137 13 [1,3,0,0,11,6,12,10,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step21729 : Forces 15 137 13 [1,3,0,0,11,6,0,10,9,12,8,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step21730 : Forces 15 137 13 [1,3,0,0,11,6,0,10,9,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11747 : Forces 15 137 12 [1,3,0,0,11,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21726⟩, step21727⟩, True.intro⟩, True.intro⟩, step21728⟩, True.intro⟩, True.intro⟩, step21729⟩, True.intro⟩, step21730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11748 : Forces 15 137 12 [1,3,0,0,0,6,11,10,9,0,8,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step11749 : Forces 15 137 12 [1,3,0,0,0,6,0,10,9,11,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step11750 : Forces 15 137 12 [1,3,0,0,0,6,0,10,9,0,8,11,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step5183 : Forces 15 137 11 [1,3,0,0,0,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step11744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11745⟩, step11746⟩, step11747⟩, True.intro⟩, step11748⟩, True.intro⟩, True.intro⟩, step11749⟩, True.intro⟩, step11750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5184 : Forces 15 137 11 [1,3,0,0,0,6,0,0,9,10,8,0,5,2] [] Required := by
  refine priced 9997 [(395,p 0x1d398b1cc50e624cae59cc4cf34618830c2),(131,p 0x1d398b1cc50e624baa49cc44f34518828c2),(132,p 0x1d398b1cc50e624baa49cc3cf34518828c2),(131,p 0x1d398b1cc50c624baa49cc3cf34518828c2),(395,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5185 : Forces 15 137 11 [1,3,0,0,0,6,0,0,9,0,8,10,5,2] [] Required := by
  refine priced 10002 [(233,p 0x74e524caa49cc4cf34618830c2),(67,p 0x74e524ba649cc44f34618830c2),(100,p 0x74c524aa649cc44f24418820c2),(767,p 0x5cb524aa641cc3cd24418820c2),(400,p 0x5ca5249a239cc34b1c318818c2),(133,p 0x739c294a)] ?_
  decide +kernel

theorem step2361 : Forces 15 137 10 [1,3,0,0,0,6,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step5178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5179⟩, step5180⟩, step5181⟩, True.intro⟩, step5182⟩, step5183⟩, True.intro⟩, step5184⟩, True.intro⟩, step5185⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
