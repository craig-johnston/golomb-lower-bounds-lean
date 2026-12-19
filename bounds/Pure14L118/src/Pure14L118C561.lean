import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17854 : Forces 14 118 10 [1,4,0,3,0,0,0,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step17855 : Forces 14 118 10 [1,4,9,3,0,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x1b54a5249a279a2948)] ?_
  decide +kernel

theorem step17856 : Forces 14 118 10 [1,4,0,3,9,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 10005 [(896,p 0xdb66a925d54c8314398834518828c2),(149,p 0x3652944d33c631431882c418820c2),(448,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step33529 : Forces 14 118 11 [1,4,0,3,0,9,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step33530 : Forces 14 118 11 [1,4,10,3,0,9,0,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0xcaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step33531 : Forces 14 118 11 [1,4,0,3,10,9,0,0,7,0,0,6,2] [] Required := by
  refine priced 21 [(1,p 0x6db354932a92730939441c834618830c2),(1,p 0x6db35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step64146 : Forces 14 118 12 [1,4,0,3,0,9,10,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step64147 : Forces 14 118 12 [1,4,11,3,0,9,10,0,7,0,0,6,2] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step64148 : Forces 14 118 12 [1,4,0,3,11,9,10,0,7,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907128309414420834618830c2),(1,p 0x36d9aa4972907128309414420834518828c2),(2,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step111105 : Forces 14 118 13 [1,4,0,3,0,9,10,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111106 : Forces 14 118 13 [1,4,12,3,0,9,10,11,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step111107 : Forces 14 118 13 [1,4,0,3,12,9,10,11,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step111108 : Forces 14 118 13 [1,4,0,3,0,9,10,11,7,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step111109 : Forces 14 118 13 [1,4,0,3,0,9,10,11,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step64149 : Forces 14 118 12 [1,4,0,3,0,9,10,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step111105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111106⟩, True.intro⟩, step111107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111108⟩, step111109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64150 : Forces 14 118 12 [1,4,0,3,0,9,10,0,7,11,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad431692a520e25061e39482c518828c2),(1,p 0x366ad431692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step64151 : Forces 14 118 12 [1,4,0,3,0,9,10,0,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step33532 : Forces 14 118 11 [1,4,0,3,0,9,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64147⟩, True.intro⟩, step64148⟩, True.intro⟩, True.intro⟩, step64149⟩, True.intro⟩, step64150⟩, step64151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64152 : Forces 14 118 12 [1,4,0,3,0,9,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step64153 : Forces 14 118 12 [1,4,11,3,0,9,0,10,7,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0xdae529229482641cc3462902946)] ?_
  decide +kernel

theorem step64154 : Forces 14 118 12 [1,4,0,3,11,9,0,10,7,0,0,6,2] [] Required := by
  refine priced 10004 [(234,p 0x36d9aa48b520a92730939449c834618830c2),(78,p 0x36d9aa48b520a92730839439c834618830c2),(547,p 0x36d9aa48b520a92730839439c834518828c2),(79,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step111110 : Forces 14 118 13 [1,4,0,3,0,9,11,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111111 : Forces 14 118 13 [1,4,12,3,0,9,11,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step111112 : Forces 14 118 13 [1,4,0,3,12,9,11,10,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step111113 : Forces 14 118 13 [1,4,0,3,0,9,11,10,7,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435691e39482c518828c2)] ?_
  decide +kernel

theorem step111114 : Forces 14 118 13 [1,4,0,3,0,9,11,10,7,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step64155 : Forces 14 118 12 [1,4,0,3,0,9,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step111110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111111⟩, True.intro⟩, step111112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111113⟩, step111114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64156 : Forces 14 118 12 [1,4,0,3,0,9,0,10,7,11,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step64157 : Forces 14 118 12 [1,4,0,3,0,9,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step33533 : Forces 14 118 11 [1,4,0,3,0,9,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64153⟩, True.intro⟩, step64154⟩, True.intro⟩, step64155⟩, True.intro⟩, True.intro⟩, step64156⟩, step64157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33534 : Forces 14 118 11 [1,4,0,3,0,9,0,0,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d524e61e394834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step64158 : Forces 14 118 12 [1,4,0,3,0,9,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step64159 : Forces 14 118 12 [1,4,11,3,0,9,0,0,7,0,10,6,2] [] Required := by
  refine collision 1 4 10 13 18 ?_
  decide +kernel

theorem step64160 : Forces 14 118 12 [1,4,0,3,11,9,0,0,7,0,10,6,2] [] Required := by
  refine priced 10005 [(312,p 0x1b35492ea92730839441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492e992730839439c834518828c2),(624,p 0x2239ce)] ?_
  decide +kernel

theorem step111115 : Forces 14 118 13 [1,4,0,3,0,9,11,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step111116 : Forces 14 118 13 [1,4,12,3,0,9,11,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step111117 : Forces 14 118 13 [1,4,0,3,12,9,11,0,7,0,10,6,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa4972907128308414420834618830c2),(454,p 0x6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step149655 : Forces 14 118 14 [1,4,0,3,0,9,11,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149656 : Forces 14 118 14 [1,4,13,3,0,9,11,12,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step149657 : Forces 14 118 14 [1,4,0,3,13,9,11,12,7,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step149658 : Forces 14 118 14 [1,4,0,3,0,9,11,12,7,13,10,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step111118 : Forces 14 118 13 [1,4,0,3,0,9,11,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step149655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149656⟩, True.intro⟩, step149657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111119 : Forces 14 118 13 [1,4,0,3,0,9,11,0,7,12,10,6,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step64161 : Forces 14 118 12 [1,4,0,3,0,9,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step111115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111116⟩, True.intro⟩, step111117⟩, True.intro⟩, True.intro⟩, step111118⟩, True.intro⟩, step111119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64162 : Forces 14 118 12 [1,4,0,3,0,9,0,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step64163 : Forces 14 118 12 [1,4,0,3,0,9,0,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step33535 : Forces 14 118 11 [1,4,0,3,0,9,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step64158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64159⟩, True.intro⟩, step64160⟩, True.intro⟩, step64161⟩, step64162⟩, True.intro⟩, step64163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17857 : Forces 14 118 10 [1,4,0,3,0,9,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step33529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33530⟩, True.intro⟩, step33531⟩, True.intro⟩, step33532⟩, step33533⟩, True.intro⟩, step33534⟩, step33535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33536 : Forces 14 118 11 [1,4,0,3,0,0,9,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33537 : Forces 14 118 11 [1,4,10,3,0,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x6db2d492a520e4cf18a40a51852882942),(1,p 0xdae52924c841c79a2948)] ?_
  decide +kernel

theorem step33538 : Forces 14 118 11 [1,4,0,3,10,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0x6db35492e520e4c8314398834518828c2),(172,p 0x6db2d492a4a0e44731439882c518828c2),(345,p 0x16b588420318c)] ?_
  decide +kernel

theorem step64164 : Forces 14 118 12 [1,4,0,3,0,10,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step64165 : Forces 14 118 12 [1,4,11,3,0,10,9,0,7,0,0,6,2] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step64166 : Forces 14 118 12 [1,4,0,3,11,10,9,0,7,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907128309414420834618830c2),(1,p 0x36d9aa4972907128309414420834518828c2),(2,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step111120 : Forces 14 118 13 [1,4,0,3,0,10,9,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111121 : Forces 14 118 13 [1,4,12,3,0,10,9,11,7,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step111122 : Forces 14 118 13 [1,4,0,3,12,10,9,11,7,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step111123 : Forces 14 118 13 [1,4,0,3,0,10,9,11,7,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step111124 : Forces 14 118 13 [1,4,0,3,0,10,9,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step64167 : Forces 14 118 12 [1,4,0,3,0,10,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step111120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111121⟩, True.intro⟩, step111122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111123⟩, step111124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64168 : Forces 14 118 12 [1,4,0,3,0,10,9,0,7,11,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad431692a520e25061e39482c518828c2),(1,p 0x366ad431692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step64169 : Forces 14 118 12 [1,4,0,3,0,10,9,0,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step33539 : Forces 14 118 11 [1,4,0,3,0,10,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64165⟩, True.intro⟩, step64166⟩, True.intro⟩, True.intro⟩, step64167⟩, True.intro⟩, step64168⟩, step64169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64170 : Forces 14 118 12 [1,4,0,3,0,0,9,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step64171 : Forces 14 118 12 [1,4,11,3,0,0,9,10,7,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step64172 : Forces 14 118 12 [1,4,0,3,11,0,9,10,7,0,0,6,2] [] Required := by
  refine priced 4999 [(115,p 0x36d9aa48b520528e4c8314418834518828c2),(230,p 0x36d9aa48b520528e4c8314398834518828c2),(115,p 0x1b6cb52452904c831439882c518828c2),(57,p 0x1b6cb524529044731439882c518828c2)] ?_
  decide +kernel

theorem step111125 : Forces 14 118 13 [1,4,0,3,0,11,9,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111126 : Forces 14 118 13 [1,4,12,3,0,11,9,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step111127 : Forces 14 118 13 [1,4,0,3,12,11,9,10,7,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step111128 : Forces 14 118 13 [1,4,0,3,0,11,9,10,7,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step111129 : Forces 14 118 13 [1,4,0,3,0,11,9,10,7,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step64173 : Forces 14 118 12 [1,4,0,3,0,11,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step111125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111126⟩, True.intro⟩, step111127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111128⟩, step111129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64174 : Forces 14 118 12 [1,4,0,3,0,0,9,10,7,11,0,6,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step64175 : Forces 14 118 12 [1,4,0,3,0,0,9,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step33540 : Forces 14 118 11 [1,4,0,3,0,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64171⟩, True.intro⟩, step64172⟩, step64173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64174⟩, step64175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33541 : Forces 14 118 11 [1,4,0,3,0,0,9,0,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step64176 : Forces 14 118 12 [1,4,0,3,0,0,9,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step64177 : Forces 14 118 12 [1,4,11,3,0,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 1 4 10 13 18 ?_
  decide +kernel

theorem step64178 : Forces 14 118 12 [1,4,0,3,11,0,9,0,7,0,10,6,2] [] Required := by
  refine priced 9998 [(690,p 0x1b35492e520e4c8314398834518828c2),(344,p 0x1b2d492a4a0e4c731439882c518828c2),(345,p 0x8420318c)] ?_
  decide +kernel

theorem step111130 : Forces 14 118 13 [1,4,0,3,0,11,9,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step111131 : Forces 14 118 13 [1,4,12,3,0,11,9,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step111132 : Forces 14 118 13 [1,4,0,3,12,11,9,0,7,0,10,6,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa4972907128308414420834618830c2),(454,p 0x6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step149659 : Forces 14 118 14 [1,4,0,3,0,11,9,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149660 : Forces 14 118 14 [1,4,13,3,0,11,9,12,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step149661 : Forces 14 118 14 [1,4,0,3,13,11,9,12,7,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step149662 : Forces 14 118 14 [1,4,0,3,0,11,9,12,7,13,10,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step111133 : Forces 14 118 13 [1,4,0,3,0,11,9,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step149659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149660⟩, True.intro⟩, step149661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111134 : Forces 14 118 13 [1,4,0,3,0,11,9,0,7,12,10,6,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step64179 : Forces 14 118 12 [1,4,0,3,0,11,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step111130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111131⟩, True.intro⟩, step111132⟩, True.intro⟩, True.intro⟩, step111133⟩, True.intro⟩, step111134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64180 : Forces 14 118 12 [1,4,0,3,0,0,9,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step64181 : Forces 14 118 12 [1,4,0,3,0,0,9,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step33542 : Forces 14 118 11 [1,4,0,3,0,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step64176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64177⟩, True.intro⟩, step64178⟩, step64179⟩, True.intro⟩, step64180⟩, True.intro⟩, step64181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17858 : Forces 14 118 10 [1,4,0,3,0,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step33536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33537⟩, True.intro⟩, step33538⟩, step33539⟩, True.intro⟩, step33540⟩, True.intro⟩, step33541⟩, step33542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33543 : Forces 14 118 11 [1,4,0,3,0,0,0,9,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step33544 : Forces 14 118 11 [1,4,10,3,0,0,0,9,7,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6db294914a41344d18a40a51852882942),(1,p 0xdaa52922948267962948)] ?_
  decide +kernel

theorem step33545 : Forces 14 118 11 [1,4,0,3,10,0,0,9,7,0,0,6,2] [] Required := by
  refine priced 10004 [(244,p 0x6db354918a4154c9314418834618830c2),(488,p 0x6db354916a4154c8314398834518828c2),(244,p 0x6db2d4914a41344731439882c518828c2),(487,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step64182 : Forces 14 118 12 [1,4,0,3,0,10,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step64183 : Forces 14 118 12 [1,4,11,3,0,10,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step64184 : Forces 14 118 12 [1,4,0,3,11,10,0,9,7,0,0,6,2] [] Required := by
  refine priced 10004 [(234,p 0x36d9aa48b520a92730939449c834618830c2),(78,p 0x36d9aa48b520a92730839439c834618830c2),(547,p 0x36d9aa48b520a92730839439c834518828c2),(79,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step111135 : Forces 14 118 13 [1,4,0,3,0,10,11,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111136 : Forces 14 118 13 [1,4,12,3,0,10,11,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step111137 : Forces 14 118 13 [1,4,0,3,12,10,11,9,7,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step111138 : Forces 14 118 13 [1,4,0,3,0,10,11,9,7,12,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad22d682239482c518828c2),(417,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step111139 : Forces 14 118 13 [1,4,0,3,0,10,11,9,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step64185 : Forces 14 118 12 [1,4,0,3,0,10,11,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step111135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111136⟩, True.intro⟩, step111137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111138⟩, step111139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64186 : Forces 14 118 12 [1,4,0,3,0,10,0,9,7,11,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step111140 : Forces 14 118 13 [1,4,0,3,0,10,0,9,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111141 : Forces 14 118 13 [1,4,12,3,0,10,0,9,7,0,11,6,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step111142 : Forces 14 118 13 [1,4,0,3,12,10,0,9,7,0,11,6,2] [] Required := by
  refine priced 25 [(1,p 0xd9aa48d520a92730939449c83c618830c2),(1,p 0xd9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step149663 : Forces 14 118 14 [1,4,0,3,0,10,12,9,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149664 : Forces 14 118 14 [1,4,13,3,0,10,12,9,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step149665 : Forces 14 118 14 [1,4,0,3,13,10,12,9,7,0,11,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step149666 : Forces 14 118 14 [1,4,0,3,0,10,12,9,7,13,11,6,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step111143 : Forces 14 118 13 [1,4,0,3,0,10,12,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step149663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149664⟩, True.intro⟩, step149665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111144 : Forces 14 118 13 [1,4,0,3,0,10,0,9,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step64187 : Forces 14 118 12 [1,4,0,3,0,10,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step111140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111141⟩, True.intro⟩, step111142⟩, True.intro⟩, step111143⟩, True.intro⟩, True.intro⟩, step111144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33546 : Forces 14 118 11 [1,4,0,3,0,10,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64183⟩, True.intro⟩, step64184⟩, True.intro⟩, step64185⟩, True.intro⟩, True.intro⟩, step64186⟩, step64187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64188 : Forces 14 118 12 [1,4,0,3,0,0,10,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step64189 : Forces 14 118 12 [1,4,11,3,0,0,10,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step64190 : Forces 14 118 12 [1,4,0,3,11,0,10,9,7,0,0,6,2] [] Required := by
  refine priced 4999 [(115,p 0x36d9aa48b520528e4c8314418834518828c2),(230,p 0x36d9aa48b520528e4c8314398834518828c2),(115,p 0x1b6cb52452904c831439882c518828c2),(57,p 0x1b6cb524529044731439882c518828c2)] ?_
  decide +kernel

theorem step111145 : Forces 14 118 13 [1,4,0,3,0,11,10,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111146 : Forces 14 118 13 [1,4,12,3,0,11,10,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step111147 : Forces 14 118 13 [1,4,0,3,12,11,10,9,7,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step111148 : Forces 14 118 13 [1,4,0,3,0,11,10,9,7,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149667 : Forces 14 118 14 [1,4,0,3,0,11,10,9,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149668 : Forces 14 118 14 [1,4,13,3,0,11,10,9,7,0,12,6,2] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step149669 : Forces 14 118 14 [1,4,0,3,13,11,10,9,7,0,12,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step149670 : Forces 14 118 14 [1,4,0,3,0,11,10,9,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step111149 : Forces 14 118 13 [1,4,0,3,0,11,10,9,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step149667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149668⟩, True.intro⟩, step149669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64191 : Forces 14 118 12 [1,4,0,3,0,11,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step111145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111146⟩, True.intro⟩, step111147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111148⟩, step111149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64192 : Forces 14 118 12 [1,4,0,3,0,0,10,9,7,11,0,6,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step64193 : Forces 14 118 12 [1,4,0,3,0,0,10,9,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step33547 : Forces 14 118 11 [1,4,0,3,0,0,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64189⟩, True.intro⟩, step64190⟩, step64191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64192⟩, step64193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33548 : Forces 14 118 11 [1,4,0,3,0,0,0,9,7,10,0,6,2] [] Required := by
  refine priced 9998 [(795,p 0x6cd5a86ad22d682a9a2394834518828c2),(228,p 0x366ad42d692689a314824418820c2),(113,p 0x1b2d6a2689a294824418820c2),(341,p 0x1e318c)] ?_
  decide +kernel

theorem step33549 : Forces 14 118 11 [1,4,0,3,0,0,0,9,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step17859 : Forces 14 118 10 [1,4,0,3,0,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step33543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33544⟩, True.intro⟩, step33545⟩, step33546⟩, step33547⟩, True.intro⟩, True.intro⟩, step33548⟩, step33549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17860 : Forces 14 118 10 [1,4,0,3,0,0,0,0,7,9,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4baaaa2394834518828c2),(527,p 0xd9ab50d5a4aaa99e31482c518828c2)] ?_
  decide +kernel

theorem step33550 : Forces 14 118 11 [1,4,0,3,0,0,0,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step33551 : Forces 14 118 11 [1,4,10,3,0,0,0,0,7,0,9,6,2] [] Required := by
  refine collision 1 4 10 13 17 ?_
  decide +kernel

theorem step33552 : Forces 14 118 11 [1,4,0,3,10,0,0,0,7,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9255344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step64194 : Forces 14 118 12 [1,4,0,3,0,10,0,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step64195 : Forces 14 118 12 [1,4,11,3,0,10,0,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step64196 : Forces 14 118 12 [1,4,0,3,11,10,0,0,7,0,9,6,2] [] Required := by
  refine priced 10005 [(312,p 0x1b35492ea92730839441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492e992730839439c834518828c2),(624,p 0x2239ce)] ?_
  decide +kernel

theorem step64197 : Forces 14 118 12 [1,4,0,3,0,10,11,0,7,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2)] ?_
  decide +kernel

theorem step111150 : Forces 14 118 13 [1,4,0,3,0,10,0,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111151 : Forces 14 118 13 [1,4,12,3,0,10,0,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111152 : Forces 14 118 13 [1,4,0,3,12,10,0,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149671 : Forces 14 118 14 [1,4,0,3,0,10,12,11,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149672 : Forces 14 118 14 [1,4,13,3,0,10,12,11,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step149673 : Forces 14 118 14 [1,4,0,3,13,10,12,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step149674 : Forces 14 118 14 [1,4,0,3,0,10,12,11,7,13,9,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step111153 : Forces 14 118 13 [1,4,0,3,0,10,12,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step149671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149672⟩, True.intro⟩, step149673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111154 : Forces 14 118 13 [1,4,0,3,0,10,0,11,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step64198 : Forces 14 118 12 [1,4,0,3,0,10,0,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step111150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111151⟩, True.intro⟩, step111152⟩, True.intro⟩, step111153⟩, True.intro⟩, True.intro⟩, step111154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64199 : Forces 14 118 12 [1,4,0,3,0,10,0,0,7,11,9,6,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step33553 : Forces 14 118 11 [1,4,0,3,0,10,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step64194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64195⟩, True.intro⟩, step64196⟩, True.intro⟩, step64197⟩, step64198⟩, True.intro⟩, step64199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64200 : Forces 14 118 12 [1,4,0,3,0,0,10,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step64201 : Forces 14 118 12 [1,4,11,3,0,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step64202 : Forces 14 118 12 [1,4,0,3,11,0,10,0,7,0,9,6,2] [] Required := by
  refine priced 9998 [(690,p 0x1b35492e520e4c8314398834518828c2),(344,p 0x1b2d492a4a0e4c731439882c518828c2),(345,p 0x8420318c)] ?_
  decide +kernel

theorem step64203 : Forces 14 118 12 [1,4,0,3,0,11,10,0,7,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2)] ?_
  decide +kernel

theorem step111155 : Forces 14 118 13 [1,4,0,3,0,0,10,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step111156 : Forces 14 118 13 [1,4,12,3,0,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111157 : Forces 14 118 13 [1,4,0,3,12,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149675 : Forces 14 118 14 [1,4,0,3,0,12,10,11,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149676 : Forces 14 118 14 [1,4,13,3,0,12,10,11,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step149677 : Forces 14 118 14 [1,4,0,3,13,12,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step149678 : Forces 14 118 14 [1,4,0,3,0,12,10,11,7,13,9,6,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step111158 : Forces 14 118 13 [1,4,0,3,0,12,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step149675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149676⟩, True.intro⟩, step149677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111159 : Forces 14 118 13 [1,4,0,3,0,0,10,11,7,12,9,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step64204 : Forces 14 118 12 [1,4,0,3,0,0,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step111155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111156⟩, True.intro⟩, step111157⟩, step111158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64205 : Forces 14 118 12 [1,4,0,3,0,0,10,0,7,11,9,6,2] [] Required := by
  refine priced 10001 [(417,p 0x64a41c9a2414834518828c2),(416,p 0x54941c99e39482c418820c2),(417,p 0x4c941c89a31482c418820c2)] ?_
  decide +kernel

theorem step33554 : Forces 14 118 11 [1,4,0,3,0,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step64200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64201⟩, True.intro⟩, step64202⟩, step64203⟩, True.intro⟩, step64204⟩, True.intro⟩, step64205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33555 : Forces 14 118 11 [1,4,0,3,0,0,0,10,7,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step33556 : Forces 14 118 11 [1,4,0,3,0,0,0,0,7,10,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step17861 : Forces 14 118 10 [1,4,0,3,0,0,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step33550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33551⟩, True.intro⟩, step33552⟩, step33553⟩, step33554⟩, step33555⟩, True.intro⟩, step33556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8675 : Forces 14 118 9 [1,4,0,3,0,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step17854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17855⟩, True.intro⟩, step17856⟩, step17857⟩, step17858⟩, step17859⟩, True.intro⟩, step17860⟩, step17861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3582 : Forces 14 118 8 [1,4,0,3,0,0,0,0,7,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step8675
  decide +kernel

theorem step3583 : Forces 14 118 8 [1,4,0,3,0,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa9a2394834518828c2),(1,p 0x1b356a2aaa689e314824418820c2)] ?_
  decide +kernel

theorem step17862 : Forces 14 118 10 [1,4,0,3,0,0,0,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa9a2394834518828c2),(2,p 0xdaaaa689e314824418820c2),(2,p 0x2a9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step17863 : Forces 14 118 10 [1,4,9,3,0,0,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step17864 : Forces 14 118 10 [1,4,0,3,9,0,0,0,0,0,7,6,2] [] Required := by
  refine priced 20 [(1,p 0x6db5d344831439882c518828c2),(1,p 0x6d955344731431882c518828c2),(2,p 0x55344f34631418c6),(2,p 0x2689e318c),(2,p 0x2239ce)] ?_
  decide +kernel

end Pure14L118
