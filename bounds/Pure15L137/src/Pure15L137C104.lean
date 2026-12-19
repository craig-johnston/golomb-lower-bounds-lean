import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4954 : Forces 15 137 11 [1,3,9,0,0,6,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step4955 : Forces 15 137 11 [1,3,9,10,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3abaea9294111ce61a2948)] ?_
  decide +kernel

theorem step4956 : Forces 15 137 11 [1,3,9,0,10,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(465,p 0x1d75d64b4a0a92730939468c41862083102),(465,p 0x1d7595ca4a0990730839468a41852082902),(233,p 0xeaeaaa4a504473982108),(1395,p 0x6575494a439ce)] ?_
  decide +kernel

theorem step4957 : Forces 15 137 11 [1,3,9,0,0,6,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x195d52529162108)] ?_
  decide +kernel

theorem step11051 : Forces 15 137 12 [1,3,9,0,0,6,0,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e62278c41852082902),(2,p 0x1d7572d4914a41320e61e68841842082102),(2,p 0xeaea94a4911ce61a2108)] ?_
  decide +kernel

theorem step11052 : Forces 15 137 12 [1,3,9,11,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0xebac96a48b520992730f18a40c51862883142),(2106,p 0x3abaa5292447398314a),(2105,p 0x2e5294)] ?_
  decide +kernel

theorem step11053 : Forces 15 137 12 [1,3,9,0,11,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xebae98a48b520a92730939478c41862083102),(370,p 0x3ab94a50739c2108),(1482,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step11054 : Forces 15 137 12 [1,3,9,0,0,6,11,8,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x3aeae5a9229481e68841842082102),(476,p 0x1d5d529491a2108),(952,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step36139 : Forces 15 137 15 [1,3,9,0,0,6,0,8,10,11,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step36140 : Forces 15 137 15 [1,3,9,14,0,6,0,8,10,11,0,0,5,2] [] Required := by
  refine priced 10000 [(1429,p 0x3ac96b51120e61a2948),(1428,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step36141 : Forces 15 137 15 [1,3,9,0,14,6,0,8,10,11,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a18b48b5a0a94730939478c41862083102),(666,p 0x3a5ad63c73982108),(667,p 0xd96b58739c2108)] ?_
  decide +kernel

theorem step36142 : Forces 15 137 15 [1,3,9,0,0,6,14,8,10,11,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x7572d6a1a58841842082102),(1428,p 0x1d2d6b1a2108),(1429,p 0x192d6b1a2108)] ?_
  decide +kernel

theorem step38891 : Forces 15 137 16 [1,3,9,0,0,6,0,8,10,11,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c49524e62278c41852082902),(2,p 0xe9cc59320e61e68841842082102),(2,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step38892 : Forces 15 137 16 [1,3,9,15,0,6,0,8,10,11,14,0,5,2] [] Required := by
  refine priced 10000 [(1429,p 0xe98c59120e61a2948),(1428,p 0x1cc6111ce61a2948)] ?_
  decide +kernel

theorem step38893 : Forces 15 137 16 [1,3,9,0,15,6,0,8,10,11,14,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step38894 : Forces 15 137 16 [1,3,9,0,0,6,15,8,10,11,14,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step38895 : Forces 15 137 16 [1,3,9,0,0,6,0,8,10,11,14,15,5,2] [] Required := by
  refine collision 7 10 10 12 29 ?_
  decide +kernel

theorem step36143 : Forces 15 137 15 [1,3,9,0,0,6,0,8,10,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step38891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38892⟩, step38893⟩, True.intro⟩, step38894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36144 : Forces 15 137 15 [1,3,9,0,0,6,0,8,10,11,0,14,5,2] [] Required := by
  refine collision 8 10 11 14 21 ?_
  decide +kernel

theorem step30486 : Forces 15 137 14 [1,3,9,0,0,6,0,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step36139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36140⟩, step36141⟩, True.intro⟩, step36142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36143⟩, step36144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20656 : Forces 15 137 13 [1,3,9,0,0,6,0,8,10,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step30486
  decide +kernel

theorem step11055 : Forces 15 137 12 [1,3,9,0,0,6,0,8,10,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20656
  decide +kernel

theorem step36145 : Forces 15 137 15 [1,3,9,0,0,6,0,8,10,0,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step36146 : Forces 15 137 15 [1,3,9,14,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10000 [(132,p 0x74e62ce98a48b520a9273111ca40c51862883142),(65,p 0x74e62ce98a48b520992731118a40c51862883142),(132,p 0x74e62cc96a48b520992731118a40c51862883142),(1184,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step38896 : Forces 15 137 16 [1,3,9,0,14,6,0,8,10,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step38897 : Forces 15 137 16 [1,3,9,15,14,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38898 : Forces 15 137 16 [1,3,9,0,14,6,15,8,10,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x74e62cb96a48a52068841842082102)] ?_
  decide +kernel

theorem step40710 : Forces 15 137 17 [1,3,9,0,14,6,0,8,10,15,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40711 : Forces 15 137 17 [1,3,9,16,14,6,0,8,10,15,11,0,5,2] [] Required := by
  refine collision 3 6 8 11 36 ?_
  decide +kernel

theorem step40712 : Forces 15 137 17 [1,3,9,0,14,6,16,8,10,15,11,0,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step42147 : Forces 15 137 18 [1,3,9,0,14,6,0,8,10,15,11,16,5,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step42148 : Forces 15 137 18 [1,3,9,17,14,6,0,8,10,15,11,16,5,2] [] Required := by
  refine collision 1 6 9 14 49 ?_
  decide +kernel

theorem step42149 : Forces 15 137 18 [1,3,9,0,14,6,17,8,10,15,11,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step40713 : Forces 15 137 17 [1,3,9,0,14,6,0,8,10,15,11,16,5,2] [] Required := by
  refine splitGap ?_ step42147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42148⟩, True.intro⟩, True.intro⟩, step42149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38899 : Forces 15 137 16 [1,3,9,0,14,6,0,8,10,15,11,0,5,2] [] Required := by
  refine splitGap ?_ step40710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40711⟩, True.intro⟩, True.intro⟩, step40712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38900 : Forces 15 137 16 [1,3,9,0,14,6,0,8,10,0,11,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step36147 : Forces 15 137 15 [1,3,9,0,14,6,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step38896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38897⟩, True.intro⟩, True.intro⟩, step38898⟩, True.intro⟩, True.intro⟩, step38899⟩, True.intro⟩, step38900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36148 : Forces 15 137 15 [1,3,9,0,0,6,14,8,10,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b2e5a9229481e68841842082102)] ?_
  decide +kernel

theorem step38901 : Forces 15 137 16 [1,3,9,0,0,6,0,8,10,14,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c49524e62278c41852082902),(2,p 0xe9cc59320e61e68841842082102),(2,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step38902 : Forces 15 137 16 [1,3,9,15,0,6,0,8,10,14,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step40714 : Forces 15 137 17 [1,3,9,0,15,6,0,8,10,14,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40715 : Forces 15 137 17 [1,3,9,16,15,6,0,8,10,14,11,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step40716 : Forces 15 137 17 [1,3,9,0,15,6,16,8,10,14,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step40717 : Forces 15 137 17 [1,3,9,0,15,6,0,8,10,14,11,16,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step38903 : Forces 15 137 16 [1,3,9,0,15,6,0,8,10,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step40714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40715⟩, True.intro⟩, True.intro⟩, step40716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38904 : Forces 15 137 16 [1,3,9,0,0,6,15,8,10,14,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b1e68841842082102)] ?_
  decide +kernel

theorem step38905 : Forces 15 137 16 [1,3,9,0,0,6,0,8,10,14,11,15,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x1320e61a58841842082102),(1666,p 0x1ce7162108)] ?_
  decide +kernel

theorem step36149 : Forces 15 137 15 [1,3,9,0,0,6,0,8,10,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step38901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38902⟩, step38903⟩, True.intro⟩, step38904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36150 : Forces 15 137 15 [1,3,9,0,0,6,0,8,10,0,11,14,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x172d4914a41320e61a58841842082102),(2857,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step30487 : Forces 15 137 14 [1,3,9,0,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step36145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36146⟩, step36147⟩, True.intro⟩, step36148⟩, True.intro⟩, True.intro⟩, step36149⟩, True.intro⟩, step36150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20657 : Forces 15 137 13 [1,3,9,0,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step30487
  decide +kernel

theorem step11056 : Forces 15 137 12 [1,3,9,0,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20657
  decide +kernel

theorem step11057 : Forces 15 137 12 [1,3,9,0,0,6,0,8,10,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4958 : Forces 15 137 11 [1,3,9,0,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11052⟩, step11053⟩, True.intro⟩, step11054⟩, True.intro⟩, True.intro⟩, step11055⟩, step11056⟩, step11057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11058 : Forces 15 137 12 [1,3,9,0,0,6,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step11059 : Forces 15 137 12 [1,3,9,11,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1d64b5a8a92941120e61a3148)] ?_
  decide +kernel

theorem step11060 : Forces 15 137 12 [1,3,9,0,11,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xeba72d464b4a0a92730939478c41862083102),(769,p 0xd96b5894a439ce),(770,p 0xc96b5894a439ce)] ?_
  decide +kernel

theorem step11061 : Forces 15 137 12 [1,3,9,0,0,6,11,8,0,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62529162108)] ?_
  decide +kernel

theorem step36151 : Forces 15 137 15 [1,3,9,0,0,6,0,8,11,10,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step36152 : Forces 15 137 15 [1,3,9,14,0,6,0,8,11,10,0,0,5,2] [] Required := by
  refine priced 10000 [(1429,p 0x3ac96b51120e61a2948),(1428,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step36153 : Forces 15 137 15 [1,3,9,0,14,6,0,8,11,10,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x75d396a18b48b5a0a94730839468c41862083102),(2,p 0x3ab96b5111ce6122106)] ?_
  decide +kernel

theorem step36154 : Forces 15 137 15 [1,3,9,0,0,6,14,8,11,10,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x7572d6a1a58841842082102),(1428,p 0x1d2d6b1a2108),(1429,p 0x192d6b1a2108)] ?_
  decide +kernel

theorem step38906 : Forces 15 137 16 [1,3,9,0,0,6,0,8,11,10,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c49524e62278c41852082902),(2,p 0xe9cc59320e61e68841842082102),(2,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step38907 : Forces 15 137 16 [1,3,9,15,0,6,0,8,11,10,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step38908 : Forces 15 137 16 [1,3,9,0,15,6,0,8,11,10,14,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step38909 : Forces 15 137 16 [1,3,9,0,0,6,15,8,11,10,14,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step38910 : Forces 15 137 16 [1,3,9,0,0,6,0,8,11,10,14,15,5,2] [] Required := by
  refine collision 7 10 10 12 29 ?_
  decide +kernel

theorem step36155 : Forces 15 137 15 [1,3,9,0,0,6,0,8,11,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step38906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38907⟩, step38908⟩, True.intro⟩, step38909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36156 : Forces 15 137 15 [1,3,9,0,0,6,0,8,11,10,0,14,5,2] [] Required := by
  refine collision 8 10 11 14 21 ?_
  decide +kernel

theorem step30488 : Forces 15 137 14 [1,3,9,0,0,6,0,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step36151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36152⟩, step36153⟩, True.intro⟩, step36154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36155⟩, step36156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20658 : Forces 15 137 13 [1,3,9,0,0,6,0,8,11,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step30488
  decide +kernel

theorem step11062 : Forces 15 137 12 [1,3,9,0,0,6,0,8,11,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20658
  decide +kernel

theorem step36157 : Forces 15 137 15 [1,3,9,0,0,6,0,8,0,10,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step36158 : Forces 15 137 15 [1,3,9,14,0,6,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x74e62c731464b4a0a92731118a40c51862883142),(715,p 0x1d318b2a4a50447398314a)] ?_
  decide +kernel

theorem step38911 : Forces 15 137 16 [1,3,9,0,14,6,0,8,0,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step38912 : Forces 15 137 16 [1,3,9,15,14,6,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step38913 : Forces 15 137 16 [1,3,9,0,14,6,15,8,0,10,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step40718 : Forces 15 137 17 [1,3,9,0,14,6,0,8,15,10,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40719 : Forces 15 137 17 [1,3,9,16,14,6,0,8,15,10,11,0,5,2] [] Required := by
  refine collision 3 6 8 11 36 ?_
  decide +kernel

theorem step40720 : Forces 15 137 17 [1,3,9,0,14,6,16,8,15,10,11,0,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step40721 : Forces 15 137 17 [1,3,9,0,14,6,0,8,15,10,11,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38914 : Forces 15 137 16 [1,3,9,0,14,6,0,8,15,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step40718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40719⟩, True.intro⟩, True.intro⟩, step40720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38915 : Forces 15 137 16 [1,3,9,0,14,6,0,8,0,10,11,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step36159 : Forces 15 137 15 [1,3,9,0,14,6,0,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step38911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38912⟩, True.intro⟩, True.intro⟩, step38913⟩, True.intro⟩, step38914⟩, True.intro⟩, True.intro⟩, step38915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38916 : Forces 15 137 16 [1,3,9,0,0,6,14,8,0,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step38917 : Forces 15 137 16 [1,3,9,15,0,6,14,8,0,10,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step38918 : Forces 15 137 16 [1,3,9,0,15,6,14,8,0,10,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step40722 : Forces 15 137 17 [1,3,9,0,0,6,14,8,15,10,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e62c731431892278c41852082902),(2,p 0x1d398b1e68841842082102),(2,p 0x398c1a2108)] ?_
  decide +kernel

theorem step40723 : Forces 15 137 17 [1,3,9,16,0,6,14,8,15,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step40724 : Forces 15 137 17 [1,3,9,0,16,6,14,8,15,10,11,0,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step40725 : Forces 15 137 17 [1,3,9,0,0,6,14,8,15,10,11,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38919 : Forces 15 137 16 [1,3,9,0,0,6,14,8,15,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step40722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40723⟩, step40724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38920 : Forces 15 137 16 [1,3,9,0,0,6,14,8,0,10,11,15,5,2] [] Required := by
  refine collision 6 8 11 14 22 ?_
  decide +kernel

theorem step36160 : Forces 15 137 15 [1,3,9,0,0,6,14,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step38916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38917⟩, step38918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38919⟩, True.intro⟩, True.intro⟩, step38920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38921 : Forces 15 137 16 [1,3,9,0,0,6,0,8,14,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c49524e62278c41852082902),(2,p 0xe9cc59320e61e68841842082102),(2,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step38922 : Forces 15 137 16 [1,3,9,15,0,6,0,8,14,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step38923 : Forces 15 137 16 [1,3,9,0,15,6,0,8,14,10,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step38924 : Forces 15 137 16 [1,3,9,0,0,6,15,8,14,10,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step38925 : Forces 15 137 16 [1,3,9,0,0,6,0,8,14,10,11,15,5,2] [] Required := by
  refine collision 7 9 11 14 22 ?_
  decide +kernel

theorem step36161 : Forces 15 137 15 [1,3,9,0,0,6,0,8,14,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step38921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38922⟩, step38923⟩, True.intro⟩, step38924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36162 : Forces 15 137 15 [1,3,9,0,0,6,0,8,0,10,11,14,5,2] [] Required := by
  refine collision 9 11 11 14 21 ?_
  decide +kernel

theorem step30489 : Forces 15 137 14 [1,3,9,0,0,6,0,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step36157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36158⟩, step36159⟩, True.intro⟩, step36160⟩, True.intro⟩, step36161⟩, True.intro⟩, True.intro⟩, step36162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20659 : Forces 15 137 13 [1,3,9,0,0,6,0,8,0,10,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step30489
  decide +kernel

theorem step11063 : Forces 15 137 12 [1,3,9,0,0,6,0,8,0,10,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20659
  decide +kernel

theorem step11064 : Forces 15 137 12 [1,3,9,0,0,6,0,8,0,10,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step4959 : Forces 15 137 11 [1,3,9,0,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step11058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11059⟩, step11060⟩, True.intro⟩, step11061⟩, True.intro⟩, step11062⟩, True.intro⟩, step11063⟩, step11064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11065 : Forces 15 137 12 [1,3,9,0,0,6,0,8,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step11066 : Forces 15 137 12 [1,3,9,11,0,6,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xe9cc59d5cb4a0992731118a40c51862883142),(4,p 0x1d398b2eb94941320e61e3148),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step11067 : Forces 15 137 12 [1,3,9,0,11,6,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 9997 [(612,p 0xe9cc59d64b4a0a92730939478c41862083102),(204,p 0xe9cc59b5ca4a0992730839468a41852082902),(204,p 0x1d318b2e992940739c2108),(1429,p 0x63185494a439ce)] ?_
  decide +kernel

theorem step11068 : Forces 15 137 12 [1,3,9,0,0,6,11,8,0,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6152529162108)] ?_
  decide +kernel

theorem step36163 : Forces 15 137 15 [1,3,9,0,0,6,0,8,11,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step36164 : Forces 15 137 15 [1,3,9,14,0,6,0,8,11,0,10,0,5,2] [] Required := by
  refine priced 10000 [(132,p 0x74e62ce98a48b520a9273111ca40c51862883142),(65,p 0x74e62ce98a48b520992731118a40c51862883142),(132,p 0x74e62cc96a48b520992731118a40c51862883142),(1184,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step38926 : Forces 15 137 16 [1,3,9,0,14,6,0,8,11,0,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step38927 : Forces 15 137 16 [1,3,9,15,14,6,0,8,11,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step40726 : Forces 15 137 17 [1,3,9,0,14,6,15,8,11,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40727 : Forces 15 137 17 [1,3,9,16,14,6,15,8,11,0,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step40728 : Forces 15 137 17 [1,3,9,0,14,6,15,8,11,16,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step40729 : Forces 15 137 17 [1,3,9,0,14,6,15,8,11,0,10,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step38928 : Forces 15 137 16 [1,3,9,0,14,6,15,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step40726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40728⟩, True.intro⟩, step40729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40730 : Forces 15 137 17 [1,3,9,0,14,6,0,8,11,15,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40731 : Forces 15 137 17 [1,3,9,16,14,6,0,8,11,15,10,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step40732 : Forces 15 137 17 [1,3,9,0,14,6,16,8,11,15,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step40733 : Forces 15 137 17 [1,3,9,0,14,6,0,8,11,15,10,16,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step38929 : Forces 15 137 16 [1,3,9,0,14,6,0,8,11,15,10,0,5,2] [] Required := by
  refine splitGap ?_ step40730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40731⟩, True.intro⟩, True.intro⟩, step40732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38930 : Forces 15 137 16 [1,3,9,0,14,6,0,8,11,0,10,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step36165 : Forces 15 137 15 [1,3,9,0,14,6,0,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step38926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38927⟩, True.intro⟩, True.intro⟩, step38928⟩, True.intro⟩, True.intro⟩, step38929⟩, True.intro⟩, step38930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36166 : Forces 15 137 15 [1,3,9,0,0,6,14,8,11,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b2e5a9229481e68841842082102)] ?_
  decide +kernel

theorem step38931 : Forces 15 137 16 [1,3,9,0,0,6,0,8,11,14,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c49524e62278c41852082902),(2,p 0xe9cc59320e61e68841842082102),(2,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step38932 : Forces 15 137 16 [1,3,9,15,0,6,0,8,11,14,10,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step40734 : Forces 15 137 17 [1,3,9,0,15,6,0,8,11,14,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40735 : Forces 15 137 17 [1,3,9,16,15,6,0,8,11,14,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step40736 : Forces 15 137 17 [1,3,9,0,15,6,16,8,11,14,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step40737 : Forces 15 137 17 [1,3,9,0,15,6,0,8,11,14,10,16,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step38933 : Forces 15 137 16 [1,3,9,0,15,6,0,8,11,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step40734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40735⟩, True.intro⟩, True.intro⟩, step40736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40738 : Forces 15 137 17 [1,3,9,0,0,6,15,8,11,14,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e62c731431892278c41852082902),(2,p 0x1d398b1e68841842082102),(2,p 0x398c1a2108)] ?_
  decide +kernel

theorem step40739 : Forces 15 137 17 [1,3,9,16,0,6,15,8,11,14,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step42150 : Forces 15 137 18 [1,3,9,0,16,6,15,8,11,14,10,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42151 : Forces 15 137 18 [1,3,9,17,16,6,15,8,11,14,10,0,5,2] [] Required := by
  refine collision 3 5 7 10 33 ?_
  decide +kernel

theorem step42152 : Forces 15 137 18 [1,3,9,0,16,6,15,8,11,14,10,17,5,2] [] Required := by
  refine collision 9 11 11 14 24 ?_
  decide +kernel

theorem step40740 : Forces 15 137 17 [1,3,9,0,16,6,15,8,11,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step42150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40741 : Forces 15 137 17 [1,3,9,0,0,6,15,8,11,14,10,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step38934 : Forces 15 137 16 [1,3,9,0,0,6,15,8,11,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step40738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40739⟩, step40740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38935 : Forces 15 137 16 [1,3,9,0,0,6,0,8,11,14,10,15,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step36167 : Forces 15 137 15 [1,3,9,0,0,6,0,8,11,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step38931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38932⟩, step38933⟩, True.intro⟩, step38934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36168 : Forces 15 137 15 [1,3,9,0,0,6,0,8,11,0,10,14,5,2] [] Required := by
  refine collision 7 9 11 13 19 ?_
  decide +kernel

theorem step30490 : Forces 15 137 14 [1,3,9,0,0,6,0,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step36163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36164⟩, step36165⟩, True.intro⟩, step36166⟩, True.intro⟩, True.intro⟩, step36167⟩, True.intro⟩, step36168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20660 : Forces 15 137 13 [1,3,9,0,0,6,0,8,11,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step30490
  decide +kernel

theorem step11069 : Forces 15 137 12 [1,3,9,0,0,6,0,8,11,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20660
  decide +kernel

theorem step36169 : Forces 15 137 15 [1,3,9,0,0,6,0,8,0,11,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step36170 : Forces 15 137 15 [1,3,9,14,0,6,0,8,0,11,10,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x74e62c731464b4a0a92731118a40c51862883142),(715,p 0x1d318b2a4a50447398314a)] ?_
  decide +kernel

theorem step38936 : Forces 15 137 16 [1,3,9,0,14,6,0,8,0,11,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step38937 : Forces 15 137 16 [1,3,9,15,14,6,0,8,0,11,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step38938 : Forces 15 137 16 [1,3,9,0,14,6,15,8,0,11,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step40742 : Forces 15 137 17 [1,3,9,0,14,6,0,8,15,11,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40743 : Forces 15 137 17 [1,3,9,16,14,6,0,8,15,11,10,0,5,2] [] Required := by
  refine collision 3 6 8 11 36 ?_
  decide +kernel

theorem step40744 : Forces 15 137 17 [1,3,9,0,14,6,16,8,15,11,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step40745 : Forces 15 137 17 [1,3,9,0,14,6,0,8,15,11,10,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38939 : Forces 15 137 16 [1,3,9,0,14,6,0,8,15,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step40742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40743⟩, True.intro⟩, True.intro⟩, step40744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38940 : Forces 15 137 16 [1,3,9,0,14,6,0,8,0,11,10,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step36171 : Forces 15 137 15 [1,3,9,0,14,6,0,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step38936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38937⟩, True.intro⟩, True.intro⟩, step38938⟩, True.intro⟩, step38939⟩, True.intro⟩, True.intro⟩, step38940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38941 : Forces 15 137 16 [1,3,9,0,0,6,14,8,0,11,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step38942 : Forces 15 137 16 [1,3,9,15,0,6,14,8,0,11,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step38943 : Forces 15 137 16 [1,3,9,0,15,6,14,8,0,11,10,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step40746 : Forces 15 137 17 [1,3,9,0,0,6,14,8,15,11,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e62c731431892278c41852082902),(2,p 0x1d398b1e68841842082102),(2,p 0x398c1a2108)] ?_
  decide +kernel

theorem step40747 : Forces 15 137 17 [1,3,9,16,0,6,14,8,15,11,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step40748 : Forces 15 137 17 [1,3,9,0,16,6,14,8,15,11,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step40749 : Forces 15 137 17 [1,3,9,0,0,6,14,8,15,11,10,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38944 : Forces 15 137 16 [1,3,9,0,0,6,14,8,15,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step40746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40747⟩, step40748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38945 : Forces 15 137 16 [1,3,9,0,0,6,14,8,0,11,10,15,5,2] [] Required := by
  refine collision 6 8 11 14 22 ?_
  decide +kernel

theorem step36172 : Forces 15 137 15 [1,3,9,0,0,6,14,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step38941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38942⟩, step38943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38944⟩, True.intro⟩, True.intro⟩, step38945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38946 : Forces 15 137 16 [1,3,9,0,0,6,0,8,14,11,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c49524e62278c41852082902),(2,p 0xe9cc59320e61e68841842082102),(2,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step38947 : Forces 15 137 16 [1,3,9,15,0,6,0,8,14,11,10,0,5,2] [] Required := by
  refine priced 42 [(3,p 0x1d398b1cc50c624a92731118a40c51862883142),(2,p 0xe9cc59120e61a2948)] ?_
  decide +kernel

theorem step38948 : Forces 15 137 16 [1,3,9,0,15,6,0,8,14,11,10,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step38949 : Forces 15 137 16 [1,3,9,0,0,6,15,8,14,11,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step38950 : Forces 15 137 16 [1,3,9,0,0,6,0,8,14,11,10,15,5,2] [] Required := by
  refine collision 7 9 11 14 22 ?_
  decide +kernel

theorem step36173 : Forces 15 137 15 [1,3,9,0,0,6,0,8,14,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step38946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38947⟩, step38948⟩, True.intro⟩, step38949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36174 : Forces 15 137 15 [1,3,9,0,0,6,0,8,0,11,10,14,5,2] [] Required := by
  refine collision 9 11 11 14 21 ?_
  decide +kernel

theorem step30491 : Forces 15 137 14 [1,3,9,0,0,6,0,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step36169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36170⟩, step36171⟩, True.intro⟩, step36172⟩, True.intro⟩, step36173⟩, True.intro⟩, True.intro⟩, step36174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20661 : Forces 15 137 13 [1,3,9,0,0,6,0,8,0,11,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step30491
  decide +kernel

theorem step11070 : Forces 15 137 12 [1,3,9,0,0,6,0,8,0,11,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20661
  decide +kernel

theorem step11071 : Forces 15 137 12 [1,3,9,0,0,6,0,8,0,0,10,11,5,2] [] Required := by
  refine priced 10000 [(294,p 0x36b94941120e61e68841842082102),(588,p 0x32a92941120e61e68841842082102),(294,p 0x32a92941120e61a68841842082102),(1471,p 0x2aa9294111ce61a2108),(1471,p 0x152529162108)] ?_
  decide +kernel

theorem step4960 : Forces 15 137 11 [1,3,9,0,0,6,0,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step11065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11066⟩, step11067⟩, True.intro⟩, step11068⟩, True.intro⟩, step11069⟩, step11070⟩, True.intro⟩, step11071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4961 : Forces 15 137 11 [1,3,9,0,0,6,0,8,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xbaa4a521ce7162108)] ?_
  decide +kernel

theorem step2329 : Forces 15 137 10 [1,3,9,0,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4955⟩, step4956⟩, True.intro⟩, step4957⟩, True.intro⟩, step4958⟩, step4959⟩, step4960⟩, step4961⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
