import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5066 : Forces 15 137 11 [1,3,0,0,0,6,0,0,8,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa49cc44f34518828c2),(2,p 0x3a73165cb524aa641cc3cd24418820c2),(2,p 0x731854a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11401 : Forces 15 137 12 [1,3,10,0,0,6,0,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step11402 : Forces 15 137 12 [1,3,10,11,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0xe9cc59d31492ea92730f1ca40c51862883142),(909,p 0x1d398b2e5a9255320e61e3148),(454,p 0xa5284210)] ?_
  decide +kernel

theorem step21132 : Forces 15 137 13 [1,3,10,0,11,6,0,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step21133 : Forces 15 137 13 [1,3,10,12,11,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step21134 : Forces 15 137 13 [1,3,10,0,11,6,12,0,8,0,9,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x74e62ce98a497290712830941478c41862083102),(238,p 0x74e62cb94a4932107162106),(1429,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step39005 : Forces 15 137 16 [1,3,10,0,11,6,0,12,8,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39006 : Forces 15 137 16 [1,3,10,15,11,6,0,12,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step40802 : Forces 15 137 17 [1,3,10,0,11,6,15,12,8,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40803 : Forces 15 137 17 [1,3,10,16,11,6,15,12,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step40804 : Forces 15 137 17 [1,3,10,0,11,6,15,12,8,16,9,0,5,2] [] Required := by
  refine collision 5 8 8 11 33 ?_
  decide +kernel

theorem step40805 : Forces 15 137 17 [1,3,10,0,11,6,15,12,8,0,9,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step39007 : Forces 15 137 16 [1,3,10,0,11,6,15,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step40802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40804⟩, True.intro⟩, step40805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39008 : Forces 15 137 16 [1,3,10,0,11,6,0,12,8,15,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e624a94730939478c41862083102),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step39009 : Forces 15 137 16 [1,3,10,0,11,6,0,12,8,0,9,15,5,2] [] Required := by
  refine collision 7 9 11 13 20 ?_
  decide +kernel

theorem step36210 : Forces 15 137 15 [1,3,10,0,11,6,0,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39006⟩, True.intro⟩, True.intro⟩, step39007⟩, True.intro⟩, True.intro⟩, step39008⟩, True.intro⟩, step39009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30680 : Forces 15 137 14 [1,3,10,0,11,6,0,12,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36210
  decide +kernel

theorem step21135 : Forces 15 137 13 [1,3,10,0,11,6,0,12,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30680
  decide +kernel

theorem step21136 : Forces 15 137 13 [1,3,10,0,11,6,0,0,8,12,9,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x74e62c731439892eb94730939478c41862083102),(83,p 0x74e62c731439892ea92730839478c41862083102),(250,p 0xe98c5913c73982108)] ?_
  decide +kernel

theorem step21137 : Forces 15 137 13 [1,3,10,0,11,6,0,0,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step11403 : Forces 15 137 12 [1,3,10,0,11,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step21132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21133⟩, True.intro⟩, True.intro⟩, step21134⟩, step21135⟩, True.intro⟩, step21136⟩, True.intro⟩, step21137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21138 : Forces 15 137 13 [1,3,10,0,0,6,11,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step21139 : Forces 15 137 13 [1,3,10,12,0,6,11,0,8,0,9,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e62ce9ca4972d071483131ca40e51872883942),(209,p 0x1d398b2e5a9254941c420c3c62902946),(833,p 0xe9cc5972d492a4a0e21061e3148),(208,p 0xe9cc5972d49264a0e21061e3148),(834,p 0x5294)] ?_
  decide +kernel

theorem step21140 : Forces 15 137 13 [1,3,10,0,12,6,11,0,8,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step21141 : Forces 15 137 13 [1,3,10,0,0,6,11,12,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9229481e68841842082102),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step21142 : Forces 15 137 13 [1,3,10,0,0,6,11,0,8,12,9,0,5,2] [] Required := by
  refine priced 164 [(3,p 0x74e62c731439892e5a0e2d062678c41862083102),(8,p 0x74e62c731439892e5a0e29062278c41862083102),(4,p 0x3a7316318a2a4a0e21061e58841842082102),(1,p 0x3a631625081a2108)] ?_
  decide +kernel

theorem step21143 : Forces 15 137 13 [1,3,10,0,0,6,11,0,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step11404 : Forces 15 137 12 [1,3,10,0,0,6,11,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step21138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21139⟩, step21140⟩, True.intro⟩, True.intro⟩, step21141⟩, True.intro⟩, step21142⟩, True.intro⟩, step21143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21144 : Forces 15 137 13 [1,3,10,0,0,6,0,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step21145 : Forces 15 137 13 [1,3,10,12,0,6,0,11,8,0,9,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62ce96a48b520a92731118a40c51862883142),(857,p 0xe9cc5972d4914a41320e61e3148),(571,p 0xe98c5972d4914a41120e61a3148)] ?_
  decide +kernel

theorem step39010 : Forces 15 137 16 [1,3,10,0,12,6,0,11,8,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39011 : Forces 15 137 16 [1,3,10,15,12,6,0,11,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step40806 : Forces 15 137 17 [1,3,10,0,12,6,15,11,8,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40807 : Forces 15 137 17 [1,3,10,16,12,6,15,11,8,0,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step40808 : Forces 15 137 17 [1,3,10,0,12,6,15,11,8,16,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step40809 : Forces 15 137 17 [1,3,10,0,12,6,15,11,8,0,9,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step39012 : Forces 15 137 16 [1,3,10,0,12,6,15,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step40806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40808⟩, True.intro⟩, step40809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39013 : Forces 15 137 16 [1,3,10,0,12,6,0,11,8,15,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e624a94730939478c41862083102),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step40810 : Forces 15 137 17 [1,3,10,0,12,6,0,11,8,0,9,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe98a48b520a92730839478c41852082902),(2,p 0xb96a48a520990730739468841842082102),(2,p 0x2a52924473982108)] ?_
  decide +kernel

theorem step40811 : Forces 15 137 17 [1,3,10,16,12,6,0,11,8,0,9,15,5,2] [] Required := by
  refine collision 1 4 10 13 29 ?_
  decide +kernel

theorem step40812 : Forces 15 137 17 [1,3,10,0,12,6,16,11,8,0,9,15,5,2] [] Required := by
  refine collision 5 7 11 14 22 ?_
  decide +kernel

theorem step40813 : Forces 15 137 17 [1,3,10,0,12,6,0,11,8,16,9,15,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step39014 : Forces 15 137 16 [1,3,10,0,12,6,0,11,8,0,9,15,5,2] [] Required := by
  refine splitGap ?_ step40810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40811⟩, True.intro⟩, True.intro⟩, step40812⟩, True.intro⟩, True.intro⟩, step40813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36211 : Forces 15 137 15 [1,3,10,0,12,6,0,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39011⟩, True.intro⟩, True.intro⟩, step39012⟩, True.intro⟩, True.intro⟩, step39013⟩, True.intro⟩, step39014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30681 : Forces 15 137 14 [1,3,10,0,12,6,0,11,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36211
  decide +kernel

theorem step21146 : Forces 15 137 13 [1,3,10,0,12,6,0,11,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30681
  decide +kernel

theorem step21147 : Forces 15 137 13 [1,3,10,0,0,6,12,11,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9229481e68841842082102),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step21148 : Forces 15 137 13 [1,3,10,0,0,6,0,11,8,12,9,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21149 : Forces 15 137 13 [1,3,10,0,0,6,0,11,8,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11405 : Forces 15 137 12 [1,3,10,0,0,6,0,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step21144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21145⟩, step21146⟩, True.intro⟩, step21147⟩, True.intro⟩, True.intro⟩, step21148⟩, True.intro⟩, step21149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11406 : Forces 15 137 12 [1,3,10,0,0,6,0,0,8,11,9,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0xe9cc58e62873125d728e62278c41862083102),(323,p 0x74e62c631455320e61e58841842082102),(322,p 0x44739c294a)] ?_
  decide +kernel

theorem step11407 : Forces 15 137 12 [1,3,10,0,0,6,0,0,8,0,9,11,5,2] [] Required := by
  refine priced 8 [(1,p 0x2e5a9255320e61e68841842082102),(1,p 0x2a529244f1ce61a2108),(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step5067 : Forces 15 137 11 [1,3,10,0,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step11401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11402⟩, step11403⟩, True.intro⟩, step11404⟩, step11405⟩, True.intro⟩, step11406⟩, True.intro⟩, step11407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5068 : Forces 15 137 11 [1,3,0,10,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 10001 [(68,p 0x1d398b3a72926572ce62641483c618830c2),(69,p 0x1d398b3a729265528e62641483c618830c2),(68,p 0x1d398b3a72925d528e626414834618830c2),(69,p 0x1d398b3a72925d528e622394834618830c2),(137,p 0x1d398b3a72925d524e622394834618830c2),(822,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step11408 : Forces 15 137 12 [1,3,0,0,10,6,0,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step21150 : Forces 15 137 13 [1,3,11,0,10,6,0,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step21151 : Forces 15 137 13 [1,3,11,12,10,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step21152 : Forces 15 137 13 [1,3,11,0,10,6,12,0,8,0,9,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x74e62ce98a497290712830941478c41862083102),(238,p 0x74e62cb94a4932107162106),(1429,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step30682 : Forces 15 137 14 [1,3,11,0,10,6,0,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30683 : Forces 15 137 14 [1,3,11,13,10,6,0,12,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step30684 : Forces 15 137 14 [1,3,11,0,10,6,13,12,8,0,9,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cc59d314916a40a51c78c41862083102),(1539,p 0xc6305294),(769,p 0x6318)] ?_
  decide +kernel

theorem step30685 : Forces 15 137 14 [1,3,11,0,10,6,0,12,8,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step30686 : Forces 15 137 14 [1,3,11,0,10,6,0,12,8,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step21153 : Forces 15 137 13 [1,3,11,0,10,6,0,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30683⟩, True.intro⟩, True.intro⟩, step30684⟩, True.intro⟩, True.intro⟩, step30685⟩, True.intro⟩, step30686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21154 : Forces 15 137 13 [1,3,11,0,10,6,0,0,8,12,9,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x74e62c731439892eb94730939478c41862083102),(83,p 0x74e62c731439892ea92730839478c41862083102),(250,p 0xe98c5913c73982108)] ?_
  decide +kernel

theorem step21155 : Forces 15 137 13 [1,3,11,0,10,6,0,0,8,0,9,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x172d492688e730739468841842082102),(1,p 0xb94a4933c73982108),(2,p 0x52944c739c2108)] ?_
  decide +kernel

theorem step11409 : Forces 15 137 12 [1,3,11,0,10,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step21150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21151⟩, True.intro⟩, True.intro⟩, step21152⟩, step21153⟩, True.intro⟩, step21154⟩, True.intro⟩, step21155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11410 : Forces 15 137 12 [1,3,0,11,10,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0xe9cc59d31492ea92730939441c834618830c2),(313,p 0xe9cc59d31492ea92730839439c834518828c2),(312,p 0xe9cc59d31492e992730839439c834518828c2),(313,p 0x318c2239ce)] ?_
  decide +kernel

theorem step21156 : Forces 15 137 13 [1,3,0,0,10,6,11,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step21157 : Forces 15 137 13 [1,3,12,0,10,6,11,0,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step21158 : Forces 15 137 13 [1,3,0,12,10,6,11,0,8,0,9,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x3a731674e524b96838a4184a0a34618830c2),(91,p 0x3a731674c524b9683894184a0a34618830c2),(91,p 0x3a731674c524b948389418420a34518828c2),(363,p 0x3a731674b524b928389418420a2c518828c2),(91,p 0x1d398b2e5a9254941c420c24418820c2),(273,p 0x1d398b2e5a924c941c420c24418820c2),(91,p 0x1d398b2e5a924c941c420c24318818c2)] ?_
  decide +kernel

theorem step21159 : Forces 15 137 13 [1,3,0,0,10,6,11,12,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(351,p 0x3a731674e5245a902d4714a30f34618830c2),(877,p 0xe9cc5972d4914a40d24418820c2),(176,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step21160 : Forces 15 137 13 [1,3,0,0,10,6,11,0,8,12,9,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e62c731439892e5a0e29061482913c618830c2),(625,p 0x74e62c731439892e520e250612828f34518828c2)] ?_
  decide +kernel

theorem step21161 : Forces 15 137 13 [1,3,0,0,10,6,11,0,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step11411 : Forces 15 137 12 [1,3,0,0,10,6,11,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step21156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21157⟩, step21158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21159⟩, True.intro⟩, step21160⟩, True.intro⟩, step21161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21162 : Forces 15 137 13 [1,3,0,0,10,6,0,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step21163 : Forces 15 137 13 [1,3,12,0,10,6,0,11,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step21164 : Forces 15 137 13 [1,3,0,12,10,6,0,11,8,0,9,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step21165 : Forces 15 137 13 [1,3,0,0,10,6,12,11,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(351,p 0x3a731674e5245a902d4714a30f34618830c2),(877,p 0xe9cc5972d4914a40d24418820c2),(176,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step21166 : Forces 15 137 13 [1,3,0,0,10,6,0,11,8,12,9,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step21167 : Forces 15 137 13 [1,3,0,0,10,6,0,11,8,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11412 : Forces 15 137 12 [1,3,0,0,10,6,0,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step21162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21163⟩, step21164⟩, True.intro⟩, True.intro⟩, step21165⟩, True.intro⟩, True.intro⟩, step21166⟩, True.intro⟩, step21167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11413 : Forces 15 137 12 [1,3,0,0,10,6,0,0,8,11,9,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cc58e62873125d524e612728f34618830c2),(370,p 0x398c2688e73091c318818c2)] ?_
  decide +kernel

theorem step11414 : Forces 15 137 12 [1,3,0,0,10,6,0,0,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step5069 : Forces 15 137 11 [1,3,0,0,10,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step11408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11409⟩, step11410⟩, True.intro⟩, True.intro⟩, step11411⟩, step11412⟩, True.intro⟩, step11413⟩, True.intro⟩, step11414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11415 : Forces 15 137 12 [1,3,0,0,0,6,10,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step21168 : Forces 15 137 13 [1,3,11,0,0,6,10,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step21169 : Forces 15 137 13 [1,3,11,12,0,6,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e62ce9ca4972d071483131ca40e51872883942),(209,p 0x1d398b2e5a9254941c420c3c62902946),(833,p 0xe9cc5972d492a4a0e21061e3148),(208,p 0xe9cc5972d49264a0e21061e3148),(834,p 0x5294)] ?_
  decide +kernel

theorem step30687 : Forces 15 137 14 [1,3,11,0,12,6,10,0,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step30688 : Forces 15 137 14 [1,3,11,13,12,6,10,0,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step30689 : Forces 15 137 14 [1,3,11,0,12,6,10,13,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1d398b3a6a922d4816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102),(645,p 0xc6305294)] ?_
  decide +kernel

theorem step30690 : Forces 15 137 14 [1,3,11,0,12,6,10,0,8,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0714830941478c41862083102),(1,p 0x6318)] ?_
  decide +kernel

theorem step30691 : Forces 15 137 14 [1,3,11,0,12,6,10,0,8,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step21170 : Forces 15 137 13 [1,3,11,0,12,6,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30689⟩, True.intro⟩, step30690⟩, True.intro⟩, step30691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21171 : Forces 15 137 13 [1,3,11,0,0,6,10,12,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x63182d4a1a2108)] ?_
  decide +kernel

theorem step21172 : Forces 15 137 13 [1,3,11,0,0,6,10,0,8,12,9,0,5,2] [] Required := by
  refine priced 164 [(3,p 0x74e62c731439892e5a0e2d062678c41862083102),(8,p 0x74e62c731439892e5a0e29062278c41862083102),(4,p 0x3a7316318a2a4a0e21061e58841842082102),(1,p 0x3a631625081a2108)] ?_
  decide +kernel

theorem step21173 : Forces 15 137 13 [1,3,11,0,0,6,10,0,8,0,9,12,5,2] [] Required := by
  refine priced 10001 [(833,p 0x192d492a4a0e21061e68841842082102),(834,p 0xb96a49321071e58841842082102),(833,p 0xa94a49321071a2108)] ?_
  decide +kernel

theorem step11416 : Forces 15 137 12 [1,3,11,0,0,6,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step21168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21169⟩, step21170⟩, True.intro⟩, True.intro⟩, step21171⟩, True.intro⟩, step21172⟩, True.intro⟩, step21173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11417 : Forces 15 137 12 [1,3,0,11,0,6,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step21174 : Forces 15 137 13 [1,3,0,0,11,6,10,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step21175 : Forces 15 137 13 [1,3,12,0,11,6,10,0,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step21176 : Forces 15 137 13 [1,3,0,12,11,6,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x74e62ce9ca497290712830941442083c618830c2)] ?_
  decide +kernel

theorem step21177 : Forces 15 137 13 [1,3,0,0,11,6,10,12,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(351,p 0x3a731674e5245a902d4714a30f34618830c2),(877,p 0xe9cc5972d4914a40d24418820c2),(176,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step21178 : Forces 15 137 13 [1,3,0,0,11,6,10,0,8,12,9,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e62c731439892e5a0e29061482913c618830c2),(625,p 0x74e62c731439892e520e250612828f34518828c2)] ?_
  decide +kernel

theorem step21179 : Forces 15 137 13 [1,3,0,0,11,6,10,0,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step11418 : Forces 15 137 12 [1,3,0,0,11,6,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step21174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21175⟩, step21176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21177⟩, True.intro⟩, step21178⟩, True.intro⟩, step21179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11419 : Forces 15 137 12 [1,3,0,0,0,6,10,11,8,0,9,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step11420 : Forces 15 137 12 [1,3,0,0,0,6,10,0,8,11,9,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11421 : Forces 15 137 12 [1,3,0,0,0,6,10,0,8,0,9,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5070 : Forces 15 137 11 [1,3,0,0,0,6,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step11415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11416⟩, step11417⟩, step11418⟩, True.intro⟩, True.intro⟩, step11419⟩, True.intro⟩, step11420⟩, True.intro⟩, step11421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11422 : Forces 15 137 12 [1,3,0,0,0,6,0,10,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step21180 : Forces 15 137 13 [1,3,11,0,0,6,0,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step21181 : Forces 15 137 13 [1,3,11,12,0,6,0,10,8,0,9,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62ce96a48b520a92731118a40c51862883142),(857,p 0xe9cc5972d4914a41320e61e3148),(571,p 0xe98c5972d4914a41120e61a3148)] ?_
  decide +kernel

theorem step21182 : Forces 15 137 13 [1,3,11,0,12,6,0,10,8,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step21183 : Forces 15 137 13 [1,3,11,0,0,6,12,10,8,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step21184 : Forces 15 137 13 [1,3,11,0,0,6,0,10,8,12,9,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21185 : Forces 15 137 13 [1,3,11,0,0,6,0,10,8,0,9,12,5,2] [] Required := by
  refine priced 5000 [(769,p 0x172d4914a41320e61e68841842082102),(385,p 0x2e52921ce71a2108)] ?_
  decide +kernel

theorem step11423 : Forces 15 137 12 [1,3,11,0,0,6,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step21180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21181⟩, step21182⟩, True.intro⟩, step21183⟩, True.intro⟩, True.intro⟩, step21184⟩, True.intro⟩, step21185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11424 : Forces 15 137 12 [1,3,0,11,0,6,0,10,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39491aa41728e626414834618830c2),(209,p 0xe9cc59d314916a41524e622394834618830c2),(833,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step21186 : Forces 15 137 13 [1,3,0,0,11,6,0,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step30692 : Forces 15 137 14 [1,3,12,0,11,6,0,10,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30693 : Forces 15 137 14 [1,3,12,13,11,6,0,10,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step30694 : Forces 15 137 14 [1,3,12,0,11,6,13,10,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1d398b3a6a922d4816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102),(645,p 0xc6305294)] ?_
  decide +kernel

theorem step30695 : Forces 15 137 14 [1,3,12,0,11,6,0,10,8,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step30696 : Forces 15 137 14 [1,3,12,0,11,6,0,10,8,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step21187 : Forces 15 137 13 [1,3,12,0,11,6,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30693⟩, True.intro⟩, True.intro⟩, step30694⟩, True.intro⟩, True.intro⟩, step30695⟩, True.intro⟩, step30696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21188 : Forces 15 137 13 [1,3,0,12,11,6,0,10,8,0,9,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step21189 : Forces 15 137 13 [1,3,0,0,11,6,12,10,8,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step21190 : Forces 15 137 13 [1,3,0,0,11,6,0,10,8,12,9,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step21191 : Forces 15 137 13 [1,3,0,0,11,6,0,10,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step11425 : Forces 15 137 12 [1,3,0,0,11,6,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step21186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21187⟩, step21188⟩, True.intro⟩, True.intro⟩, step21189⟩, True.intro⟩, True.intro⟩, step21190⟩, True.intro⟩, step21191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11426 : Forces 15 137 12 [1,3,0,0,0,6,11,10,8,0,9,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step11427 : Forces 15 137 12 [1,3,0,0,0,6,0,10,8,11,9,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628731231882e51cc4cf34618830c2),(1,p 0x3a7316318a2649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step11428 : Forces 15 137 12 [1,3,0,0,0,6,0,10,8,0,9,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step5071 : Forces 15 137 11 [1,3,0,0,0,6,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step11422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11423⟩, step11424⟩, step11425⟩, True.intro⟩, step11426⟩, True.intro⟩, True.intro⟩, step11427⟩, True.intro⟩, step11428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5072 : Forces 15 137 11 [1,3,0,0,0,6,0,0,8,10,9,0,5,2] [] Required := by
  refine priced 9997 [(395,p 0x1d398b1cc50e624cae59cc4cf34618830c2),(131,p 0x1d398b1cc50e624baa49cc44f34518828c2),(132,p 0x1d398b1cc50e624baa49cc3cf34518828c2),(131,p 0x1d398b1cc50c624baa49cc3cf34518828c2),(395,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5073 : Forces 15 137 11 [1,3,0,0,0,6,0,0,8,0,9,10,5,2] [] Required := by
  refine priced 10002 [(233,p 0x74e524caa49cc4cf34618830c2),(67,p 0x74e524ba649cc44f34618830c2),(100,p 0x74c524aa649cc44f24418820c2),(767,p 0x5cb524aa641cc3cd24418820c2),(400,p 0x5ca5249a239cc34b1c318818c2),(133,p 0x739c294a)] ?_
  decide +kernel

theorem step2344 : Forces 15 137 10 [1,3,0,0,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step5066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5067⟩, step5068⟩, step5069⟩, True.intro⟩, step5070⟩, step5071⟩, True.intro⟩, step5072⟩, True.intro⟩, step5073⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
