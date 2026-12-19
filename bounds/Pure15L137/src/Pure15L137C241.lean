import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6546 : Forces 15 137 11 [1,3,0,0,9,0,0,0,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa990628f34518828c2),(2,p 0x3a73165cb524aa688e628d24418820c2),(2,p 0x731854a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step15328 : Forces 15 137 12 [1,3,10,0,9,0,0,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d54c831478c41852082902),(2,p 0x1d398b2e5a9255344731468841842082102),(2,p 0x398c2a52924d13c63142108)] ?_
  decide +kernel

theorem step15329 : Forces 15 137 12 [1,3,10,11,9,0,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa99062873103186),(2,p 0x1d398b2e5a925534473143188),(2,p 0x1cc61529492689e318a)] ?_
  decide +kernel

theorem step15330 : Forces 15 137 12 [1,3,10,0,9,11,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cc59d39492ea92730939478c41862083102),(769,p 0x318c2239ce),(770,p 0x2239ce)] ?_
  decide +kernel

theorem step27139 : Forces 15 137 13 [1,3,10,0,9,0,11,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27140 : Forces 15 137 13 [1,3,10,12,9,0,11,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step27141 : Forces 15 137 13 [1,3,10,0,9,12,11,0,8,0,6,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x74e62ce9ca4972d0712830941478c41862083102),(555,p 0x1d398b2e5a924c941c58841842082102),(1111,p 0x4210)] ?_
  decide +kernel

theorem step27142 : Forces 15 137 13 [1,3,10,0,9,0,11,12,8,0,6,0,5,2] [] Required := by
  refine priced 10000 [(444,p 0x74e62ce98a48b520528e4c831468a41852082902),(223,p 0x74e62cc96a48b520528e4c831468a41852082902),(666,p 0x3a73165cb524529044731458a41842082102),(1334,p 0x318c)] ?_
  decide +kernel

theorem step27143 : Forces 15 137 13 [1,3,10,0,9,0,11,0,8,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step27144 : Forces 15 137 13 [1,3,10,0,9,0,11,0,8,0,6,12,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d49264a0e3c731458a41842082102),(1428,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15331 : Forces 15 137 12 [1,3,10,0,9,0,11,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27140⟩, True.intro⟩, step27141⟩, True.intro⟩, step27142⟩, True.intro⟩, step27143⟩, True.intro⟩, step27144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15332 : Forces 15 137 12 [1,3,10,0,9,0,0,11,8,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59d2d4916a4134c831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step15333 : Forces 15 137 12 [1,3,10,0,9,0,0,0,8,11,6,0,5,2] [] Required := by
  refine priced 9999 [(467,p 0xe9cc58e628731265754931478c41862083102),(94,p 0xe9cc58e62873125d54c831478c41852082902),(187,p 0xe9cc58e62863125d54c831478c41852082902),(93,p 0xe9cc58e62863125d344731468a41852082902)] ?_
  decide +kernel

theorem step15334 : Forces 15 137 12 [1,3,10,0,9,0,0,0,8,0,6,11,5,2] [] Required := by
  refine priced 10003 [(37,p 0x3a62925d54c831478c41862083102),(593,p 0x3a62925d54c831478c41852082902),(36,p 0x3a62925d54c831468c41852082902),(13,p 0x365a925d54c831468c41852082902),(73,p 0x2e5a9255344731468a41842082102),(131,p 0x2e5a9255344731468841842082102),(74,p 0x2e5a924d344731458841842082102),(122,p 0x2e52924d13c631448841842082102),(352,p 0x2a52924d13c63142108),(24,p 0xa52899e318c),(148,p 0xa52889e318c)] ?_
  decide +kernel

theorem step6547 : Forces 15 137 11 [1,3,10,0,9,0,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15329⟩, True.intro⟩, step15330⟩, step15331⟩, step15332⟩, True.intro⟩, step15333⟩, True.intro⟩, step15334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6548 : Forces 15 137 11 [1,3,0,10,9,0,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b3662925d34c831439882c518828c2)] ?_
  decide +kernel

theorem step15335 : Forces 15 137 12 [1,3,0,0,9,10,0,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step27145 : Forces 15 137 13 [1,3,11,0,9,10,0,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step27146 : Forces 15 137 13 [1,3,11,12,9,10,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step34533 : Forces 15 137 14 [1,3,11,0,9,10,12,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34534 : Forces 15 137 14 [1,3,11,13,9,10,12,0,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step41938 : Forces 15 137 17 [1,3,11,0,9,10,12,13,8,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41939 : Forces 15 137 17 [1,3,11,16,9,10,12,13,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step41940 : Forces 15 137 17 [1,3,11,0,9,10,12,13,8,16,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step41941 : Forces 15 137 17 [1,3,11,0,9,10,12,13,8,0,6,16,5,2] [] Required := by
  refine collision 7 9 11 13 21 ?_
  decide +kernel

theorem step40200 : Forces 15 137 16 [1,3,11,0,9,10,12,13,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41940⟩, True.intro⟩, step41941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38210 : Forces 15 137 15 [1,3,11,0,9,10,12,13,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40200
  decide +kernel

theorem step34535 : Forces 15 137 14 [1,3,11,0,9,10,12,13,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38210
  decide +kernel

theorem step34536 : Forces 15 137 14 [1,3,11,0,9,10,12,0,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34537 : Forces 15 137 14 [1,3,11,0,9,10,12,0,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step27147 : Forces 15 137 13 [1,3,11,0,9,10,12,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34535⟩, True.intro⟩, step34536⟩, True.intro⟩, step34537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34538 : Forces 15 137 14 [1,3,11,0,9,10,0,12,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34539 : Forces 15 137 14 [1,3,11,13,9,10,0,12,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41942 : Forces 15 137 17 [1,3,11,0,9,10,13,12,8,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41943 : Forces 15 137 17 [1,3,11,16,9,10,13,12,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step41944 : Forces 15 137 17 [1,3,11,0,9,10,13,12,8,16,6,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x1d398b1cc50e62478c41862083102),(323,p 0xe9cc58c62858841842082102)] ?_
  decide +kernel

theorem step41945 : Forces 15 137 17 [1,3,11,0,9,10,13,12,8,0,6,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step40201 : Forces 15 137 16 [1,3,11,0,9,10,13,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41944⟩, True.intro⟩, step41945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38211 : Forces 15 137 15 [1,3,11,0,9,10,13,12,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40201
  decide +kernel

theorem step34540 : Forces 15 137 14 [1,3,11,0,9,10,13,12,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38211
  decide +kernel

theorem step34541 : Forces 15 137 14 [1,3,11,0,9,10,0,12,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34542 : Forces 15 137 14 [1,3,11,0,9,10,0,12,8,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step27148 : Forces 15 137 13 [1,3,11,0,9,10,0,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34539⟩, True.intro⟩, True.intro⟩, step34540⟩, True.intro⟩, True.intro⟩, step34541⟩, True.intro⟩, step34542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27149 : Forces 15 137 13 [1,3,11,0,9,10,0,0,8,12,6,0,5,2] [] Required := by
  refine priced 10000 [(345,p 0x74e62c7314398932b94730939478c41862083102),(172,p 0x74e62c731439892ea92730839478c41852082902),(173,p 0x74e62c731431892ea92730839478c41852082902),(172,p 0x74e62c731431892ea92730839468c41852082902)] ?_
  decide +kernel

theorem step27150 : Forces 15 137 13 [1,3,11,0,9,10,0,0,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15336 : Forces 15 137 12 [1,3,11,0,9,10,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27146⟩, True.intro⟩, True.intro⟩, step27147⟩, step27148⟩, True.intro⟩, step27149⟩, True.intro⟩, step27150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15337 : Forces 15 137 12 [1,3,0,11,9,10,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492ea92730839439c834518828c2),(1,p 0x74e62cb96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step27151 : Forces 15 137 13 [1,3,0,0,9,10,11,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34543 : Forces 15 137 14 [1,3,12,0,9,10,11,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34544 : Forces 15 137 14 [1,3,12,13,9,10,11,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step34545 : Forces 15 137 14 [1,3,12,0,9,10,11,13,8,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34546 : Forces 15 137 14 [1,3,12,0,9,10,11,0,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34547 : Forces 15 137 14 [1,3,12,0,9,10,11,0,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step27152 : Forces 15 137 13 [1,3,12,0,9,10,11,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34545⟩, True.intro⟩, step34546⟩, True.intro⟩, step34547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27153 : Forces 15 137 13 [1,3,0,12,9,10,11,0,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step34548 : Forces 15 137 14 [1,3,0,0,9,10,11,12,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38212 : Forces 15 137 15 [1,3,13,0,9,10,11,12,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38213 : Forces 15 137 15 [1,3,13,14,9,10,11,12,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step38214 : Forces 15 137 15 [1,3,13,0,9,10,11,12,8,14,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step38215 : Forces 15 137 15 [1,3,13,0,9,10,11,12,8,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step34549 : Forces 15 137 14 [1,3,13,0,9,10,11,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38214⟩, True.intro⟩, step38215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34550 : Forces 15 137 14 [1,3,0,13,9,10,11,12,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34551 : Forces 15 137 14 [1,3,0,0,9,10,11,12,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34552 : Forces 15 137 14 [1,3,0,0,9,10,11,12,8,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step27154 : Forces 15 137 13 [1,3,0,0,9,10,11,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34549⟩, step34550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34551⟩, True.intro⟩, step34552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27155 : Forces 15 137 13 [1,3,0,0,9,10,11,0,8,12,6,0,5,2] [] Required := by
  refine priced 40 [(3,p 0x74e62c731439892e5a0e290612828f34618830c2),(1,p 0x1d318b1084091c318818c2)] ?_
  decide +kernel

theorem step27156 : Forces 15 137 13 [1,3,0,0,9,10,11,0,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15338 : Forces 15 137 12 [1,3,0,0,9,10,11,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27152⟩, step27153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27154⟩, True.intro⟩, step27155⟩, True.intro⟩, step27156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15339 : Forces 15 137 12 [1,3,0,0,9,10,0,11,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step15340 : Forces 15 137 12 [1,3,0,0,9,10,0,0,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step15341 : Forces 15 137 12 [1,3,0,0,9,10,0,0,8,0,6,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x1729492688e730b1c318818c2)] ?_
  decide +kernel

theorem step6549 : Forces 15 137 11 [1,3,0,0,9,10,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15336⟩, step15337⟩, True.intro⟩, True.intro⟩, step15338⟩, step15339⟩, True.intro⟩, step15340⟩, True.intro⟩, step15341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15342 : Forces 15 137 12 [1,3,0,0,9,0,10,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27157 : Forces 15 137 13 [1,3,11,0,9,0,10,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27158 : Forces 15 137 13 [1,3,11,12,9,0,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step34553 : Forces 15 137 14 [1,3,11,0,9,12,10,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34554 : Forces 15 137 14 [1,3,11,13,9,12,10,0,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step34555 : Forces 15 137 14 [1,3,11,0,9,12,10,13,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step34556 : Forces 15 137 14 [1,3,11,0,9,12,10,0,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step34557 : Forces 15 137 14 [1,3,11,0,9,12,10,0,8,0,6,13,5,2] [] Required := by
  refine priced 11 [(2,p 0x2e5a924c941c58841842082102),(1,p 0x2a52924c841c2108)] ?_
  decide +kernel

theorem step27159 : Forces 15 137 13 [1,3,11,0,9,12,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34555⟩, True.intro⟩, step34556⟩, True.intro⟩, step34557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34558 : Forces 15 137 14 [1,3,11,0,9,0,10,12,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34559 : Forces 15 137 14 [1,3,11,13,9,0,10,12,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step34560 : Forces 15 137 14 [1,3,11,0,9,13,10,12,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step34561 : Forces 15 137 14 [1,3,11,0,9,0,10,12,8,13,6,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step34562 : Forces 15 137 14 [1,3,11,0,9,0,10,12,8,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step27160 : Forces 15 137 13 [1,3,11,0,9,0,10,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34559⟩, True.intro⟩, step34560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34561⟩, True.intro⟩, step34562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27161 : Forces 15 137 13 [1,3,11,0,9,0,10,0,8,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step27162 : Forces 15 137 13 [1,3,11,0,9,0,10,0,8,0,6,12,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d49264a0e3c731458a41842082102),(1428,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15343 : Forces 15 137 12 [1,3,11,0,9,0,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27158⟩, True.intro⟩, step27159⟩, True.intro⟩, step27160⟩, True.intro⟩, step27161⟩, True.intro⟩, step27162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15344 : Forces 15 137 12 [1,3,0,11,9,0,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e4c8314398834518828c2),(1,p 0xe9cc5972d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step27163 : Forces 15 137 13 [1,3,0,0,9,11,10,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34563 : Forces 15 137 14 [1,3,12,0,9,11,10,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34564 : Forces 15 137 14 [1,3,12,13,9,11,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step34565 : Forces 15 137 14 [1,3,12,0,9,11,10,13,8,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34566 : Forces 15 137 14 [1,3,12,0,9,11,10,0,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step34567 : Forces 15 137 14 [1,3,12,0,9,11,10,0,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27164 : Forces 15 137 13 [1,3,12,0,9,11,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34565⟩, True.intro⟩, step34566⟩, True.intro⟩, step34567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27165 : Forces 15 137 13 [1,3,0,12,9,11,10,0,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step27166 : Forces 15 137 13 [1,3,0,0,9,11,10,12,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step27167 : Forces 15 137 13 [1,3,0,0,9,11,10,0,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step27168 : Forces 15 137 13 [1,3,0,0,9,11,10,0,8,0,6,12,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d39492e520e250612828f34618830c2),(1,p 0x5ca524990838b24318818c2)] ?_
  decide +kernel

theorem step15345 : Forces 15 137 12 [1,3,0,0,9,11,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27164⟩, step27165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27166⟩, True.intro⟩, step27167⟩, True.intro⟩, step27168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27169 : Forces 15 137 13 [1,3,0,0,9,0,10,11,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step34568 : Forces 15 137 14 [1,3,12,0,9,0,10,11,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34569 : Forces 15 137 14 [1,3,12,13,9,0,10,11,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step38216 : Forces 15 137 15 [1,3,12,0,9,13,10,11,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38217 : Forces 15 137 15 [1,3,12,14,9,13,10,11,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step38218 : Forces 15 137 15 [1,3,12,0,9,13,10,11,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step38219 : Forces 15 137 15 [1,3,12,0,9,13,10,11,8,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34570 : Forces 15 137 14 [1,3,12,0,9,13,10,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38218⟩, True.intro⟩, step38219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34571 : Forces 15 137 14 [1,3,12,0,9,0,10,11,8,13,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step34572 : Forces 15 137 14 [1,3,12,0,9,0,10,11,8,0,6,13,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step27170 : Forces 15 137 13 [1,3,12,0,9,0,10,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34569⟩, True.intro⟩, step34570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34571⟩, True.intro⟩, step34572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27171 : Forces 15 137 13 [1,3,0,12,9,0,10,11,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step27172 : Forces 15 137 13 [1,3,0,0,9,12,10,11,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step27173 : Forces 15 137 13 [1,3,0,0,9,0,10,11,8,12,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624990628f34518828c2),(2,p 0x74e62c88e628d24418820c2),(2,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step27174 : Forces 15 137 13 [1,3,0,0,9,0,10,11,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step15346 : Forces 15 137 12 [1,3,0,0,9,0,10,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27170⟩, step27171⟩, True.intro⟩, step27172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27173⟩, True.intro⟩, step27174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15347 : Forces 15 137 12 [1,3,0,0,9,0,10,0,8,11,6,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(2,p 0xe9cc58e62863125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step15348 : Forces 15 137 12 [1,3,0,0,9,0,10,0,8,0,6,11,5,2] [] Required := by
  refine priced 10003 [(217,p 0x3a62925ca41c990628f34518828c2),(435,p 0x3a629254941c990628f2c518828c2),(218,p 0x3a5a9254941c88e628d2c518828c2),(652,p 0x2e52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step6550 : Forces 15 137 11 [1,3,0,0,9,0,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15343⟩, step15344⟩, True.intro⟩, step15345⟩, True.intro⟩, step15346⟩, True.intro⟩, step15347⟩, True.intro⟩, step15348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15349 : Forces 15 137 12 [1,3,0,0,9,0,0,10,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step27175 : Forces 15 137 13 [1,3,11,0,9,0,0,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step27176 : Forces 15 137 13 [1,3,11,12,9,0,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step34573 : Forces 15 137 14 [1,3,11,0,9,12,0,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34574 : Forces 15 137 14 [1,3,11,13,9,12,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41946 : Forces 15 137 17 [1,3,11,0,9,12,13,10,8,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41947 : Forces 15 137 17 [1,3,11,16,9,12,13,10,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step41948 : Forces 15 137 17 [1,3,11,0,9,12,13,10,8,16,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step41949 : Forces 15 137 17 [1,3,11,0,9,12,13,10,8,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step40202 : Forces 15 137 16 [1,3,11,0,9,12,13,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41948⟩, True.intro⟩, step41949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38220 : Forces 15 137 15 [1,3,11,0,9,12,13,10,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40202
  decide +kernel

theorem step34575 : Forces 15 137 14 [1,3,11,0,9,12,13,10,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38220
  decide +kernel

theorem step34576 : Forces 15 137 14 [1,3,11,0,9,12,0,10,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step34577 : Forces 15 137 14 [1,3,11,0,9,12,0,10,8,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step27177 : Forces 15 137 13 [1,3,11,0,9,12,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34574⟩, True.intro⟩, True.intro⟩, step34575⟩, True.intro⟩, True.intro⟩, step34576⟩, True.intro⟩, step34577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34578 : Forces 15 137 14 [1,3,11,0,9,0,12,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34579 : Forces 15 137 14 [1,3,11,13,9,0,12,10,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step34580 : Forces 15 137 14 [1,3,11,0,9,13,12,10,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step34581 : Forces 15 137 14 [1,3,11,0,9,0,12,10,8,13,6,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step34582 : Forces 15 137 14 [1,3,11,0,9,0,12,10,8,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step27178 : Forces 15 137 13 [1,3,11,0,9,0,12,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34579⟩, True.intro⟩, step34580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34581⟩, True.intro⟩, step34582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27179 : Forces 15 137 13 [1,3,11,0,9,0,0,10,8,12,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step27180 : Forces 15 137 13 [1,3,11,0,9,0,0,10,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step15350 : Forces 15 137 12 [1,3,11,0,9,0,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27176⟩, True.intro⟩, step27177⟩, step27178⟩, True.intro⟩, True.intro⟩, step27179⟩, True.intro⟩, step27180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15351 : Forces 15 137 12 [1,3,0,11,9,0,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a4154c8314398834518828c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step27181 : Forces 15 137 13 [1,3,0,0,9,11,0,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34583 : Forces 15 137 14 [1,3,12,0,9,11,0,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34584 : Forces 15 137 14 [1,3,12,13,9,11,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38221 : Forces 15 137 15 [1,3,12,0,9,11,13,10,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38222 : Forces 15 137 15 [1,3,12,14,9,11,13,10,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step38223 : Forces 15 137 15 [1,3,12,0,9,11,13,10,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step38224 : Forces 15 137 15 [1,3,12,0,9,11,13,10,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step34585 : Forces 15 137 14 [1,3,12,0,9,11,13,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38223⟩, True.intro⟩, step38224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34586 : Forces 15 137 14 [1,3,12,0,9,11,0,10,8,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34587 : Forces 15 137 14 [1,3,12,0,9,11,0,10,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27182 : Forces 15 137 13 [1,3,12,0,9,11,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34584⟩, True.intro⟩, True.intro⟩, step34585⟩, True.intro⟩, True.intro⟩, step34586⟩, True.intro⟩, step34587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27183 : Forces 15 137 13 [1,3,0,12,9,11,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step34588 : Forces 15 137 14 [1,3,0,0,9,11,12,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38225 : Forces 15 137 15 [1,3,13,0,9,11,12,10,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38226 : Forces 15 137 15 [1,3,13,14,9,11,12,10,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step38227 : Forces 15 137 15 [1,3,13,0,9,11,12,10,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step38228 : Forces 15 137 15 [1,3,13,0,9,11,12,10,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step34589 : Forces 15 137 14 [1,3,13,0,9,11,12,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38227⟩, True.intro⟩, step38228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34590 : Forces 15 137 14 [1,3,0,13,9,11,12,10,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step34591 : Forces 15 137 14 [1,3,0,0,9,11,12,10,8,13,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c48f34518828c2),(2,p 0xe9cc58d24418820c2),(2,p 0x1cc6091c318818c2)] ?_
  decide +kernel

theorem step34592 : Forces 15 137 14 [1,3,0,0,9,11,12,10,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27184 : Forces 15 137 13 [1,3,0,0,9,11,12,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34589⟩, step34590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34591⟩, True.intro⟩, step34592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27185 : Forces 15 137 13 [1,3,0,0,9,11,0,10,8,12,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step27186 : Forces 15 137 13 [1,3,0,0,9,11,0,10,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step15352 : Forces 15 137 12 [1,3,0,0,9,11,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27182⟩, step27183⟩, True.intro⟩, True.intro⟩, step27184⟩, True.intro⟩, True.intro⟩, step27185⟩, True.intro⟩, step27186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27187 : Forces 15 137 13 [1,3,0,0,9,0,11,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step34593 : Forces 15 137 14 [1,3,12,0,9,0,11,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34594 : Forces 15 137 14 [1,3,12,13,9,0,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step38229 : Forces 15 137 15 [1,3,12,0,9,13,11,10,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38230 : Forces 15 137 15 [1,3,12,14,9,13,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step38231 : Forces 15 137 15 [1,3,12,0,9,13,11,10,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step38232 : Forces 15 137 15 [1,3,12,0,9,13,11,10,8,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34595 : Forces 15 137 14 [1,3,12,0,9,13,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38231⟩, True.intro⟩, step38232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34596 : Forces 15 137 14 [1,3,12,0,9,0,11,10,8,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step34597 : Forces 15 137 14 [1,3,12,0,9,0,11,10,8,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step27188 : Forces 15 137 13 [1,3,12,0,9,0,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34594⟩, True.intro⟩, step34595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34596⟩, True.intro⟩, step34597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27189 : Forces 15 137 13 [1,3,0,12,9,0,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step27190 : Forces 15 137 13 [1,3,0,0,9,12,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step27191 : Forces 15 137 13 [1,3,0,0,9,0,11,10,8,12,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step27192 : Forces 15 137 13 [1,3,0,0,9,0,11,10,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step15353 : Forces 15 137 12 [1,3,0,0,9,0,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27188⟩, step27189⟩, True.intro⟩, step27190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27191⟩, True.intro⟩, step27192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15354 : Forces 15 137 12 [1,3,0,0,9,0,0,10,8,11,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62c731439892ea92628f34618830c2),(91,p 0x74e62c731431892e992628f34618830c2),(91,p 0x74e62c731431892a990628f34518828c2),(363,p 0x3a7316398a26990628d2c518828c2),(91,p 0x1d398b2688e628d24418820c2),(273,p 0x1d398b2688e628b24418820c2),(91,p 0x1d398b2688e628b24318818c2),(91,p 0x318c)] ?_
  decide +kernel

theorem step15355 : Forces 15 137 12 [1,3,0,0,9,0,0,10,8,0,6,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step6551 : Forces 15 137 11 [1,3,0,0,9,0,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15350⟩, step15351⟩, True.intro⟩, step15352⟩, step15353⟩, True.intro⟩, True.intro⟩, step15354⟩, True.intro⟩, step15355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6552 : Forces 15 137 11 [1,3,0,0,9,0,0,0,8,10,6,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x1d398b1cc50e624baea92628f34618830c2),(416,p 0x1d398b1cc50e624baa990628f34518828c2)] ?_
  decide +kernel

theorem step6553 : Forces 15 137 11 [1,3,0,0,9,0,0,0,8,0,6,10,5,2] [] Required := by
  refine priced 10002 [(192,p 0x74e524baa992628f34618830c2),(193,p 0x74e524baa990628f2c518828c2),(769,p 0x5cb524aa688e628d24418820c2),(192,p 0x5ca5249a678c628b24318818c2),(192,p 0x5ca5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2673 : Forces 15 137 10 [1,3,0,0,9,0,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6547⟩, step6548⟩, True.intro⟩, step6549⟩, step6550⟩, step6551⟩, True.intro⟩, step6552⟩, True.intro⟩, step6553⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
