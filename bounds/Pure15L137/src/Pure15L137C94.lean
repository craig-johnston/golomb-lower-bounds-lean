import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4818 : Forces 15 137 11 [1,3,0,0,6,0,0,0,9,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa990628f34518828c2),(2,p 0x3a73165cb524aa688e628d24418820c2),(2,p 0x731854a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step10715 : Forces 15 137 12 [1,3,10,0,6,0,0,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d54c831478c41852082902),(2,p 0x1d398b2e5a9255344731468841842082102),(2,p 0x398c2a52924d13c63142108)] ?_
  decide +kernel

theorem step10716 : Forces 15 137 12 [1,3,10,11,6,0,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa99062873103186),(2,p 0x1d398b2e5a925534473143188),(2,p 0x1cc61529492689e318a)] ?_
  decide +kernel

theorem step10717 : Forces 15 137 12 [1,3,10,0,6,11,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(455,p 0xe9cc59d39492ea92730939478c41862083102),(454,p 0xe9cc5992d492a990730839468a41852082902),(1364,p 0x6318294a2239ce),(454,p 0x2239ce)] ?_
  decide +kernel

theorem step20164 : Forces 15 137 13 [1,3,10,0,6,0,11,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step20165 : Forces 15 137 13 [1,3,10,12,6,0,11,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step20166 : Forces 15 137 13 [1,3,10,0,6,12,11,0,9,0,8,0,5,2] [] Required := by
  refine priced 10004 [(656,p 0x74e62ce9ca497290712830941478c41862083102),(164,p 0x74e62cc96a495250712830841468a41852082902),(491,p 0x18c60a5284210),(492,p 0xc6304210),(492,p 0x4210)] ?_
  decide +kernel

theorem step38850 : Forces 15 137 16 [1,3,10,0,6,0,11,12,9,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step38851 : Forces 15 137 16 [1,3,10,15,6,0,11,12,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38852 : Forces 15 137 16 [1,3,10,0,6,15,11,12,9,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step38853 : Forces 15 137 16 [1,3,10,0,6,0,11,12,9,15,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step38854 : Forces 15 137 16 [1,3,10,0,6,0,11,12,9,0,8,15,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step36043 : Forces 15 137 15 [1,3,10,0,6,0,11,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step38850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38851⟩, True.intro⟩, step38852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38853⟩, True.intro⟩, step38854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30175 : Forces 15 137 14 [1,3,10,0,6,0,11,12,9,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36043
  decide +kernel

theorem step20167 : Forces 15 137 13 [1,3,10,0,6,0,11,12,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30175
  decide +kernel

theorem step20168 : Forces 15 137 13 [1,3,10,0,6,0,11,0,9,12,8,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step20169 : Forces 15 137 13 [1,3,10,0,6,0,11,0,9,0,8,12,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d31492e520e4c831478c41852082902),(454,p 0x172d49264a0e3c731458841842082102),(455,p 0x5cb524992838f1cc5162106),(454,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10718 : Forces 15 137 12 [1,3,10,0,6,0,11,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20165⟩, True.intro⟩, step20166⟩, True.intro⟩, step20167⟩, True.intro⟩, step20168⟩, True.intro⟩, step20169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20170 : Forces 15 137 13 [1,3,10,0,6,0,0,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step20171 : Forces 15 137 13 [1,3,10,12,6,0,0,11,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step20172 : Forces 15 137 13 [1,3,10,0,6,12,0,11,9,0,8,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x74e62ce9ca48b520a92730939478c41862083102),(769,p 0xc63039ce),(770,p 0x39ce)] ?_
  decide +kernel

theorem step38855 : Forces 15 137 16 [1,3,10,0,6,0,12,11,9,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step38856 : Forces 15 137 16 [1,3,10,15,6,0,12,11,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step40694 : Forces 15 137 17 [1,3,10,0,6,15,12,11,9,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40695 : Forces 15 137 17 [1,3,10,16,6,15,12,11,9,0,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step40696 : Forces 15 137 17 [1,3,10,0,6,15,12,11,9,16,8,0,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step40697 : Forces 15 137 17 [1,3,10,0,6,15,12,11,9,0,8,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step38857 : Forces 15 137 16 [1,3,10,0,6,15,12,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step40694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40696⟩, True.intro⟩, step40697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38858 : Forces 15 137 16 [1,3,10,0,6,0,12,11,9,15,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step38859 : Forces 15 137 16 [1,3,10,0,6,0,12,11,9,0,8,15,5,2] [] Required := by
  refine collision 7 9 11 13 20 ?_
  decide +kernel

theorem step36044 : Forces 15 137 15 [1,3,10,0,6,0,12,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step38855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38856⟩, True.intro⟩, step38857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38858⟩, True.intro⟩, step38859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30176 : Forces 15 137 14 [1,3,10,0,6,0,12,11,9,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36044
  decide +kernel

theorem step20173 : Forces 15 137 13 [1,3,10,0,6,0,12,11,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30176
  decide +kernel

theorem step20174 : Forces 15 137 13 [1,3,10,0,6,0,0,11,9,12,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20175 : Forces 15 137 13 [1,3,10,0,6,0,0,11,9,0,8,12,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step10719 : Forces 15 137 12 [1,3,10,0,6,0,0,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20171⟩, True.intro⟩, step20172⟩, step20173⟩, True.intro⟩, True.intro⟩, step20174⟩, True.intro⟩, step20175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10720 : Forces 15 137 12 [1,3,10,0,6,0,0,0,9,11,8,0,5,2] [] Required := by
  refine priced 10000 [(517,p 0xe9cc58e62873125d754931478c41862083102),(173,p 0xe9cc58e62873125d54c831468c41852082902),(172,p 0xe9cc58e62863125d544831468a41852082902)] ?_
  decide +kernel

theorem step10721 : Forces 15 137 12 [1,3,10,0,6,0,0,0,9,0,8,11,5,2] [] Required := by
  refine priced 10000 [(833,p 0x325a9255344731468a41852082902),(834,p 0x2e5a924d13c63142908),(833,p 0x2a52924d13c63142108)] ?_
  decide +kernel

theorem step4819 : Forces 15 137 11 [1,3,10,0,6,0,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10716⟩, True.intro⟩, step10717⟩, step10718⟩, step10719⟩, True.intro⟩, step10720⟩, True.intro⟩, step10721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4820 : Forces 15 137 11 [1,3,0,10,6,0,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x1d398b3a62925d54c8314398834518828c2),(1,p 0x1d398b325a924d34c831439882c518828c2)] ?_
  decide +kernel

theorem step10722 : Forces 15 137 12 [1,3,0,0,6,10,0,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step10723 : Forces 15 137 12 [1,3,11,0,6,10,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(455,p 0xe9cc59d39492ea92730939478c41862083102),(454,p 0xe9cc5992d492a990730839468a41852082902),(1364,p 0x6318294a2239ce),(454,p 0x2239ce)] ?_
  decide +kernel

theorem step10724 : Forces 15 137 12 [1,3,0,11,6,10,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0xe9cc59d31492ea92730939441c834618830c2),(313,p 0xe9cc59d31492ea92730839439c834518828c2),(312,p 0xe9cc59d31492e992730839439c834518828c2),(313,p 0x318c2239ce)] ?_
  decide +kernel

theorem step20176 : Forces 15 137 13 [1,3,0,0,6,10,11,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step20177 : Forces 15 137 13 [1,3,12,0,6,10,11,0,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step20178 : Forces 15 137 13 [1,3,0,12,6,10,11,0,9,0,8,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x3a731674e524b96838a4184a0a34618830c2),(91,p 0x3a731674c524b9683894184a0a34618830c2),(91,p 0x3a731674c524b948389418420a34518828c2),(363,p 0x3a731674b524b928389418420a2c518828c2),(91,p 0x1d398b2e5a9254941c420c24418820c2),(273,p 0x1d398b2e5a924c941c420c24418820c2),(91,p 0x1d398b2e5a924c941c420c24318818c2)] ?_
  decide +kernel

theorem step20179 : Forces 15 137 13 [1,3,0,0,6,10,11,12,9,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step20180 : Forces 15 137 13 [1,3,0,0,6,10,11,0,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step20181 : Forces 15 137 13 [1,3,0,0,6,10,11,0,9,0,8,12,5,2] [] Required := by
  refine collision 4 7 10 14 27 ?_
  decide +kernel

theorem step10725 : Forces 15 137 12 [1,3,0,0,6,10,11,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20177⟩, step20178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20179⟩, True.intro⟩, step20180⟩, True.intro⟩, step20181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20182 : Forces 15 137 13 [1,3,0,0,6,10,0,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20183 : Forces 15 137 13 [1,3,12,0,6,10,0,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step20184 : Forces 15 137 13 [1,3,0,12,6,10,0,11,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step30177 : Forces 15 137 14 [1,3,0,0,6,10,12,11,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step30178 : Forces 15 137 14 [1,3,13,0,6,10,12,11,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step30179 : Forces 15 137 14 [1,3,0,13,6,10,12,11,9,0,8,0,5,2] [] Required := by
  refine priced 10004 [(297,p 0xe9cc59d39491aa40b51c528c34618830c2),(50,p 0x74e62ce96a48b520528e34618830c2),(445,p 0x3a731674b5245a9034618830c2),(50,p 0x3a731674b5245a9034518828c2)] ?_
  decide +kernel

theorem step30180 : Forces 15 137 14 [1,3,0,0,6,10,12,11,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step30181 : Forces 15 137 14 [1,3,0,0,6,10,12,11,9,0,8,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step20185 : Forces 15 137 13 [1,3,0,0,6,10,12,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30178⟩, step30179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30180⟩, True.intro⟩, step30181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20186 : Forces 15 137 13 [1,3,0,0,6,10,0,11,9,12,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20187 : Forces 15 137 13 [1,3,0,0,6,10,0,11,9,0,8,12,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step10726 : Forces 15 137 12 [1,3,0,0,6,10,0,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20183⟩, step20184⟩, True.intro⟩, True.intro⟩, step20185⟩, True.intro⟩, True.intro⟩, step20186⟩, True.intro⟩, step20187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10727 : Forces 15 137 12 [1,3,0,0,6,10,0,0,9,11,8,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cc58e62873125d524e612728f34618830c2),(370,p 0x398c2688e73091c318818c2)] ?_
  decide +kernel

theorem step10728 : Forces 15 137 12 [1,3,0,0,6,10,0,0,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4821 : Forces 15 137 11 [1,3,0,0,6,10,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10723⟩, step10724⟩, True.intro⟩, True.intro⟩, step10725⟩, step10726⟩, True.intro⟩, step10727⟩, True.intro⟩, step10728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10729 : Forces 15 137 12 [1,3,0,0,6,0,10,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step20188 : Forces 15 137 13 [1,3,11,0,6,0,10,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step20189 : Forces 15 137 13 [1,3,11,12,6,0,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step30182 : Forces 15 137 14 [1,3,11,0,6,12,10,0,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step30183 : Forces 15 137 14 [1,3,11,13,6,12,10,0,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step30184 : Forces 15 137 14 [1,3,11,0,6,12,10,13,9,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step30185 : Forces 15 137 14 [1,3,11,0,6,12,10,0,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step30186 : Forces 15 137 14 [1,3,11,0,6,12,10,0,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step20190 : Forces 15 137 13 [1,3,11,0,6,12,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30184⟩, True.intro⟩, step30185⟩, True.intro⟩, step30186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30187 : Forces 15 137 14 [1,3,11,0,6,0,10,12,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30188 : Forces 15 137 14 [1,3,11,13,6,0,10,12,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step40698 : Forces 15 137 17 [1,3,11,0,6,13,10,12,9,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40699 : Forces 15 137 17 [1,3,11,16,6,13,10,12,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step42144 : Forces 15 137 18 [1,3,11,0,6,13,10,12,9,16,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42145 : Forces 15 137 18 [1,3,11,17,6,13,10,12,9,16,8,0,5,2] [] Required := by
  refine collision 1 5 7 10 37 ?_
  decide +kernel

theorem step42146 : Forces 15 137 18 [1,3,11,0,6,13,10,12,9,16,8,17,5,2] [] Required := by
  refine collision 9 11 11 14 24 ?_
  decide +kernel

theorem step40700 : Forces 15 137 17 [1,3,11,0,6,13,10,12,9,16,8,0,5,2] [] Required := by
  refine splitGap ?_ step42144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40701 : Forces 15 137 17 [1,3,11,0,6,13,10,12,9,0,8,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step38860 : Forces 15 137 16 [1,3,11,0,6,13,10,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step40698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40700⟩, True.intro⟩, step40701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36045 : Forces 15 137 15 [1,3,11,0,6,13,10,12,9,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38860
  decide +kernel

theorem step30189 : Forces 15 137 14 [1,3,11,0,6,13,10,12,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36045
  decide +kernel

theorem step30190 : Forces 15 137 14 [1,3,11,0,6,0,10,12,9,13,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step30191 : Forces 15 137 14 [1,3,11,0,6,0,10,12,9,0,8,13,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step20191 : Forces 15 137 13 [1,3,11,0,6,0,10,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30188⟩, True.intro⟩, step30189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30190⟩, True.intro⟩, step30191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20192 : Forces 15 137 13 [1,3,11,0,6,0,10,0,9,12,8,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step20193 : Forces 15 137 13 [1,3,11,0,6,0,10,0,9,0,8,12,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d31492e520e4c831478c41852082902),(454,p 0x172d49264a0e3c731458841842082102),(455,p 0x5cb524992838f1cc5162106),(454,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10730 : Forces 15 137 12 [1,3,11,0,6,0,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20189⟩, True.intro⟩, step20190⟩, True.intro⟩, step20191⟩, True.intro⟩, step20192⟩, True.intro⟩, step20193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10731 : Forces 15 137 12 [1,3,0,11,6,0,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 10000 [(857,p 0xe9cc59d31492e520e4c8314398834518828c2),(143,p 0xe9cc5972d49264a0e447314398834518828c2)] ?_
  decide +kernel

theorem step20194 : Forces 15 137 13 [1,3,0,0,6,11,10,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step30192 : Forces 15 137 14 [1,3,12,0,6,11,10,0,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step30193 : Forces 15 137 14 [1,3,12,13,6,11,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step36046 : Forces 15 137 15 [1,3,12,0,6,11,10,13,9,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36047 : Forces 15 137 15 [1,3,12,14,6,11,10,13,9,0,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step36048 : Forces 15 137 15 [1,3,12,0,6,11,10,13,9,14,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step36049 : Forces 15 137 15 [1,3,12,0,6,11,10,13,9,0,8,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step30194 : Forces 15 137 14 [1,3,12,0,6,11,10,13,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step36046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36048⟩, True.intro⟩, step36049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30195 : Forces 15 137 14 [1,3,12,0,6,11,10,0,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step30196 : Forces 15 137 14 [1,3,12,0,6,11,10,0,9,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step20195 : Forces 15 137 13 [1,3,12,0,6,11,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30194⟩, True.intro⟩, step30195⟩, True.intro⟩, step30196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20196 : Forces 15 137 13 [1,3,0,12,6,11,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x3a731674e524b96838a4184a0a34618830c2),(91,p 0x3a731674c524b9683894184a0a34618830c2),(91,p 0x3a731674c524b948389418420a34518828c2),(363,p 0x3a731674b524b928389418420a2c518828c2),(91,p 0x1d398b2e5a9254941c420c24418820c2),(273,p 0x1d398b2e5a924c941c420c24418820c2),(91,p 0x1d398b2e5a924c941c420c24318818c2)] ?_
  decide +kernel

theorem step20197 : Forces 15 137 13 [1,3,0,0,6,11,10,12,9,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step20198 : Forces 15 137 13 [1,3,0,0,6,11,10,0,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step20199 : Forces 15 137 13 [1,3,0,0,6,11,10,0,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step10732 : Forces 15 137 12 [1,3,0,0,6,11,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20195⟩, step20196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20197⟩, True.intro⟩, step20198⟩, True.intro⟩, step20199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20200 : Forces 15 137 13 [1,3,0,0,6,0,10,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step30197 : Forces 15 137 14 [1,3,12,0,6,0,10,11,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30198 : Forces 15 137 14 [1,3,12,13,6,0,10,11,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step36050 : Forces 15 137 15 [1,3,12,0,6,13,10,11,9,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36051 : Forces 15 137 15 [1,3,12,14,6,13,10,11,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step36052 : Forces 15 137 15 [1,3,12,0,6,13,10,11,9,14,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step36053 : Forces 15 137 15 [1,3,12,0,6,13,10,11,9,0,8,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step30199 : Forces 15 137 14 [1,3,12,0,6,13,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step36050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36052⟩, True.intro⟩, step36053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30200 : Forces 15 137 14 [1,3,12,0,6,0,10,11,9,13,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30201 : Forces 15 137 14 [1,3,12,0,6,0,10,11,9,0,8,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step20201 : Forces 15 137 13 [1,3,12,0,6,0,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30198⟩, True.intro⟩, step30199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30200⟩, True.intro⟩, step30201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20202 : Forces 15 137 13 [1,3,0,12,6,0,10,11,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step30202 : Forces 15 137 14 [1,3,0,0,6,12,10,11,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step36054 : Forces 15 137 15 [1,3,13,0,6,12,10,11,9,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36055 : Forces 15 137 15 [1,3,13,14,6,12,10,11,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step36056 : Forces 15 137 15 [1,3,13,0,6,12,10,11,9,14,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step36057 : Forces 15 137 15 [1,3,13,0,6,12,10,11,9,0,8,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step30203 : Forces 15 137 14 [1,3,13,0,6,12,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step36054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36056⟩, True.intro⟩, step36057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30204 : Forces 15 137 14 [1,3,0,13,6,12,10,11,9,0,8,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x74e62ce9ca48b520528e34618830c2),(454,p 0x74e62ce98a48b520528e34518828c2),(182,p 0x74e62ce98a48a520528e2c518828c2),(182,p 0x3a731664b52452902c518828c2),(182,p 0x1d318b2e52921c318818c2),(182,p 0x398c2a52921c318818c2)] ?_
  decide +kernel

theorem step30205 : Forces 15 137 14 [1,3,0,0,6,12,10,11,9,13,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30206 : Forces 15 137 14 [1,3,0,0,6,12,10,11,9,0,8,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step20203 : Forces 15 137 13 [1,3,0,0,6,12,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30203⟩, step30204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30205⟩, True.intro⟩, step30206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20204 : Forces 15 137 13 [1,3,0,0,6,0,10,11,9,12,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20205 : Forces 15 137 13 [1,3,0,0,6,0,10,11,9,0,8,12,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step10733 : Forces 15 137 12 [1,3,0,0,6,0,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20201⟩, step20202⟩, True.intro⟩, step20203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20204⟩, True.intro⟩, step20205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10734 : Forces 15 137 12 [1,3,0,0,6,0,10,0,9,11,8,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step10735 : Forces 15 137 12 [1,3,0,0,6,0,10,0,9,0,8,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a629254a41c990628f2c518828c2),(1,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4822 : Forces 15 137 11 [1,3,0,0,6,0,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10730⟩, step10731⟩, True.intro⟩, step10732⟩, True.intro⟩, step10733⟩, True.intro⟩, step10734⟩, True.intro⟩, step10735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10736 : Forces 15 137 12 [1,3,0,0,6,0,0,10,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step20206 : Forces 15 137 13 [1,3,11,0,6,0,0,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step20207 : Forces 15 137 13 [1,3,11,12,6,0,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step30207 : Forces 15 137 14 [1,3,11,0,6,12,0,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30208 : Forces 15 137 14 [1,3,11,13,6,12,0,10,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step40702 : Forces 15 137 17 [1,3,11,0,6,12,13,10,9,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40703 : Forces 15 137 17 [1,3,11,16,6,12,13,10,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step40704 : Forces 15 137 17 [1,3,11,0,6,12,13,10,9,16,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step40705 : Forces 15 137 17 [1,3,11,0,6,12,13,10,9,0,8,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step38861 : Forces 15 137 16 [1,3,11,0,6,12,13,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step40702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40704⟩, True.intro⟩, step40705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36058 : Forces 15 137 15 [1,3,11,0,6,12,13,10,9,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38861
  decide +kernel

theorem step30209 : Forces 15 137 14 [1,3,11,0,6,12,13,10,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36058
  decide +kernel

theorem step30210 : Forces 15 137 14 [1,3,11,0,6,12,0,10,9,13,8,0,5,2] [] Required := by
  refine priced 23 [(1,p 0x3a7316398a1cc48c620b94730939488c41862083102),(1,p 0x1d398b1cc50c624a92730839468a41852082902)] ?_
  decide +kernel

theorem step30211 : Forces 15 137 14 [1,3,11,0,6,12,0,10,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step20208 : Forces 15 137 13 [1,3,11,0,6,12,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30208⟩, True.intro⟩, True.intro⟩, step30209⟩, True.intro⟩, True.intro⟩, step30210⟩, True.intro⟩, step30211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30212 : Forces 15 137 14 [1,3,11,0,6,0,12,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30213 : Forces 15 137 14 [1,3,11,13,6,0,12,10,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step30214 : Forces 15 137 14 [1,3,11,0,6,13,12,10,9,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step30215 : Forces 15 137 14 [1,3,11,0,6,0,12,10,9,13,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step30216 : Forces 15 137 14 [1,3,11,0,6,0,12,10,9,0,8,13,5,2] [] Required := by
  refine priced 9999 [(256,p 0x64b524529044831468a41852082902),(1026,p 0x64b524529044731458a41842082102),(769,p 0x2e52923c73142908)] ?_
  decide +kernel

theorem step20209 : Forces 15 137 13 [1,3,11,0,6,0,12,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30213⟩, True.intro⟩, step30214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30215⟩, True.intro⟩, step30216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20210 : Forces 15 137 13 [1,3,11,0,6,0,0,10,9,12,8,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x74e62c7314398918c41754931478c41862083102),(1,p 0x3a7316398a18c4954c931478c41852082902),(1,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step20211 : Forces 15 137 13 [1,3,11,0,6,0,0,10,9,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10737 : Forces 15 137 12 [1,3,11,0,6,0,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20207⟩, True.intro⟩, step20208⟩, step20209⟩, True.intro⟩, True.intro⟩, step20210⟩, True.intro⟩, step20211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10738 : Forces 15 137 12 [1,3,0,11,6,0,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d314916a4154c8314398834518828c2),(257,p 0xe9cc5992d4914a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step20212 : Forces 15 137 13 [1,3,0,0,6,11,0,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step30217 : Forces 15 137 14 [1,3,12,0,6,11,0,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30218 : Forces 15 137 14 [1,3,12,13,6,11,0,10,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step36059 : Forces 15 137 15 [1,3,12,0,6,11,13,10,9,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36060 : Forces 15 137 15 [1,3,12,14,6,11,13,10,9,0,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step36061 : Forces 15 137 15 [1,3,12,0,6,11,13,10,9,14,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step36062 : Forces 15 137 15 [1,3,12,0,6,11,13,10,9,0,8,14,5,2] [] Required := by
  refine collision 7 9 11 13 19 ?_
  decide +kernel

theorem step30219 : Forces 15 137 14 [1,3,12,0,6,11,13,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step36059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36061⟩, True.intro⟩, step36062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30220 : Forces 15 137 14 [1,3,12,0,6,11,0,10,9,13,8,0,5,2] [] Required := by
  refine priced 23 [(1,p 0x3a7316398a1cc48c620b94730939488c41862083102),(1,p 0x1d398b1cc50c624a92730839468a41852082902)] ?_
  decide +kernel

theorem step30221 : Forces 15 137 14 [1,3,12,0,6,11,0,10,9,0,8,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step20213 : Forces 15 137 13 [1,3,12,0,6,11,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30218⟩, True.intro⟩, True.intro⟩, step30219⟩, True.intro⟩, True.intro⟩, step30220⟩, True.intro⟩, step30221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20214 : Forces 15 137 13 [1,3,0,12,6,11,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step30222 : Forces 15 137 14 [1,3,0,0,6,11,12,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step30223 : Forces 15 137 14 [1,3,13,0,6,11,12,10,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step30224 : Forces 15 137 14 [1,3,0,13,6,11,12,10,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step30225 : Forces 15 137 14 [1,3,0,0,6,11,12,10,9,13,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step30226 : Forces 15 137 14 [1,3,0,0,6,11,12,10,9,0,8,13,5,2] [] Required := by
  refine priced 9998 [(625,p 0x3a62922d4814a38f34518828c2),(208,p 0x192d4914a40d2c518828c2),(625,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step20215 : Forces 15 137 13 [1,3,0,0,6,11,12,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30223⟩, step30224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30225⟩, True.intro⟩, step30226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20216 : Forces 15 137 13 [1,3,0,0,6,11,0,10,9,12,8,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20217 : Forces 15 137 13 [1,3,0,0,6,11,0,10,9,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10739 : Forces 15 137 12 [1,3,0,0,6,11,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20213⟩, step20214⟩, True.intro⟩, True.intro⟩, step20215⟩, True.intro⟩, True.intro⟩, step20216⟩, True.intro⟩, step20217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20218 : Forces 15 137 13 [1,3,0,0,6,0,11,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step30227 : Forces 15 137 14 [1,3,12,0,6,0,11,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30228 : Forces 15 137 14 [1,3,12,13,6,0,11,10,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step30229 : Forces 15 137 14 [1,3,12,0,6,13,11,10,9,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step30230 : Forces 15 137 14 [1,3,12,0,6,0,11,10,9,13,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30231 : Forces 15 137 14 [1,3,12,0,6,0,11,10,9,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step20219 : Forces 15 137 13 [1,3,12,0,6,0,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30228⟩, True.intro⟩, step30229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30230⟩, True.intro⟩, step30231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20220 : Forces 15 137 13 [1,3,0,12,6,0,11,10,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step30232 : Forces 15 137 14 [1,3,0,0,6,12,11,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step36063 : Forces 15 137 15 [1,3,13,0,6,12,11,10,9,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36064 : Forces 15 137 15 [1,3,13,14,6,12,11,10,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step36065 : Forces 15 137 15 [1,3,13,0,6,12,11,10,9,14,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step36066 : Forces 15 137 15 [1,3,13,0,6,12,11,10,9,0,8,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step30233 : Forces 15 137 14 [1,3,13,0,6,12,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step36063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36065⟩, True.intro⟩, step36066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30234 : Forces 15 137 14 [1,3,0,13,6,12,11,10,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step30235 : Forces 15 137 14 [1,3,0,0,6,12,11,10,9,13,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30236 : Forces 15 137 14 [1,3,0,0,6,12,11,10,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step20221 : Forces 15 137 13 [1,3,0,0,6,12,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30233⟩, step30234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30235⟩, True.intro⟩, step30236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20222 : Forces 15 137 13 [1,3,0,0,6,0,11,10,9,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step20223 : Forces 15 137 13 [1,3,0,0,6,0,11,10,9,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10740 : Forces 15 137 12 [1,3,0,0,6,0,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20219⟩, step20220⟩, True.intro⟩, step20221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20222⟩, True.intro⟩, step20223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10741 : Forces 15 137 12 [1,3,0,0,6,0,0,10,9,11,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step10742 : Forces 15 137 12 [1,3,0,0,6,0,0,10,9,0,8,11,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step4823 : Forces 15 137 11 [1,3,0,0,6,0,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10737⟩, step10738⟩, True.intro⟩, step10739⟩, step10740⟩, True.intro⟩, True.intro⟩, step10741⟩, True.intro⟩, step10742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4824 : Forces 15 137 11 [1,3,0,0,6,0,0,0,9,10,8,0,5,2] [] Required := by
  refine priced 10000 [(253,p 0x1d398b1cc50e624baea94628f34618830c2),(127,p 0x1d398b1cc50e624baa992628f34518828c2),(190,p 0x1d398b1cc50e624baa990628f34518828c2),(189,p 0x1d398b1cc50c624baa990628f34518828c2),(127,p 0x1d398b1cc50c624baa990628d2c518828c2)] ?_
  decide +kernel

theorem step4825 : Forces 15 137 11 [1,3,0,0,6,0,0,0,9,0,8,10,5,2] [] Required := by
  refine priced 5001 [(294,p 0x74d524baa992628f34518828c2),(131,p 0x64b524aa688e628d2c518828c2),(98,p 0x5ca5249a678e628b1c318818c2),(98,p 0x5ca5249a278c628b1c318818c2),(98,p 0xa5289a268c628b1c318818c2)] ?_
  decide +kernel

theorem step2289 : Forces 15 137 10 [1,3,0,0,6,0,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step4818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4819⟩, step4820⟩, True.intro⟩, step4821⟩, step4822⟩, step4823⟩, True.intro⟩, step4824⟩, True.intro⟩, step4825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2290 : Forces 15 137 10 [1,3,0,0,6,0,0,0,0,9,8,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a7316398a32baa990628f34518828c2),(434,p 0x398c2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2291 : Forces 15 137 10 [1,3,0,0,6,0,0,0,0,0,8,9,5,2] [] Required := by
  refine priced 10002 [(6,p 0xebacaa992628f3c618830c2),(16,p 0xebabaa992628f3c618830c2),(6,p 0xebabaa992628f34618830c2),(747,p 0xeb2baa990628f34518828c2),(16,p 0xeb2aaa990628f34518828c2),(7,p 0xeb2aa6990628f34518828c2),(164,p 0xaaa9a678e628b1c318818c2),(88,p 0xaaa9a278e628b1c318818c2),(234,p 0xaaa9a268c628b1c318818c2),(87,p 0xaa69a268c628b1c318818c2),(31,p 0x2a9a279a318a1c318818c2),(102,p 0x55344f34631418c6),(30,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step2292 : Forces 15 137 10 [1,3,0,0,6,0,0,0,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0x3aeb2baa990628f34518828c2),(2,p 0x3abaeaa688e628d24418820c2),(2,p 0x2eaaa9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2293 : Forces 15 137 10 [1,3,9,0,6,0,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 13 13 ?_
  decide +kernel

theorem step2294 : Forces 15 137 10 [1,3,0,9,6,0,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 11 14 15 ?_
  decide +kernel

theorem step2295 : Forces 15 137 10 [1,3,0,0,6,9,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step2296 : Forces 15 137 10 [1,3,0,0,6,0,9,0,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d75954a41c990628f2c518828c2),(834,p 0x195554c841c78c628b1c318818c2)] ?_
  decide +kernel

end Pure15L137
