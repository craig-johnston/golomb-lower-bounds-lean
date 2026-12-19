import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4738 : Forces 15 137 11 [1,3,0,0,6,0,0,0,8,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa990628f34518828c2),(2,p 0x3a73165cb524aa688e628d24418820c2),(2,p 0x731854a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step10491 : Forces 15 137 12 [1,3,10,0,6,0,0,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d54c831478c41852082902),(2,p 0x1d398b2e5a9255344731468841842082102),(2,p 0x398c2a52924d13c63142108)] ?_
  decide +kernel

theorem step10492 : Forces 15 137 12 [1,3,10,11,6,0,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa99062873103186),(2,p 0x1d398b2e5a925534473143188),(2,p 0x1cc61529492689e318a)] ?_
  decide +kernel

theorem step10493 : Forces 15 137 12 [1,3,10,0,6,11,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(455,p 0xe9cc59d39492ea92730939478c41862083102),(454,p 0xe9cc5992d492a990730839468a41852082902),(1364,p 0x6318294a2239ce),(454,p 0x2239ce)] ?_
  decide +kernel

theorem step19840 : Forces 15 137 13 [1,3,10,0,6,0,11,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step19841 : Forces 15 137 13 [1,3,10,12,6,0,11,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step19842 : Forces 15 137 13 [1,3,10,0,6,12,11,0,8,0,9,0,5,2] [] Required := by
  refine priced 10004 [(656,p 0x74e62ce9ca497290712830941478c41862083102),(164,p 0x74e62cc96a495250712830841468a41852082902),(491,p 0x18c60a5284210),(492,p 0xc6304210),(492,p 0x4210)] ?_
  decide +kernel

theorem step38819 : Forces 15 137 16 [1,3,10,0,6,0,11,12,8,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step38820 : Forces 15 137 16 [1,3,10,15,6,0,11,12,8,0,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step40658 : Forces 15 137 17 [1,3,10,0,6,15,11,12,8,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40659 : Forces 15 137 17 [1,3,10,16,6,15,11,12,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step42135 : Forces 15 137 18 [1,3,10,0,6,15,11,12,8,16,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42136 : Forces 15 137 18 [1,3,10,17,6,15,11,12,8,16,9,0,5,2] [] Required := by
  refine collision 2 5 8 11 33 ?_
  decide +kernel

theorem step42137 : Forces 15 137 18 [1,3,10,0,6,15,11,12,8,16,9,17,5,2] [] Required := by
  refine collision 8 10 11 14 24 ?_
  decide +kernel

theorem step40660 : Forces 15 137 17 [1,3,10,0,6,15,11,12,8,16,9,0,5,2] [] Required := by
  refine splitGap ?_ step42135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40661 : Forces 15 137 17 [1,3,10,0,6,15,11,12,8,0,9,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step38821 : Forces 15 137 16 [1,3,10,0,6,15,11,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step40658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40660⟩, True.intro⟩, step40661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38822 : Forces 15 137 16 [1,3,10,0,6,0,11,12,8,15,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step38823 : Forces 15 137 16 [1,3,10,0,6,0,11,12,8,0,9,15,5,2] [] Required := by
  refine collision 7 9 11 13 20 ?_
  decide +kernel

theorem step36004 : Forces 15 137 15 [1,3,10,0,6,0,11,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step38819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38820⟩, True.intro⟩, step38821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38822⟩, True.intro⟩, step38823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29975 : Forces 15 137 14 [1,3,10,0,6,0,11,12,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36004
  decide +kernel

theorem step19843 : Forces 15 137 13 [1,3,10,0,6,0,11,12,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29975
  decide +kernel

theorem step19844 : Forces 15 137 13 [1,3,10,0,6,0,11,0,8,12,9,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19845 : Forces 15 137 13 [1,3,10,0,6,0,11,0,8,0,9,12,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d31492e520e4c831478c41852082902),(454,p 0x172d49264a0e3c731458841842082102),(455,p 0x5cb524992838f1cc5162106),(454,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10494 : Forces 15 137 12 [1,3,10,0,6,0,11,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19841⟩, True.intro⟩, step19842⟩, True.intro⟩, step19843⟩, True.intro⟩, step19844⟩, True.intro⟩, step19845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19846 : Forces 15 137 13 [1,3,10,0,6,0,0,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step19847 : Forces 15 137 13 [1,3,10,12,6,0,0,11,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step19848 : Forces 15 137 13 [1,3,10,0,6,12,0,11,8,0,9,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x74e62ce9ca48b520a92730939478c41862083102),(769,p 0xc63039ce),(770,p 0x39ce)] ?_
  decide +kernel

theorem step38824 : Forces 15 137 16 [1,3,10,0,6,0,12,11,8,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step38825 : Forces 15 137 16 [1,3,10,15,6,0,12,11,8,0,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step40662 : Forces 15 137 17 [1,3,10,0,6,15,12,11,8,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40663 : Forces 15 137 17 [1,3,10,16,6,15,12,11,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e),(2,p 0x3a73165cb5245290),(2,p 0x398c2a5292)] ?_
  decide +kernel

theorem step40664 : Forces 15 137 17 [1,3,10,0,6,15,12,11,8,16,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step40665 : Forces 15 137 17 [1,3,10,0,6,15,12,11,8,0,9,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step38826 : Forces 15 137 16 [1,3,10,0,6,15,12,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step40662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40664⟩, True.intro⟩, step40665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38827 : Forces 15 137 16 [1,3,10,0,6,0,12,11,8,15,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step38828 : Forces 15 137 16 [1,3,10,0,6,0,12,11,8,0,9,15,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step36005 : Forces 15 137 15 [1,3,10,0,6,0,12,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step38824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38825⟩, True.intro⟩, step38826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38827⟩, True.intro⟩, step38828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29976 : Forces 15 137 14 [1,3,10,0,6,0,12,11,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36005
  decide +kernel

theorem step19849 : Forces 15 137 13 [1,3,10,0,6,0,12,11,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29976
  decide +kernel

theorem step19850 : Forces 15 137 13 [1,3,10,0,6,0,0,11,8,12,9,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x74e62c7314398918c41754931478c41862083102),(1,p 0x3a7316398a18c4954c931478c41852082902),(1,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step19851 : Forces 15 137 13 [1,3,10,0,6,0,0,11,8,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10495 : Forces 15 137 12 [1,3,10,0,6,0,0,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19847⟩, True.intro⟩, step19848⟩, step19849⟩, True.intro⟩, True.intro⟩, step19850⟩, True.intro⟩, step19851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10496 : Forces 15 137 12 [1,3,10,0,6,0,0,0,8,11,9,0,5,2] [] Required := by
  refine priced 10000 [(517,p 0xe9cc58e62873125d754931478c41862083102),(173,p 0xe9cc58e62873125d54c831468c41852082902),(172,p 0xe9cc58e62863125d544831468a41852082902)] ?_
  decide +kernel

theorem step10497 : Forces 15 137 12 [1,3,10,0,6,0,0,0,8,0,9,11,5,2] [] Required := by
  refine priced 10000 [(833,p 0x325a9255344731468a41852082902),(834,p 0x2e5a924d13c63142908),(833,p 0x2a52924d13c63142108)] ?_
  decide +kernel

theorem step4739 : Forces 15 137 11 [1,3,10,0,6,0,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step10491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10492⟩, True.intro⟩, step10493⟩, step10494⟩, step10495⟩, True.intro⟩, step10496⟩, True.intro⟩, step10497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4740 : Forces 15 137 11 [1,3,0,10,6,0,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x1d398b3a62925d54c8314398834518828c2),(1,p 0x1d398b325a924d34c831439882c518828c2)] ?_
  decide +kernel

theorem step10498 : Forces 15 137 12 [1,3,0,0,6,10,0,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step10499 : Forces 15 137 12 [1,3,11,0,6,10,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cc59d39492ea92730939478c41862083102),(1,p 0x318c2239ce)] ?_
  decide +kernel

theorem step10500 : Forces 15 137 12 [1,3,0,11,6,10,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0xe9cc59d31492ea92730939441c834618830c2),(313,p 0xe9cc59d31492ea92730839439c834518828c2),(312,p 0xe9cc59d31492e992730839439c834518828c2),(313,p 0x318c2239ce)] ?_
  decide +kernel

theorem step19852 : Forces 15 137 13 [1,3,0,0,6,10,11,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step19853 : Forces 15 137 13 [1,3,12,0,6,10,11,0,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step19854 : Forces 15 137 13 [1,3,0,12,6,10,11,0,8,0,9,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x3a731674e524b96838a4184a0a34618830c2),(91,p 0x3a731674c524b9683894184a0a34618830c2),(91,p 0x3a731674c524b948389418420a34518828c2),(363,p 0x3a731674b524b928389418420a2c518828c2),(91,p 0x1d398b2e5a9254941c420c24418820c2),(273,p 0x1d398b2e5a924c941c420c24418820c2),(91,p 0x1d398b2e5a924c941c420c24318818c2)] ?_
  decide +kernel

theorem step29977 : Forces 15 137 14 [1,3,0,0,6,10,11,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step29978 : Forces 15 137 14 [1,3,13,0,6,10,11,12,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step29979 : Forces 15 137 14 [1,3,0,13,6,10,11,12,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e34518828c2),(2,p 0x3a73165cb524529024418820c2),(2,p 0x398c2a52921c318818c2)] ?_
  decide +kernel

theorem step29980 : Forces 15 137 14 [1,3,0,0,6,10,11,12,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29981 : Forces 15 137 14 [1,3,0,0,6,10,11,12,8,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step19855 : Forces 15 137 13 [1,3,0,0,6,10,11,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29978⟩, step29979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29980⟩, True.intro⟩, step29981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19856 : Forces 15 137 13 [1,3,0,0,6,10,11,0,8,12,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step19857 : Forces 15 137 13 [1,3,0,0,6,10,11,0,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step10501 : Forces 15 137 12 [1,3,0,0,6,10,11,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19853⟩, step19854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19855⟩, True.intro⟩, step19856⟩, True.intro⟩, step19857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19858 : Forces 15 137 13 [1,3,0,0,6,10,0,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step19859 : Forces 15 137 13 [1,3,12,0,6,10,0,11,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step19860 : Forces 15 137 13 [1,3,0,12,6,10,0,11,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step29982 : Forces 15 137 14 [1,3,0,0,6,10,12,11,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step29983 : Forces 15 137 14 [1,3,13,0,6,10,12,11,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step29984 : Forces 15 137 14 [1,3,0,13,6,10,12,11,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step29985 : Forces 15 137 14 [1,3,0,0,6,10,12,11,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step29986 : Forces 15 137 14 [1,3,0,0,6,10,12,11,8,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step19861 : Forces 15 137 13 [1,3,0,0,6,10,12,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29983⟩, step29984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29985⟩, True.intro⟩, step29986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19862 : Forces 15 137 13 [1,3,0,0,6,10,0,11,8,12,9,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step19863 : Forces 15 137 13 [1,3,0,0,6,10,0,11,8,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10502 : Forces 15 137 12 [1,3,0,0,6,10,0,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19859⟩, step19860⟩, True.intro⟩, True.intro⟩, step19861⟩, True.intro⟩, True.intro⟩, step19862⟩, True.intro⟩, step19863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10503 : Forces 15 137 12 [1,3,0,0,6,10,0,0,8,11,9,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cc58e62873125d524e612728f34618830c2),(370,p 0x398c2688e73091c318818c2)] ?_
  decide +kernel

theorem step10504 : Forces 15 137 12 [1,3,0,0,6,10,0,0,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4741 : Forces 15 137 11 [1,3,0,0,6,10,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step10498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10499⟩, step10500⟩, True.intro⟩, True.intro⟩, step10501⟩, step10502⟩, True.intro⟩, step10503⟩, True.intro⟩, step10504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10505 : Forces 15 137 12 [1,3,0,0,6,0,10,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19864 : Forces 15 137 13 [1,3,11,0,6,0,10,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step19865 : Forces 15 137 13 [1,3,11,12,6,0,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step29987 : Forces 15 137 14 [1,3,11,0,6,12,10,0,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step29988 : Forces 15 137 14 [1,3,11,13,6,12,10,0,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step40666 : Forces 15 137 17 [1,3,11,0,6,12,10,13,8,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40667 : Forces 15 137 17 [1,3,11,16,6,12,10,13,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step42138 : Forces 15 137 18 [1,3,11,0,6,12,10,13,8,16,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42139 : Forces 15 137 18 [1,3,11,17,6,12,10,13,8,16,9,0,5,2] [] Required := by
  refine collision 2 6 7 11 46 ?_
  decide +kernel

theorem step42140 : Forces 15 137 18 [1,3,11,0,6,12,10,13,8,16,9,17,5,2] [] Required := by
  refine collision 8 10 11 14 24 ?_
  decide +kernel

theorem step40668 : Forces 15 137 17 [1,3,11,0,6,12,10,13,8,16,9,0,5,2] [] Required := by
  refine splitGap ?_ step42138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40669 : Forces 15 137 17 [1,3,11,0,6,12,10,13,8,0,9,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step38829 : Forces 15 137 16 [1,3,11,0,6,12,10,13,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step40666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40668⟩, True.intro⟩, step40669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36006 : Forces 15 137 15 [1,3,11,0,6,12,10,13,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38829
  decide +kernel

theorem step29989 : Forces 15 137 14 [1,3,11,0,6,12,10,13,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36006
  decide +kernel

theorem step29990 : Forces 15 137 14 [1,3,11,0,6,12,10,0,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step29991 : Forces 15 137 14 [1,3,11,0,6,12,10,0,8,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step19866 : Forces 15 137 13 [1,3,11,0,6,12,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29989⟩, True.intro⟩, step29990⟩, True.intro⟩, step29991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29992 : Forces 15 137 14 [1,3,11,0,6,0,10,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29993 : Forces 15 137 14 [1,3,11,13,6,0,10,12,8,0,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step40670 : Forces 15 137 17 [1,3,11,0,6,13,10,12,8,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40671 : Forces 15 137 17 [1,3,11,16,6,13,10,12,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step42141 : Forces 15 137 18 [1,3,11,0,6,13,10,12,8,16,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42142 : Forces 15 137 18 [1,3,11,17,6,13,10,12,8,16,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 36 ?_
  decide +kernel

theorem step42143 : Forces 15 137 18 [1,3,11,0,6,13,10,12,8,16,9,17,5,2] [] Required := by
  refine collision 8 10 11 14 24 ?_
  decide +kernel

theorem step40672 : Forces 15 137 17 [1,3,11,0,6,13,10,12,8,16,9,0,5,2] [] Required := by
  refine splitGap ?_ step42141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40673 : Forces 15 137 17 [1,3,11,0,6,13,10,12,8,0,9,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step38830 : Forces 15 137 16 [1,3,11,0,6,13,10,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step40670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40672⟩, True.intro⟩, step40673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36007 : Forces 15 137 15 [1,3,11,0,6,13,10,12,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38830
  decide +kernel

theorem step29994 : Forces 15 137 14 [1,3,11,0,6,13,10,12,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36007
  decide +kernel

theorem step29995 : Forces 15 137 14 [1,3,11,0,6,0,10,12,8,13,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step29996 : Forces 15 137 14 [1,3,11,0,6,0,10,12,8,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step19867 : Forces 15 137 13 [1,3,11,0,6,0,10,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29993⟩, True.intro⟩, step29994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29995⟩, True.intro⟩, step29996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19868 : Forces 15 137 13 [1,3,11,0,6,0,10,0,8,12,9,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19869 : Forces 15 137 13 [1,3,11,0,6,0,10,0,8,0,9,12,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d31492e520e4c831478c41852082902),(454,p 0x172d49264a0e3c731458841842082102),(455,p 0x5cb524992838f1cc5162106),(454,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10506 : Forces 15 137 12 [1,3,11,0,6,0,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19865⟩, True.intro⟩, step19866⟩, True.intro⟩, step19867⟩, True.intro⟩, step19868⟩, True.intro⟩, step19869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10507 : Forces 15 137 12 [1,3,0,11,6,0,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d31492e520e4c8314398834518828c2),(257,p 0xe9cc5992d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19870 : Forces 15 137 13 [1,3,0,0,6,11,10,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step29997 : Forces 15 137 14 [1,3,12,0,6,11,10,0,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step29998 : Forces 15 137 14 [1,3,12,13,6,11,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step29999 : Forces 15 137 14 [1,3,12,0,6,11,10,13,8,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step30000 : Forces 15 137 14 [1,3,12,0,6,11,10,0,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step30001 : Forces 15 137 14 [1,3,12,0,6,11,10,0,8,0,9,13,5,2] [] Required := by
  refine collision 4 7 10 13 27 ?_
  decide +kernel

theorem step19871 : Forces 15 137 13 [1,3,12,0,6,11,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29999⟩, True.intro⟩, step30000⟩, True.intro⟩, step30001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19872 : Forces 15 137 13 [1,3,0,12,6,11,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x3a731674e524b96838a4184a0a34618830c2),(91,p 0x3a731674c524b9683894184a0a34618830c2),(91,p 0x3a731674c524b948389418420a34518828c2),(363,p 0x3a731674b524b928389418420a2c518828c2),(91,p 0x1d398b2e5a9254941c420c24418820c2),(273,p 0x1d398b2e5a924c941c420c24418820c2),(91,p 0x1d398b2e5a924c941c420c24318818c2)] ?_
  decide +kernel

theorem step30002 : Forces 15 137 14 [1,3,0,0,6,11,10,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step30003 : Forces 15 137 14 [1,3,13,0,6,11,10,12,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step30004 : Forces 15 137 14 [1,3,0,13,6,11,10,12,8,0,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step30005 : Forces 15 137 14 [1,3,0,0,6,11,10,12,8,13,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step30006 : Forces 15 137 14 [1,3,0,0,6,11,10,12,8,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step19873 : Forces 15 137 13 [1,3,0,0,6,11,10,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30003⟩, step30004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30005⟩, True.intro⟩, step30006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19874 : Forces 15 137 13 [1,3,0,0,6,11,10,0,8,12,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step19875 : Forces 15 137 13 [1,3,0,0,6,11,10,0,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step10508 : Forces 15 137 12 [1,3,0,0,6,11,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19871⟩, step19872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19873⟩, True.intro⟩, step19874⟩, True.intro⟩, step19875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19876 : Forces 15 137 13 [1,3,0,0,6,0,10,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step30007 : Forces 15 137 14 [1,3,12,0,6,0,10,11,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30008 : Forces 15 137 14 [1,3,12,13,6,0,10,11,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step30009 : Forces 15 137 14 [1,3,12,0,6,13,10,11,8,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step30010 : Forces 15 137 14 [1,3,12,0,6,0,10,11,8,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30011 : Forces 15 137 14 [1,3,12,0,6,0,10,11,8,0,9,13,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step19877 : Forces 15 137 13 [1,3,12,0,6,0,10,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30008⟩, True.intro⟩, step30009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30010⟩, True.intro⟩, step30011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19878 : Forces 15 137 13 [1,3,0,12,6,0,10,11,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step30012 : Forces 15 137 14 [1,3,0,0,6,12,10,11,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step36008 : Forces 15 137 15 [1,3,13,0,6,12,10,11,8,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36009 : Forces 15 137 15 [1,3,13,14,6,12,10,11,8,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 33 ?_
  decide +kernel

theorem step36010 : Forces 15 137 15 [1,3,13,0,6,12,10,11,8,14,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step36011 : Forces 15 137 15 [1,3,13,0,6,12,10,11,8,0,9,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step30013 : Forces 15 137 14 [1,3,13,0,6,12,10,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step36008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36010⟩, True.intro⟩, step36011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30014 : Forces 15 137 14 [1,3,0,13,6,12,10,11,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step30015 : Forces 15 137 14 [1,3,0,0,6,12,10,11,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step30016 : Forces 15 137 14 [1,3,0,0,6,12,10,11,8,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step19879 : Forces 15 137 13 [1,3,0,0,6,12,10,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30013⟩, step30014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30015⟩, True.intro⟩, step30016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19880 : Forces 15 137 13 [1,3,0,0,6,0,10,11,8,12,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step19881 : Forces 15 137 13 [1,3,0,0,6,0,10,11,8,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10509 : Forces 15 137 12 [1,3,0,0,6,0,10,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19877⟩, step19878⟩, True.intro⟩, step19879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19880⟩, True.intro⟩, step19881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10510 : Forces 15 137 12 [1,3,0,0,6,0,10,0,8,11,9,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step10511 : Forces 15 137 12 [1,3,0,0,6,0,10,0,8,0,9,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a629254a41c990628f2c518828c2),(1,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4742 : Forces 15 137 11 [1,3,0,0,6,0,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step10505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10506⟩, step10507⟩, True.intro⟩, step10508⟩, True.intro⟩, step10509⟩, True.intro⟩, step10510⟩, True.intro⟩, step10511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10512 : Forces 15 137 12 [1,3,0,0,6,0,0,10,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step19882 : Forces 15 137 13 [1,3,11,0,6,0,0,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step19883 : Forces 15 137 13 [1,3,11,12,6,0,0,10,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step19884 : Forces 15 137 13 [1,3,11,0,6,12,0,10,8,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step30017 : Forces 15 137 14 [1,3,11,0,6,0,12,10,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30018 : Forces 15 137 14 [1,3,11,13,6,0,12,10,8,0,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step40674 : Forces 15 137 17 [1,3,11,0,6,13,12,10,8,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40675 : Forces 15 137 17 [1,3,11,16,6,13,12,10,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step40676 : Forces 15 137 17 [1,3,11,0,6,13,12,10,8,16,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step40677 : Forces 15 137 17 [1,3,11,0,6,13,12,10,8,0,9,16,5,2] [] Required := by
  refine collision 6 9 10 13 30 ?_
  decide +kernel

theorem step38831 : Forces 15 137 16 [1,3,11,0,6,13,12,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step40674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40676⟩, True.intro⟩, step40677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36012 : Forces 15 137 15 [1,3,11,0,6,13,12,10,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38831
  decide +kernel

theorem step30019 : Forces 15 137 14 [1,3,11,0,6,13,12,10,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36012
  decide +kernel

theorem step30020 : Forces 15 137 14 [1,3,11,0,6,0,12,10,8,13,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step30021 : Forces 15 137 14 [1,3,11,0,6,0,12,10,8,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step19885 : Forces 15 137 13 [1,3,11,0,6,0,12,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30018⟩, True.intro⟩, step30019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30020⟩, True.intro⟩, step30021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19886 : Forces 15 137 13 [1,3,11,0,6,0,0,10,8,12,9,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x74e62c7314398918c41754931478c41862083102),(1,p 0x3a7316398a18c4954c931478c41852082902),(1,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step19887 : Forces 15 137 13 [1,3,11,0,6,0,0,10,8,0,9,12,5,2] [] Required := by
  refine priced 9999 [(588,p 0x192d4914a41344831468a41852082902),(1765,p 0xb94a4913463142908),(1176,p 0x14a5113463142108)] ?_
  decide +kernel

theorem step10513 : Forces 15 137 12 [1,3,11,0,6,0,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19883⟩, True.intro⟩, step19884⟩, step19885⟩, True.intro⟩, True.intro⟩, step19886⟩, True.intro⟩, step19887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10514 : Forces 15 137 12 [1,3,0,11,6,0,0,10,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d314916a4154c8314398834518828c2),(257,p 0xe9cc5992d4914a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step19888 : Forces 15 137 13 [1,3,0,0,6,11,0,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step30022 : Forces 15 137 14 [1,3,12,0,6,11,0,10,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30023 : Forces 15 137 14 [1,3,12,13,6,11,0,10,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step36013 : Forces 15 137 15 [1,3,12,0,6,11,13,10,8,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36014 : Forces 15 137 15 [1,3,12,14,6,11,13,10,8,0,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step36015 : Forces 15 137 15 [1,3,12,0,6,11,13,10,8,14,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step36016 : Forces 15 137 15 [1,3,12,0,6,11,13,10,8,0,9,14,5,2] [] Required := by
  refine collision 4 7 10 14 30 ?_
  decide +kernel

theorem step30024 : Forces 15 137 14 [1,3,12,0,6,11,13,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step36013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36015⟩, True.intro⟩, step36016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30025 : Forces 15 137 14 [1,3,12,0,6,11,0,10,8,13,9,0,5,2] [] Required := by
  refine priced 23 [(1,p 0x3a7316398a1cc48c620b94730939488c41862083102),(1,p 0x1d398b1cc50c624a92730839468a41852082902)] ?_
  decide +kernel

theorem step30026 : Forces 15 137 14 [1,3,12,0,6,11,0,10,8,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step19889 : Forces 15 137 13 [1,3,12,0,6,11,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30023⟩, True.intro⟩, True.intro⟩, step30024⟩, True.intro⟩, True.intro⟩, step30025⟩, True.intro⟩, step30026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19890 : Forces 15 137 13 [1,3,0,12,6,11,0,10,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step30027 : Forces 15 137 14 [1,3,0,0,6,11,12,10,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step30028 : Forces 15 137 14 [1,3,13,0,6,11,12,10,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step30029 : Forces 15 137 14 [1,3,0,13,6,11,12,10,8,0,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step30030 : Forces 15 137 14 [1,3,0,0,6,11,12,10,8,13,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step30031 : Forces 15 137 14 [1,3,0,0,6,11,12,10,8,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step19891 : Forces 15 137 13 [1,3,0,0,6,11,12,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30028⟩, step30029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30030⟩, True.intro⟩, step30031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19892 : Forces 15 137 13 [1,3,0,0,6,11,0,10,8,12,9,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step19893 : Forces 15 137 13 [1,3,0,0,6,11,0,10,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step10515 : Forces 15 137 12 [1,3,0,0,6,11,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19889⟩, step19890⟩, True.intro⟩, True.intro⟩, step19891⟩, True.intro⟩, True.intro⟩, step19892⟩, True.intro⟩, step19893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19894 : Forces 15 137 13 [1,3,0,0,6,0,11,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step30032 : Forces 15 137 14 [1,3,12,0,6,0,11,10,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30033 : Forces 15 137 14 [1,3,12,13,6,0,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step36017 : Forces 15 137 15 [1,3,12,0,6,13,11,10,8,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36018 : Forces 15 137 15 [1,3,12,14,6,13,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step36019 : Forces 15 137 15 [1,3,12,0,6,13,11,10,8,14,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d398b1cc50c62478a41852082902)] ?_
  decide +kernel

theorem step36020 : Forces 15 137 15 [1,3,12,0,6,13,11,10,8,0,9,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step30034 : Forces 15 137 14 [1,3,12,0,6,13,11,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step36017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36019⟩, True.intro⟩, step36020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30035 : Forces 15 137 14 [1,3,12,0,6,0,11,10,8,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30036 : Forces 15 137 14 [1,3,12,0,6,0,11,10,8,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step19895 : Forces 15 137 13 [1,3,12,0,6,0,11,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30033⟩, True.intro⟩, step30034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30035⟩, True.intro⟩, step30036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19896 : Forces 15 137 13 [1,3,0,12,6,0,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step19897 : Forces 15 137 13 [1,3,0,0,6,12,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step19898 : Forces 15 137 13 [1,3,0,0,6,0,11,10,8,12,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step19899 : Forces 15 137 13 [1,3,0,0,6,0,11,10,8,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step10516 : Forces 15 137 12 [1,3,0,0,6,0,11,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19895⟩, step19896⟩, True.intro⟩, step19897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19898⟩, True.intro⟩, step19899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10517 : Forces 15 137 12 [1,3,0,0,6,0,0,10,8,11,9,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0xe9cc58e628731239882ea94628f34618830c2),(571,p 0x74e62c731431892a990628f34518828c2)] ?_
  decide +kernel

theorem step10518 : Forces 15 137 12 [1,3,0,0,6,0,0,10,8,0,9,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4743 : Forces 15 137 11 [1,3,0,0,6,0,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step10512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10513⟩, step10514⟩, True.intro⟩, step10515⟩, step10516⟩, True.intro⟩, True.intro⟩, step10517⟩, True.intro⟩, step10518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4744 : Forces 15 137 11 [1,3,0,0,6,0,0,0,8,10,9,0,5,2] [] Required := by
  refine priced 10000 [(253,p 0x1d398b1cc50e624baea94628f34618830c2),(127,p 0x1d398b1cc50e624baa992628f34518828c2),(190,p 0x1d398b1cc50e624baa990628f34518828c2),(189,p 0x1d398b1cc50c624baa990628f34518828c2),(127,p 0x1d398b1cc50c624baa990628d2c518828c2)] ?_
  decide +kernel

theorem step4745 : Forces 15 137 11 [1,3,0,0,6,0,0,0,8,0,9,10,5,2] [] Required := by
  refine priced 5001 [(294,p 0x74d524baa992628f34518828c2),(131,p 0x64b524aa688e628d2c518828c2),(98,p 0x5ca5249a678e628b1c318818c2),(98,p 0x5ca5249a278c628b1c318818c2),(98,p 0xa5289a268c628b1c318818c2)] ?_
  decide +kernel

theorem step2272 : Forces 15 137 10 [1,3,0,0,6,0,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step4738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4739⟩, step4740⟩, True.intro⟩, step4741⟩, step4742⟩, step4743⟩, True.intro⟩, step4744⟩, True.intro⟩, step4745⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
