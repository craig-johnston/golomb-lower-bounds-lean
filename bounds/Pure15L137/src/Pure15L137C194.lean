import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6042 : Forces 15 137 11 [1,3,0,0,9,0,0,0,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa990628f34518828c2),(2,p 0x3a73165cb524aa688e628d24418820c2),(2,p 0x731854a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step13949 : Forces 15 137 12 [1,3,10,0,9,0,0,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d54c831478c41852082902),(2,p 0x1d398b2e5a9255344731468841842082102),(2,p 0x398c2a52924d13c63142108)] ?_
  decide +kernel

theorem step13950 : Forces 15 137 12 [1,3,10,11,9,0,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa99062873103186),(2,p 0x1d398b2e5a925534473143188),(2,p 0x1cc61529492689e318a)] ?_
  decide +kernel

theorem step13951 : Forces 15 137 12 [1,3,10,0,9,11,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cc59d39492ea92730939478c41862083102),(769,p 0x318c2239ce),(770,p 0x2239ce)] ?_
  decide +kernel

theorem step24826 : Forces 15 137 13 [1,3,10,0,9,0,11,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step24827 : Forces 15 137 13 [1,3,10,12,9,0,11,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39823 : Forces 15 137 16 [1,3,10,0,9,12,11,0,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39824 : Forces 15 137 16 [1,3,10,15,9,12,11,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step39825 : Forces 15 137 16 [1,3,10,0,9,12,11,15,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step39826 : Forces 15 137 16 [1,3,10,0,9,12,11,0,6,15,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step39827 : Forces 15 137 16 [1,3,10,0,9,12,11,0,6,0,8,15,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step37218 : Forces 15 137 15 [1,3,10,0,9,12,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39825⟩, True.intro⟩, step39826⟩, True.intro⟩, step39827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32905 : Forces 15 137 14 [1,3,10,0,9,12,11,0,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37218
  decide +kernel

theorem step24828 : Forces 15 137 13 [1,3,10,0,9,12,11,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32905
  decide +kernel

theorem step24829 : Forces 15 137 13 [1,3,10,0,9,0,11,12,6,0,8,0,5,2] [] Required := by
  refine priced 10000 [(444,p 0x74e62ce98a48b520528e4c831468a41852082902),(223,p 0x74e62cc96a48b520528e4c831468a41852082902),(666,p 0x3a73165cb524529044731458a41842082102),(1334,p 0x318c)] ?_
  decide +kernel

theorem step24830 : Forces 15 137 13 [1,3,10,0,9,0,11,0,6,12,8,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24831 : Forces 15 137 13 [1,3,10,0,9,0,11,0,6,0,8,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step13952 : Forces 15 137 12 [1,3,10,0,9,0,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24827⟩, True.intro⟩, step24828⟩, True.intro⟩, step24829⟩, True.intro⟩, step24830⟩, True.intro⟩, step24831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24832 : Forces 15 137 13 [1,3,10,0,9,0,0,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step24833 : Forces 15 137 13 [1,3,10,12,9,0,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step39828 : Forces 15 137 16 [1,3,10,0,9,12,0,11,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39829 : Forces 15 137 16 [1,3,10,15,9,12,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41421 : Forces 15 137 17 [1,3,10,0,9,12,15,11,6,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41422 : Forces 15 137 17 [1,3,10,16,9,12,15,11,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step41423 : Forces 15 137 17 [1,3,10,0,9,12,15,11,6,16,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e62478c41862083102)] ?_
  decide +kernel

theorem step41424 : Forces 15 137 17 [1,3,10,0,9,12,15,11,6,0,8,16,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step39830 : Forces 15 137 16 [1,3,10,0,9,12,15,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step41421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41423⟩, True.intro⟩, step41424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39831 : Forces 15 137 16 [1,3,10,0,9,12,0,11,6,15,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step41425 : Forces 15 137 17 [1,3,10,0,9,12,0,11,6,0,8,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe98a48b520a92730839478c41852082902),(2,p 0xb96a48a520990730739468841842082102),(2,p 0x2a52924473982108)] ?_
  decide +kernel

theorem step41426 : Forces 15 137 17 [1,3,10,16,9,12,0,11,6,0,8,15,5,2] [] Required := by
  refine collision 0 4 10 14 30 ?_
  decide +kernel

theorem step41427 : Forces 15 137 17 [1,3,10,0,9,12,16,11,6,0,8,15,5,2] [] Required := by
  refine collision 5 7 10 13 28 ?_
  decide +kernel

theorem step41428 : Forces 15 137 17 [1,3,10,0,9,12,0,11,6,16,8,15,5,2] [] Required := by
  refine collision 8 10 11 14 22 ?_
  decide +kernel

theorem step39832 : Forces 15 137 16 [1,3,10,0,9,12,0,11,6,0,8,15,5,2] [] Required := by
  refine splitGap ?_ step41425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41426⟩, True.intro⟩, True.intro⟩, step41427⟩, True.intro⟩, True.intro⟩, step41428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37219 : Forces 15 137 15 [1,3,10,0,9,12,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39829⟩, True.intro⟩, True.intro⟩, step39830⟩, True.intro⟩, True.intro⟩, step39831⟩, True.intro⟩, step39832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32906 : Forces 15 137 14 [1,3,10,0,9,12,0,11,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37219
  decide +kernel

theorem step24834 : Forces 15 137 13 [1,3,10,0,9,12,0,11,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32906
  decide +kernel

theorem step24835 : Forces 15 137 13 [1,3,10,0,9,0,12,11,6,0,8,0,5,2] [] Required := by
  refine priced 10000 [(444,p 0x74e62ce98a48b520528e4c831468a41852082902),(223,p 0x74e62cc96a48b520528e4c831468a41852082902),(666,p 0x3a73165cb524529044731458a41842082102),(1334,p 0x318c)] ?_
  decide +kernel

theorem step24836 : Forces 15 137 13 [1,3,10,0,9,0,0,11,6,12,8,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c7314398918c41754931478c41862083102),(217,p 0x3a7316398a18c4954c831478c41852082902),(218,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step24837 : Forces 15 137 13 [1,3,10,0,9,0,0,11,6,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step13953 : Forces 15 137 12 [1,3,10,0,9,0,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24833⟩, True.intro⟩, step24834⟩, step24835⟩, True.intro⟩, True.intro⟩, step24836⟩, True.intro⟩, step24837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13954 : Forces 15 137 12 [1,3,10,0,9,0,0,0,6,11,8,0,5,2] [] Required := by
  refine priced 10000 [(467,p 0xe9cc58e628731265754931478c41862083102),(94,p 0xe9cc58e62873125d54c831478c41852082902),(187,p 0xe9cc58e62863125d54c831478c41852082902),(93,p 0xe9cc58e62863125d344731468a41852082902),(94,p 0x1e318c)] ?_
  decide +kernel

theorem step13955 : Forces 15 137 12 [1,3,10,0,9,0,0,0,6,0,8,11,5,2] [] Required := by
  refine priced 10002 [(417,p 0x3a62925d344731468a41852082902),(833,p 0x2e5a924d33c631458a41842082102),(1250,p 0x2a52924d13c63142108)] ?_
  decide +kernel

theorem step6043 : Forces 15 137 11 [1,3,10,0,9,0,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13950⟩, True.intro⟩, step13951⟩, step13952⟩, step13953⟩, True.intro⟩, step13954⟩, True.intro⟩, step13955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6044 : Forces 15 137 11 [1,3,0,10,9,0,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b3662925d34c831439882c518828c2)] ?_
  decide +kernel

theorem step13956 : Forces 15 137 12 [1,3,0,0,9,10,0,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step24838 : Forces 15 137 13 [1,3,11,0,9,10,0,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step24839 : Forces 15 137 13 [1,3,11,12,9,10,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step32907 : Forces 15 137 14 [1,3,11,0,9,10,12,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32908 : Forces 15 137 14 [1,3,11,13,9,10,12,0,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step32909 : Forces 15 137 14 [1,3,11,0,9,10,12,13,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32910 : Forces 15 137 14 [1,3,11,0,9,10,12,0,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32911 : Forces 15 137 14 [1,3,11,0,9,10,12,0,6,0,8,13,5,2] [] Required := by
  refine priced 9998 [(526,p 0xe9ca497290712830941478c41862083102),(1053,p 0xb94a4932507162106)] ?_
  decide +kernel

theorem step24840 : Forces 15 137 13 [1,3,11,0,9,10,12,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32909⟩, True.intro⟩, step32910⟩, True.intro⟩, step32911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32912 : Forces 15 137 14 [1,3,11,0,9,10,0,12,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32913 : Forces 15 137 14 [1,3,11,13,9,10,0,12,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41429 : Forces 15 137 17 [1,3,11,0,9,10,13,12,6,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41430 : Forces 15 137 17 [1,3,11,16,9,10,13,12,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step41431 : Forces 15 137 17 [1,3,11,0,9,10,13,12,6,16,8,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x1d398b1cc50e62478c41862083102),(323,p 0xe9cc58c62858841842082102)] ?_
  decide +kernel

theorem step41432 : Forces 15 137 17 [1,3,11,0,9,10,13,12,6,0,8,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step39833 : Forces 15 137 16 [1,3,11,0,9,10,13,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step41429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41431⟩, True.intro⟩, step41432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37220 : Forces 15 137 15 [1,3,11,0,9,10,13,12,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39833
  decide +kernel

theorem step32914 : Forces 15 137 14 [1,3,11,0,9,10,13,12,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37220
  decide +kernel

theorem step32915 : Forces 15 137 14 [1,3,11,0,9,10,0,12,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32916 : Forces 15 137 14 [1,3,11,0,9,10,0,12,6,0,8,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step24841 : Forces 15 137 13 [1,3,11,0,9,10,0,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32913⟩, True.intro⟩, True.intro⟩, step32914⟩, True.intro⟩, True.intro⟩, step32915⟩, True.intro⟩, step32916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24842 : Forces 15 137 13 [1,3,11,0,9,10,0,0,6,12,8,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62c731439892ea92730939478c41862083102),(370,p 0x1cc6134473982108)] ?_
  decide +kernel

theorem step24843 : Forces 15 137 13 [1,3,11,0,9,10,0,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13957 : Forces 15 137 12 [1,3,11,0,9,10,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24839⟩, True.intro⟩, True.intro⟩, step24840⟩, step24841⟩, True.intro⟩, step24842⟩, True.intro⟩, step24843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13958 : Forces 15 137 12 [1,3,0,11,9,10,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc59d39492ea92730939441c834618830c2),(222,p 0xe9cc5992d492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step24844 : Forces 15 137 13 [1,3,0,0,9,10,11,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32917 : Forces 15 137 14 [1,3,12,0,9,10,11,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32918 : Forces 15 137 14 [1,3,12,13,9,10,11,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32919 : Forces 15 137 14 [1,3,12,0,9,10,11,13,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32920 : Forces 15 137 14 [1,3,12,0,9,10,11,0,6,13,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step32921 : Forces 15 137 14 [1,3,12,0,9,10,11,0,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step24845 : Forces 15 137 13 [1,3,12,0,9,10,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32919⟩, True.intro⟩, step32920⟩, True.intro⟩, step32921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24846 : Forces 15 137 13 [1,3,0,12,9,10,11,0,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step32922 : Forces 15 137 14 [1,3,0,0,9,10,11,12,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step37221 : Forces 15 137 15 [1,3,13,0,9,10,11,12,6,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37222 : Forces 15 137 15 [1,3,13,14,9,10,11,12,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step37223 : Forces 15 137 15 [1,3,13,0,9,10,11,12,6,14,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step37224 : Forces 15 137 15 [1,3,13,0,9,10,11,12,6,0,8,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step32923 : Forces 15 137 14 [1,3,13,0,9,10,11,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step37221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37223⟩, True.intro⟩, step37224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32924 : Forces 15 137 14 [1,3,0,13,9,10,11,12,6,0,8,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step32925 : Forces 15 137 14 [1,3,0,0,9,10,11,12,6,13,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step32926 : Forces 15 137 14 [1,3,0,0,9,10,11,12,6,0,8,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step24847 : Forces 15 137 13 [1,3,0,0,9,10,11,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32923⟩, step32924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32925⟩, True.intro⟩, step32926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24848 : Forces 15 137 13 [1,3,0,0,9,10,11,0,6,12,8,0,5,2] [] Required := by
  refine priced 40 [(3,p 0x74e62c731439892e5a0e290612828f34618830c2),(1,p 0x1d318b1084091c318818c2)] ?_
  decide +kernel

theorem step24849 : Forces 15 137 13 [1,3,0,0,9,10,11,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13959 : Forces 15 137 12 [1,3,0,0,9,10,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24845⟩, step24846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24847⟩, True.intro⟩, step24848⟩, True.intro⟩, step24849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24850 : Forces 15 137 13 [1,3,0,0,9,10,0,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32927 : Forces 15 137 14 [1,3,12,0,9,10,0,11,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32928 : Forces 15 137 14 [1,3,12,13,9,10,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step37225 : Forces 15 137 15 [1,3,12,0,9,10,13,11,6,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37226 : Forces 15 137 15 [1,3,12,14,9,10,13,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step37227 : Forces 15 137 15 [1,3,12,0,9,10,13,11,6,14,8,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x1d398b1cc50e62478c41862083102),(323,p 0xe9cc58c62858841842082102)] ?_
  decide +kernel

theorem step37228 : Forces 15 137 15 [1,3,12,0,9,10,13,11,6,0,8,14,5,2] [] Required := by
  refine collision 4 6 11 13 19 ?_
  decide +kernel

theorem step32929 : Forces 15 137 14 [1,3,12,0,9,10,13,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step37225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37227⟩, True.intro⟩, step37228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32930 : Forces 15 137 14 [1,3,12,0,9,10,0,11,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32931 : Forces 15 137 14 [1,3,12,0,9,10,0,11,6,0,8,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step24851 : Forces 15 137 13 [1,3,12,0,9,10,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32928⟩, True.intro⟩, True.intro⟩, step32929⟩, True.intro⟩, True.intro⟩, step32930⟩, True.intro⟩, step32931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24852 : Forces 15 137 13 [1,3,0,12,9,10,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step32932 : Forces 15 137 14 [1,3,0,0,9,10,12,11,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step32933 : Forces 15 137 14 [1,3,13,0,9,10,12,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step32934 : Forces 15 137 14 [1,3,0,13,9,10,12,11,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step32935 : Forces 15 137 14 [1,3,0,0,9,10,12,11,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32936 : Forces 15 137 14 [1,3,0,0,9,10,12,11,6,0,8,13,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3a72922d4814a38f2c518828c2),(1191,p 0x172d4914a40d24418820c2),(238,p 0xb96a48b1c318818c2)] ?_
  decide +kernel

theorem step24853 : Forces 15 137 13 [1,3,0,0,9,10,12,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32933⟩, step32934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32935⟩, True.intro⟩, step32936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24854 : Forces 15 137 13 [1,3,0,0,9,10,0,11,6,12,8,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step24855 : Forces 15 137 13 [1,3,0,0,9,10,0,11,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13960 : Forces 15 137 12 [1,3,0,0,9,10,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24851⟩, step24852⟩, True.intro⟩, True.intro⟩, step24853⟩, True.intro⟩, True.intro⟩, step24854⟩, True.intro⟩, step24855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13961 : Forces 15 137 12 [1,3,0,0,9,10,0,0,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step13962 : Forces 15 137 12 [1,3,0,0,9,10,0,0,6,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step6045 : Forces 15 137 11 [1,3,0,0,9,10,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13957⟩, step13958⟩, True.intro⟩, True.intro⟩, step13959⟩, step13960⟩, True.intro⟩, step13961⟩, True.intro⟩, step13962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13963 : Forces 15 137 12 [1,3,0,0,9,0,10,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24856 : Forces 15 137 13 [1,3,11,0,9,0,10,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step24857 : Forces 15 137 13 [1,3,11,12,9,0,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step32937 : Forces 15 137 14 [1,3,11,0,9,12,10,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32938 : Forces 15 137 14 [1,3,11,13,9,12,10,0,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step41433 : Forces 15 137 17 [1,3,11,0,9,12,10,13,6,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41434 : Forces 15 137 17 [1,3,11,16,9,12,10,13,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step41435 : Forces 15 137 17 [1,3,11,0,9,12,10,13,6,16,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step41436 : Forces 15 137 17 [1,3,11,0,9,12,10,13,6,0,8,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step39834 : Forces 15 137 16 [1,3,11,0,9,12,10,13,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step41433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41435⟩, True.intro⟩, step41436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37229 : Forces 15 137 15 [1,3,11,0,9,12,10,13,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39834
  decide +kernel

theorem step32939 : Forces 15 137 14 [1,3,11,0,9,12,10,13,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37229
  decide +kernel

theorem step32940 : Forces 15 137 14 [1,3,11,0,9,12,10,0,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step32941 : Forces 15 137 14 [1,3,11,0,9,12,10,0,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step24858 : Forces 15 137 13 [1,3,11,0,9,12,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32939⟩, True.intro⟩, step32940⟩, True.intro⟩, step32941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32942 : Forces 15 137 14 [1,3,11,0,9,0,10,12,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step32943 : Forces 15 137 14 [1,3,11,13,9,0,10,12,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step32944 : Forces 15 137 14 [1,3,11,0,9,13,10,12,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step32945 : Forces 15 137 14 [1,3,11,0,9,0,10,12,6,13,8,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step32946 : Forces 15 137 14 [1,3,11,0,9,0,10,12,6,0,8,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step24859 : Forces 15 137 13 [1,3,11,0,9,0,10,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32943⟩, True.intro⟩, step32944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32945⟩, True.intro⟩, step32946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24860 : Forces 15 137 13 [1,3,11,0,9,0,10,0,6,12,8,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24861 : Forces 15 137 13 [1,3,11,0,9,0,10,0,6,0,8,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step13964 : Forces 15 137 12 [1,3,11,0,9,0,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24857⟩, True.intro⟩, step24858⟩, True.intro⟩, step24859⟩, True.intro⟩, step24860⟩, True.intro⟩, step24861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13965 : Forces 15 137 12 [1,3,0,11,9,0,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0xe9cc59d31492e520e4c9314398834518828c2),(232,p 0xe9cc59d31492e520e4c931439882c518828c2),(233,p 0xe9cc59d31492e520e4c831439882c518828c2),(232,p 0xe9cc5992d492a4a0e4c731439882c518828c2),(233,p 0xe9cc5972d49264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step24862 : Forces 15 137 13 [1,3,0,0,9,11,10,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32947 : Forces 15 137 14 [1,3,12,0,9,11,10,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32948 : Forces 15 137 14 [1,3,12,13,9,11,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step37230 : Forces 15 137 15 [1,3,12,0,9,11,10,13,6,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37231 : Forces 15 137 15 [1,3,12,14,9,11,10,13,6,0,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step37232 : Forces 15 137 15 [1,3,12,0,9,11,10,13,6,14,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step37233 : Forces 15 137 15 [1,3,12,0,9,11,10,13,6,0,8,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step32949 : Forces 15 137 14 [1,3,12,0,9,11,10,13,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step37230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37232⟩, True.intro⟩, step37233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32950 : Forces 15 137 14 [1,3,12,0,9,11,10,0,6,13,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step32951 : Forces 15 137 14 [1,3,12,0,9,11,10,0,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24863 : Forces 15 137 13 [1,3,12,0,9,11,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32949⟩, True.intro⟩, step32950⟩, True.intro⟩, step32951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24864 : Forces 15 137 13 [1,3,0,12,9,11,10,0,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step32952 : Forces 15 137 14 [1,3,0,0,9,11,10,12,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step37234 : Forces 15 137 15 [1,3,13,0,9,11,10,12,6,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37235 : Forces 15 137 15 [1,3,13,14,9,11,10,12,6,0,8,0,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step37236 : Forces 15 137 15 [1,3,13,0,9,11,10,12,6,14,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step37237 : Forces 15 137 15 [1,3,13,0,9,11,10,12,6,0,8,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step32953 : Forces 15 137 14 [1,3,13,0,9,11,10,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step37234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37236⟩, True.intro⟩, step37237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32954 : Forces 15 137 14 [1,3,0,13,9,11,10,12,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step32955 : Forces 15 137 14 [1,3,0,0,9,11,10,12,6,13,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step32956 : Forces 15 137 14 [1,3,0,0,9,11,10,12,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24865 : Forces 15 137 13 [1,3,0,0,9,11,10,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32953⟩, step32954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32955⟩, True.intro⟩, step32956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24866 : Forces 15 137 13 [1,3,0,0,9,11,10,0,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step24867 : Forces 15 137 13 [1,3,0,0,9,11,10,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step13966 : Forces 15 137 12 [1,3,0,0,9,11,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24863⟩, step24864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24865⟩, True.intro⟩, step24866⟩, True.intro⟩, step24867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24868 : Forces 15 137 13 [1,3,0,0,9,0,10,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step32957 : Forces 15 137 14 [1,3,12,0,9,0,10,11,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step32958 : Forces 15 137 14 [1,3,12,13,9,0,10,11,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x3a731674e5245a902d472a498a1cc40c61863083182),(91,p 0x3a731674c5245a902d4726498a1cc40c61863083182),(91,p 0xe9cc59d314916a40a51c99062873103186),(363,p 0x3a731674b5245a904c83143188),(91,p 0x3a73165cb52452904473143188),(364,p 0xe9cc5972d4922398a),(91,p 0x318c)] ?_
  decide +kernel

theorem step37238 : Forces 15 137 15 [1,3,12,0,9,13,10,11,6,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37239 : Forces 15 137 15 [1,3,12,14,9,13,10,11,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step37240 : Forces 15 137 15 [1,3,12,0,9,13,10,11,6,14,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step37241 : Forces 15 137 15 [1,3,12,0,9,13,10,11,6,0,8,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step32959 : Forces 15 137 14 [1,3,12,0,9,13,10,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step37238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37240⟩, True.intro⟩, step37241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32960 : Forces 15 137 14 [1,3,12,0,9,0,10,11,6,13,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step32961 : Forces 15 137 14 [1,3,12,0,9,0,10,11,6,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step24869 : Forces 15 137 13 [1,3,12,0,9,0,10,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32958⟩, True.intro⟩, step32959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32960⟩, True.intro⟩, step32961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24870 : Forces 15 137 13 [1,3,0,12,9,0,10,11,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step24871 : Forces 15 137 13 [1,3,0,0,9,12,10,11,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step24872 : Forces 15 137 13 [1,3,0,0,9,0,10,11,6,12,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624990628f34518828c2),(2,p 0x74e62c88e628d24418820c2),(2,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step24873 : Forces 15 137 13 [1,3,0,0,9,0,10,11,6,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step13967 : Forces 15 137 12 [1,3,0,0,9,0,10,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24869⟩, step24870⟩, True.intro⟩, step24871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24872⟩, True.intro⟩, step24873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13968 : Forces 15 137 12 [1,3,0,0,9,0,10,0,6,11,8,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step13969 : Forces 15 137 12 [1,3,0,0,9,0,10,0,6,0,8,11,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step6046 : Forces 15 137 11 [1,3,0,0,9,0,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13964⟩, step13965⟩, True.intro⟩, step13966⟩, True.intro⟩, step13967⟩, True.intro⟩, step13968⟩, True.intro⟩, step13969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13970 : Forces 15 137 12 [1,3,0,0,9,0,0,10,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step24874 : Forces 15 137 13 [1,3,11,0,9,0,0,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step24875 : Forces 15 137 13 [1,3,11,12,9,0,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step32962 : Forces 15 137 14 [1,3,11,0,9,12,0,10,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32963 : Forces 15 137 14 [1,3,11,13,9,12,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step42328 : Forces 15 137 18 [1,3,11,0,9,12,13,10,6,0,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step42329 : Forces 15 137 18 [1,3,11,17,9,12,13,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step42330 : Forces 15 137 18 [1,3,11,0,9,12,13,10,6,17,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step42331 : Forces 15 137 18 [1,3,11,0,9,12,13,10,6,0,8,17,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step41437 : Forces 15 137 17 [1,3,11,0,9,12,13,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42330⟩, True.intro⟩, step42331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39835 : Forces 15 137 16 [1,3,11,0,9,12,13,10,6,0,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step41437
  decide +kernel

theorem step37242 : Forces 15 137 15 [1,3,11,0,9,12,13,10,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39835
  decide +kernel

theorem step32964 : Forces 15 137 14 [1,3,11,0,9,12,13,10,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37242
  decide +kernel

theorem step32965 : Forces 15 137 14 [1,3,11,0,9,12,0,10,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step32966 : Forces 15 137 14 [1,3,11,0,9,12,0,10,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step24876 : Forces 15 137 13 [1,3,11,0,9,12,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32963⟩, True.intro⟩, True.intro⟩, step32964⟩, True.intro⟩, True.intro⟩, step32965⟩, True.intro⟩, step32966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24877 : Forces 15 137 13 [1,3,11,0,9,0,12,10,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x74e62ce98a48b520528e4c931468a41852082902),(476,p 0x74e62cc96a48b520528e4c831468a41852082902),(715,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step24878 : Forces 15 137 13 [1,3,11,0,9,0,0,10,6,12,8,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c7314398918c41754931478c41862083102),(217,p 0x3a7316398a18c4954c831478c41852082902),(218,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step24879 : Forces 15 137 13 [1,3,11,0,9,0,0,10,6,0,8,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step13971 : Forces 15 137 12 [1,3,11,0,9,0,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24875⟩, True.intro⟩, step24876⟩, step24877⟩, True.intro⟩, True.intro⟩, step24878⟩, True.intro⟩, step24879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13972 : Forces 15 137 12 [1,3,0,11,9,0,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step24880 : Forces 15 137 13 [1,3,0,0,9,11,0,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24881 : Forces 15 137 13 [1,3,12,0,9,11,0,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step24882 : Forces 15 137 13 [1,3,0,12,9,11,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step32967 : Forces 15 137 14 [1,3,0,0,9,11,12,10,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step32968 : Forces 15 137 14 [1,3,13,0,9,11,12,10,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step32969 : Forces 15 137 14 [1,3,0,13,9,11,12,10,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step32970 : Forces 15 137 14 [1,3,0,0,9,11,12,10,6,13,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c48f34518828c2),(2,p 0xe9cc58d24418820c2),(2,p 0x1cc6091c318818c2)] ?_
  decide +kernel

theorem step32971 : Forces 15 137 14 [1,3,0,0,9,11,12,10,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24883 : Forces 15 137 13 [1,3,0,0,9,11,12,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32968⟩, step32969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32970⟩, True.intro⟩, step32971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24884 : Forces 15 137 13 [1,3,0,0,9,11,0,10,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step24885 : Forces 15 137 13 [1,3,0,0,9,11,0,10,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step13973 : Forces 15 137 12 [1,3,0,0,9,11,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24881⟩, step24882⟩, True.intro⟩, True.intro⟩, step24883⟩, True.intro⟩, True.intro⟩, step24884⟩, True.intro⟩, step24885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24886 : Forces 15 137 13 [1,3,0,0,9,0,11,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step24887 : Forces 15 137 13 [1,3,12,0,9,0,11,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step24888 : Forces 15 137 13 [1,3,0,12,9,0,11,10,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step24889 : Forces 15 137 13 [1,3,0,0,9,12,11,10,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step24890 : Forces 15 137 13 [1,3,0,0,9,0,11,10,6,12,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624990628f34518828c2),(2,p 0x74e62c88e628d24418820c2),(2,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step24891 : Forces 15 137 13 [1,3,0,0,9,0,11,10,6,0,8,12,5,2] [] Required := by
  refine collision 6 9 10 14 27 ?_
  decide +kernel

theorem step13974 : Forces 15 137 12 [1,3,0,0,9,0,11,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24887⟩, step24888⟩, True.intro⟩, step24889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24890⟩, True.intro⟩, step24891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13975 : Forces 15 137 12 [1,3,0,0,9,0,0,10,6,11,8,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62c731439892ea92628f34618830c2),(91,p 0x74e62c731431892e992628f34618830c2),(91,p 0x74e62c731431892a990628f34518828c2),(363,p 0x3a7316398a26990628d2c518828c2),(91,p 0x1d398b2688e628d24418820c2),(273,p 0x1d398b2688e628b24418820c2),(91,p 0x1d398b2688e628b24318818c2),(91,p 0x318c)] ?_
  decide +kernel

theorem step13976 : Forces 15 137 12 [1,3,0,0,9,0,0,10,6,0,8,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step6047 : Forces 15 137 11 [1,3,0,0,9,0,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13971⟩, step13972⟩, True.intro⟩, step13973⟩, step13974⟩, True.intro⟩, True.intro⟩, step13975⟩, True.intro⟩, step13976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6048 : Forces 15 137 11 [1,3,0,0,9,0,0,0,6,10,8,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x1d398b1cc50e624baea92628f34618830c2),(416,p 0x1d398b1cc50e624baa990628f34518828c2)] ?_
  decide +kernel

theorem step6049 : Forces 15 137 11 [1,3,0,0,9,0,0,0,6,0,8,10,5,2] [] Required := by
  refine priced 10002 [(192,p 0x74e524baa992628f34618830c2),(193,p 0x74e524baa990628f2c518828c2),(769,p 0x5cb524aa688e628d24418820c2),(192,p 0x5ca5249a678c628b24318818c2),(192,p 0x5ca5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2556 : Forces 15 137 10 [1,3,0,0,9,0,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step6042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6043⟩, step6044⟩, True.intro⟩, step6045⟩, step6046⟩, step6047⟩, True.intro⟩, step6048⟩, True.intro⟩, step6049⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
