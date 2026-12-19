import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42743 : Forces 13 101 9 [1,0,0,0,7,4,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step151003 : Forces 13 101 11 [1,8,0,0,7,4,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step324854 : Forces 13 101 13 [1,8,10,0,7,4,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step324855 : Forces 13 101 13 [1,8,10,12,7,4,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step391539 : Forces 13 101 14 [1,8,10,0,7,4,12,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step391540 : Forces 13 101 14 [1,8,10,13,7,4,12,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step391541 : Forces 13 101 14 [1,8,10,0,7,4,12,13,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step391542 : Forces 13 101 14 [1,8,10,0,7,4,12,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324856 : Forces 13 101 13 [1,8,10,0,7,4,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391541⟩, True.intro⟩, step391542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324857 : Forces 13 101 13 [1,8,10,0,7,4,0,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step324858 : Forces 13 101 13 [1,8,10,0,7,4,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step230685 : Forces 13 101 12 [1,8,10,0,7,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324855⟩, True.intro⟩, True.intro⟩, step324856⟩, step324857⟩, True.intro⟩, step324858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151004 : Forces 13 101 11 [1,8,10,0,7,4,0,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230685
  decide +kernel

theorem step324859 : Forces 13 101 13 [1,8,0,10,7,4,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step324860 : Forces 13 101 13 [1,8,12,10,7,4,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step391543 : Forces 13 101 14 [1,8,0,10,7,4,12,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391544 : Forces 13 101 14 [1,8,13,10,7,4,12,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step426793 : Forces 13 101 15 [1,8,0,10,7,4,12,13,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426794 : Forces 13 101 15 [1,8,14,10,7,4,12,13,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step426795 : Forces 13 101 15 [1,8,0,10,7,4,12,13,6,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step391545 : Forces 13 101 14 [1,8,0,10,7,4,12,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step426793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391546 : Forces 13 101 14 [1,8,0,10,7,4,12,0,6,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step324861 : Forces 13 101 13 [1,8,0,10,7,4,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391545⟩, True.intro⟩, step391546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391547 : Forces 13 101 14 [1,8,0,10,7,4,0,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step391548 : Forces 13 101 14 [1,8,13,10,7,4,0,12,6,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step391549 : Forces 13 101 14 [1,8,0,10,7,4,13,12,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step391550 : Forces 13 101 14 [1,8,0,10,7,4,0,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324862 : Forces 13 101 13 [1,8,0,10,7,4,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step391547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391549⟩, True.intro⟩, True.intro⟩, step391550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324863 : Forces 13 101 13 [1,8,0,10,7,4,0,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230686 : Forces 13 101 12 [1,8,0,10,7,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324861⟩, step324862⟩, True.intro⟩, step324863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151005 : Forces 13 101 11 [1,8,0,10,7,4,0,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230686
  decide +kernel

theorem step324864 : Forces 13 101 13 [1,8,0,0,7,4,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step324865 : Forces 13 101 13 [1,8,12,0,7,4,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step391551 : Forces 13 101 14 [1,8,0,12,7,4,10,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391552 : Forces 13 101 14 [1,8,13,12,7,4,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step391553 : Forces 13 101 14 [1,8,0,12,7,4,10,13,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step391554 : Forces 13 101 14 [1,8,0,12,7,4,10,0,6,13,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step324866 : Forces 13 101 13 [1,8,0,12,7,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391553⟩, True.intro⟩, step391554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391555 : Forces 13 101 14 [1,8,0,0,7,4,10,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391556 : Forces 13 101 14 [1,8,13,0,7,4,10,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step442415 : Forces 13 101 16 [1,8,0,13,7,4,10,12,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442416 : Forces 13 101 16 [1,8,15,13,7,4,10,12,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step442417 : Forces 13 101 16 [1,8,0,13,7,4,10,12,6,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step426796 : Forces 13 101 15 [1,8,0,13,7,4,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step442415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391557 : Forces 13 101 14 [1,8,0,13,7,4,10,12,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step426796
  decide +kernel

theorem step391558 : Forces 13 101 14 [1,8,0,0,7,4,10,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324867 : Forces 13 101 13 [1,8,0,0,7,4,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step391555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391556⟩, step391557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324868 : Forces 13 101 13 [1,8,0,0,7,4,10,0,6,12,3,2] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step230687 : Forces 13 101 12 [1,8,0,0,7,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324865⟩, step324866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324867⟩, True.intro⟩, step324868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151006 : Forces 13 101 11 [1,8,0,0,7,4,10,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230687
  decide +kernel

theorem step324869 : Forces 13 101 13 [1,8,0,0,7,4,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step391559 : Forces 13 101 14 [1,8,12,0,7,4,0,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step391560 : Forces 13 101 14 [1,8,12,13,7,4,0,10,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step426797 : Forces 13 101 15 [1,8,12,0,7,4,13,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426798 : Forces 13 101 15 [1,8,12,14,7,4,13,10,6,0,3,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step426799 : Forces 13 101 15 [1,8,12,0,7,4,13,10,6,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step391561 : Forces 13 101 14 [1,8,12,0,7,4,13,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step426797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391562 : Forces 13 101 14 [1,8,12,0,7,4,0,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step324870 : Forces 13 101 13 [1,8,12,0,7,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step391559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391560⟩, True.intro⟩, True.intro⟩, step391561⟩, True.intro⟩, True.intro⟩, step391562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391563 : Forces 13 101 14 [1,8,0,12,7,4,0,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step426800 : Forces 13 101 15 [1,8,13,12,7,4,0,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426801 : Forces 13 101 15 [1,8,13,12,7,4,14,10,6,0,3,2] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step426802 : Forces 13 101 15 [1,8,13,12,7,4,0,10,6,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391564 : Forces 13 101 14 [1,8,13,12,7,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step426800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426801⟩, True.intro⟩, True.intro⟩, step426802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391565 : Forces 13 101 14 [1,8,0,12,7,4,13,10,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step391566 : Forces 13 101 14 [1,8,0,12,7,4,0,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step324871 : Forces 13 101 13 [1,8,0,12,7,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step391563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391565⟩, True.intro⟩, True.intro⟩, step391566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324872 : Forces 13 101 13 [1,8,0,0,7,4,12,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step324873 : Forces 13 101 13 [1,8,0,0,7,4,0,10,6,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x1320e60e728d24318818c2),(2,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step230688 : Forces 13 101 12 [1,8,0,0,7,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324870⟩, step324871⟩, True.intro⟩, True.intro⟩, step324872⟩, True.intro⟩, True.intro⟩, step324873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151007 : Forces 13 101 11 [1,8,0,0,7,4,0,10,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230688
  decide +kernel

theorem step151008 : Forces 13 101 11 [1,8,0,0,7,4,0,0,6,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step88649 : Forces 13 101 10 [1,8,0,0,7,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151004⟩, step151005⟩, True.intro⟩, True.intro⟩, step151006⟩, step151007⟩, True.intro⟩, step151008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42744 : Forces 13 101 9 [1,8,0,0,7,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88649
  decide +kernel

theorem step88650 : Forces 13 101 10 [1,0,8,0,7,4,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step324874 : Forces 13 101 13 [1,9,8,0,7,4,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step324875 : Forces 13 101 13 [1,9,8,12,7,4,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(638,p 0x19314932992730839439c8),(426,p 0x1931492a990730839439c8),(213,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step391567 : Forces 13 101 14 [1,9,8,0,7,4,12,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step391568 : Forces 13 101 14 [1,9,8,13,7,4,12,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a),(666,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step426803 : Forces 13 101 15 [1,9,8,0,7,4,12,13,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426804 : Forces 13 101 15 [1,9,8,14,7,4,12,13,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step426805 : Forces 13 101 15 [1,9,8,0,7,4,12,13,6,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step391569 : Forces 13 101 14 [1,9,8,0,7,4,12,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step426803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391570 : Forces 13 101 14 [1,9,8,0,7,4,12,0,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step324876 : Forces 13 101 13 [1,9,8,0,7,4,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391569⟩, True.intro⟩, step391570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324877 : Forces 13 101 13 [1,9,8,0,7,4,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324878 : Forces 13 101 13 [1,9,8,0,7,4,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230689 : Forces 13 101 12 [1,9,8,0,7,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324875⟩, True.intro⟩, True.intro⟩, step324876⟩, step324877⟩, True.intro⟩, step324878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151009 : Forces 13 101 11 [1,9,8,0,7,4,0,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230689
  decide +kernel

theorem step88651 : Forces 13 101 10 [1,9,8,0,7,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151009
  decide +kernel

theorem step88652 : Forces 13 101 10 [1,0,8,9,7,4,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step151010 : Forces 13 101 11 [1,0,8,0,7,4,9,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151011 : Forces 13 101 11 [1,10,8,0,7,4,9,0,6,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step151012 : Forces 13 101 11 [1,0,8,10,7,4,9,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151013 : Forces 13 101 11 [1,0,8,0,7,4,9,10,6,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step151014 : Forces 13 101 11 [1,0,8,0,7,4,9,0,6,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88653 : Forces 13 101 10 [1,0,8,0,7,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151011⟩, True.intro⟩, step151012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151013⟩, True.intro⟩, step151014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151015 : Forces 13 101 11 [1,0,8,0,7,4,0,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step151016 : Forces 13 101 11 [1,10,8,0,7,4,0,9,6,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step151017 : Forces 13 101 11 [1,0,8,10,7,4,0,9,6,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step151018 : Forces 13 101 11 [1,0,8,0,7,4,10,9,6,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step151019 : Forces 13 101 11 [1,0,8,0,7,4,0,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88654 : Forces 13 101 10 [1,0,8,0,7,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step151015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151016⟩, True.intro⟩, step151017⟩, True.intro⟩, True.intro⟩, step151018⟩, True.intro⟩, True.intro⟩, step151019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88655 : Forces 13 101 10 [1,0,8,0,7,4,0,0,6,9,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step42745 : Forces 13 101 9 [1,0,8,0,7,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88651⟩, True.intro⟩, step88652⟩, True.intro⟩, True.intro⟩, step88653⟩, step88654⟩, True.intro⟩, step88655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88656 : Forces 13 101 10 [1,0,0,8,7,4,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step324879 : Forces 13 101 13 [1,9,0,8,7,4,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step324880 : Forces 13 101 13 [1,9,12,8,7,4,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(638,p 0x19314932992730839439c8),(426,p 0x1931492a990730839439c8),(213,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step391571 : Forces 13 101 14 [1,9,0,8,7,4,12,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391572 : Forces 13 101 14 [1,9,13,8,7,4,12,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step391573 : Forces 13 101 14 [1,9,0,8,7,4,12,13,6,0,3,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step391574 : Forces 13 101 14 [1,9,0,8,7,4,12,0,6,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step324881 : Forces 13 101 13 [1,9,0,8,7,4,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391573⟩, True.intro⟩, step391574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391575 : Forces 13 101 14 [1,9,0,8,7,4,0,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step391576 : Forces 13 101 14 [1,9,13,8,7,4,0,12,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step391577 : Forces 13 101 14 [1,9,0,8,7,4,13,12,6,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x64c524629034618830c2),(833,p 0x64c524629034418820c2)] ?_
  decide +kernel

theorem step391578 : Forces 13 101 14 [1,9,0,8,7,4,0,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324882 : Forces 13 101 13 [1,9,0,8,7,4,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step391575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391577⟩, True.intro⟩, True.intro⟩, step391578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324883 : Forces 13 101 13 [1,9,0,8,7,4,0,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step230690 : Forces 13 101 12 [1,9,0,8,7,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324881⟩, step324882⟩, True.intro⟩, step324883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151020 : Forces 13 101 11 [1,9,0,8,7,4,0,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230690
  decide +kernel

theorem step88657 : Forces 13 101 10 [1,9,0,8,7,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151020
  decide +kernel

theorem step88658 : Forces 13 101 10 [1,0,9,8,7,4,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step88659 : Forces 13 101 10 [1,0,0,8,7,4,9,0,6,0,3,2] [] Required := by
  refine priced 10005 [(83,p 0x19314932620e2d0612828941079a3082),(909,p 0xc98a49525071283084146922082),(413,p 0x3262924c841c48e1882)] ?_
  decide +kernel

theorem step88660 : Forces 13 101 10 [1,0,0,8,7,4,0,9,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step88661 : Forces 13 101 10 [1,0,0,8,7,4,0,0,6,9,3,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step42746 : Forces 13 101 9 [1,0,0,8,7,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88657⟩, step88658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88659⟩, step88660⟩, True.intro⟩, step88661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88662 : Forces 13 101 10 [1,0,0,0,7,4,8,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step391579 : Forces 13 101 14 [1,9,0,0,7,4,8,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step426806 : Forces 13 101 15 [1,9,13,0,7,4,8,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step442418 : Forces 13 101 16 [1,9,13,14,7,4,8,0,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442419 : Forces 13 101 16 [1,9,13,14,7,4,8,15,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step442420 : Forces 13 101 16 [1,9,13,14,7,4,8,0,6,15,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step426807 : Forces 13 101 15 [1,9,13,14,7,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step442418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442419⟩, True.intro⟩, step442420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426808 : Forces 13 101 15 [1,9,13,0,7,4,8,14,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step426809 : Forces 13 101 15 [1,9,13,0,7,4,8,0,6,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step391580 : Forces 13 101 14 [1,9,13,0,7,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426808⟩, True.intro⟩, step426809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426810 : Forces 13 101 15 [1,9,0,13,7,4,8,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426811 : Forces 13 101 15 [1,9,14,13,7,4,8,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 6 24 ?_
  decide +kernel

theorem step426812 : Forces 13 101 15 [1,9,0,13,7,4,8,14,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step426813 : Forces 13 101 15 [1,9,0,13,7,4,8,0,6,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step391581 : Forces 13 101 14 [1,9,0,13,7,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426812⟩, True.intro⟩, step426813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391582 : Forces 13 101 14 [1,9,0,0,7,4,8,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step391583 : Forces 13 101 14 [1,9,0,0,7,4,8,0,6,13,3,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step324884 : Forces 13 101 13 [1,9,0,0,7,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391580⟩, step391581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391582⟩, True.intro⟩, step391583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230691 : Forces 13 101 12 [1,9,0,0,7,4,8,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step324884
  decide +kernel

theorem step151021 : Forces 13 101 11 [1,9,0,0,7,4,8,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230691
  decide +kernel

theorem step88663 : Forces 13 101 10 [1,9,0,0,7,4,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151021
  decide +kernel

theorem step151022 : Forces 13 101 11 [1,0,9,0,7,4,8,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151023 : Forces 13 101 11 [1,10,9,0,7,4,8,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step151024 : Forces 13 101 11 [1,0,9,10,7,4,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step151025 : Forces 13 101 11 [1,0,9,0,7,4,8,10,6,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step151026 : Forces 13 101 11 [1,0,9,0,7,4,8,0,6,10,3,2] [] Required := by
  refine collision 4 7 8 11 19 ?_
  decide +kernel

theorem step88664 : Forces 13 101 10 [1,0,9,0,7,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151023⟩, True.intro⟩, step151024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151025⟩, True.intro⟩, step151026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88665 : Forces 13 101 10 [1,0,0,9,7,4,8,0,6,0,3,2] [] Required := by
  refine priced 10005 [(83,p 0x19314932620e2d0612828941079a3082),(909,p 0xc98a49525071283084146922082),(413,p 0x3262924c841c48e1882)] ?_
  decide +kernel

theorem step88666 : Forces 13 101 10 [1,0,0,0,7,4,8,9,6,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step88667 : Forces 13 101 10 [1,0,0,0,7,4,8,0,6,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42747 : Forces 13 101 9 [1,0,0,0,7,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88663⟩, step88664⟩, step88665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88666⟩, True.intro⟩, step88667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88668 : Forces 13 101 10 [1,0,0,0,7,4,0,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step324885 : Forces 13 101 13 [1,9,0,0,7,4,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step391584 : Forces 13 101 14 [1,9,12,0,7,4,0,8,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step442421 : Forces 13 101 16 [1,9,12,13,7,4,0,8,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step442422 : Forces 13 101 16 [1,9,12,13,7,4,15,8,6,0,3,2] [] Required := by
  refine collision 1 4 4 8 34 ?_
  decide +kernel

theorem step442423 : Forces 13 101 16 [1,9,12,13,7,4,0,8,6,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step426814 : Forces 13 101 15 [1,9,12,13,7,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step442421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442422⟩, True.intro⟩, True.intro⟩, step442423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391585 : Forces 13 101 14 [1,9,12,13,7,4,0,8,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step426814
  decide +kernel

theorem step391586 : Forces 13 101 14 [1,9,12,0,7,4,13,8,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step391587 : Forces 13 101 14 [1,9,12,0,7,4,0,8,6,13,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step324886 : Forces 13 101 13 [1,9,12,0,7,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step391584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391585⟩, True.intro⟩, True.intro⟩, step391586⟩, True.intro⟩, True.intro⟩, step391587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324887 : Forces 13 101 13 [1,9,0,12,7,4,0,8,6,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c834518828c2),(555,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step324888 : Forces 13 101 13 [1,9,0,0,7,4,12,8,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2)] ?_
  decide +kernel

theorem step324889 : Forces 13 101 13 [1,9,0,0,7,4,0,8,6,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x1320e60e728d24318818c2),(2,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step230692 : Forces 13 101 12 [1,9,0,0,7,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step324885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324886⟩, step324887⟩, True.intro⟩, True.intro⟩, step324888⟩, True.intro⟩, True.intro⟩, step324889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151027 : Forces 13 101 11 [1,9,0,0,7,4,0,8,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230692
  decide +kernel

theorem step88669 : Forces 13 101 10 [1,9,0,0,7,4,0,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151027
  decide +kernel

theorem step88670 : Forces 13 101 10 [1,0,9,0,7,4,0,8,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step88671 : Forces 13 101 10 [1,0,0,9,7,4,0,8,6,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step88672 : Forces 13 101 10 [1,0,0,0,7,4,9,8,6,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step88673 : Forces 13 101 10 [1,0,0,0,7,4,0,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42748 : Forces 13 101 9 [1,0,0,0,7,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step88668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88669⟩, step88670⟩, step88671⟩, True.intro⟩, True.intro⟩, step88672⟩, True.intro⟩, True.intro⟩, step88673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42749 : Forces 13 101 9 [1,0,0,0,7,4,0,0,6,8,3,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step19232 : Forces 13 101 8 [1,0,0,0,7,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42744⟩, step42745⟩, step42746⟩, True.intro⟩, True.intro⟩, step42747⟩, step42748⟩, True.intro⟩, step42749⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
