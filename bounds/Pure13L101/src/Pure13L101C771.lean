import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31604 : Forces 13 101 9 [1,0,7,0,0,6,0,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step122528 : Forces 13 101 11 [1,8,7,0,0,6,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step195977 : Forces 13 101 12 [1,8,7,10,0,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step195978 : Forces 13 101 12 [1,8,7,10,11,6,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step195979 : Forces 13 101 12 [1,8,7,10,0,6,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step195980 : Forces 13 101 12 [1,8,7,10,0,6,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195981 : Forces 13 101 12 [1,8,7,10,0,6,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122529 : Forces 13 101 11 [1,8,7,10,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195978⟩, True.intro⟩, step195979⟩, step195980⟩, True.intro⟩, step195981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122530 : Forces 13 101 11 [1,8,7,0,10,6,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step122531 : Forces 13 101 11 [1,8,7,0,0,6,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step195982 : Forces 13 101 12 [1,8,7,0,0,6,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step285067 : Forces 13 101 13 [1,8,7,11,0,6,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step285068 : Forces 13 101 13 [1,8,7,11,12,6,0,10,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step285069 : Forces 13 101 13 [1,8,7,11,0,6,12,10,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step285070 : Forces 13 101 13 [1,8,7,11,0,6,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195983 : Forces 13 101 12 [1,8,7,11,0,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285068⟩, True.intro⟩, step285069⟩, True.intro⟩, True.intro⟩, step285070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285071 : Forces 13 101 13 [1,8,7,0,11,6,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step366498 : Forces 13 101 14 [1,8,7,12,11,6,0,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step366499 : Forces 13 101 14 [1,8,7,12,11,6,13,10,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step366500 : Forces 13 101 14 [1,8,7,12,11,6,0,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step285072 : Forces 13 101 13 [1,8,7,12,11,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366499⟩, True.intro⟩, True.intro⟩, step366500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366501 : Forces 13 101 14 [1,8,7,0,11,6,12,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366502 : Forces 13 101 14 [1,8,7,13,11,6,12,10,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step366503 : Forces 13 101 14 [1,8,7,0,11,6,12,10,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step285073 : Forces 13 101 13 [1,8,7,0,11,6,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285074 : Forces 13 101 13 [1,8,7,0,11,6,0,10,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195984 : Forces 13 101 12 [1,8,7,0,11,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285072⟩, True.intro⟩, True.intro⟩, step285073⟩, True.intro⟩, True.intro⟩, step285074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285075 : Forces 13 101 13 [1,8,7,0,0,6,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step285076 : Forces 13 101 13 [1,8,7,12,0,6,11,10,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step366504 : Forces 13 101 14 [1,8,7,0,12,6,11,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366505 : Forces 13 101 14 [1,8,7,13,12,6,11,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step366506 : Forces 13 101 14 [1,8,7,0,12,6,11,10,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step285077 : Forces 13 101 13 [1,8,7,0,12,6,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285078 : Forces 13 101 13 [1,8,7,0,0,6,11,10,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195985 : Forces 13 101 12 [1,8,7,0,0,6,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285076⟩, step285077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195986 : Forces 13 101 12 [1,8,7,0,0,6,0,10,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122532 : Forces 13 101 11 [1,8,7,0,0,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195983⟩, step195984⟩, True.intro⟩, step195985⟩, True.intro⟩, True.intro⟩, step195986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122533 : Forces 13 101 11 [1,8,7,0,0,6,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66915 : Forces 13 101 10 [1,8,7,0,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122529⟩, step122530⟩, True.intro⟩, step122531⟩, step122532⟩, True.intro⟩, step122533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31605 : Forces 13 101 9 [1,8,7,0,0,6,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66915
  decide +kernel

theorem step31606 : Forces 13 101 9 [1,0,7,8,0,6,0,0,4,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925d324e61e314818a3122082),(715,p 0x3262924d324e61e314818a3122082)] ?_
  decide +kernel

theorem step66916 : Forces 13 101 10 [1,0,7,0,8,6,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step195987 : Forces 13 101 12 [1,9,7,0,8,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step195988 : Forces 13 101 12 [1,9,7,11,8,6,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0xc98a4974c939839ca),(715,p 0xc98a4934c839839ca),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step195989 : Forces 13 101 12 [1,9,7,0,8,6,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step285079 : Forces 13 101 13 [1,9,7,0,8,6,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step285080 : Forces 13 101 13 [1,9,7,12,8,6,0,11,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step366507 : Forces 13 101 14 [1,9,7,0,8,6,12,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366508 : Forces 13 101 14 [1,9,7,13,8,6,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step366509 : Forces 13 101 14 [1,9,7,0,8,6,12,11,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step285081 : Forces 13 101 13 [1,9,7,0,8,6,12,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285082 : Forces 13 101 13 [1,9,7,0,8,6,0,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195990 : Forces 13 101 12 [1,9,7,0,8,6,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285080⟩, True.intro⟩, True.intro⟩, step285081⟩, True.intro⟩, True.intro⟩, step285082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195991 : Forces 13 101 12 [1,9,7,0,8,6,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122534 : Forces 13 101 11 [1,9,7,0,8,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195988⟩, True.intro⟩, True.intro⟩, step195989⟩, step195990⟩, True.intro⟩, step195991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66917 : Forces 13 101 10 [1,9,7,0,8,6,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122534
  decide +kernel

theorem step66918 : Forces 13 101 10 [1,0,7,9,8,6,0,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step122535 : Forces 13 101 11 [1,0,7,0,8,6,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step285083 : Forces 13 101 13 [1,10,7,0,8,6,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285084 : Forces 13 101 13 [1,10,7,12,8,6,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step366510 : Forces 13 101 14 [1,10,7,0,8,6,9,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366511 : Forces 13 101 14 [1,10,7,13,8,6,9,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step366512 : Forces 13 101 14 [1,10,7,0,8,6,9,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step285085 : Forces 13 101 13 [1,10,7,0,8,6,9,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285086 : Forces 13 101 13 [1,10,7,0,8,6,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195992 : Forces 13 101 12 [1,10,7,0,8,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285085⟩, True.intro⟩, step285086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122536 : Forces 13 101 11 [1,10,7,0,8,6,9,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step195992
  decide +kernel

theorem step122537 : Forces 13 101 11 [1,0,7,10,8,6,9,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step122538 : Forces 13 101 11 [1,0,7,0,8,6,9,10,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step122539 : Forces 13 101 11 [1,0,7,0,8,6,9,0,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66919 : Forces 13 101 10 [1,0,7,0,8,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122536⟩, True.intro⟩, step122537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122538⟩, True.intro⟩, step122539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66920 : Forces 13 101 10 [1,0,7,0,8,6,0,9,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step66921 : Forces 13 101 10 [1,0,7,0,8,6,0,0,4,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step31607 : Forces 13 101 9 [1,0,7,0,8,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66917⟩, True.intro⟩, step66918⟩, True.intro⟩, True.intro⟩, step66919⟩, step66920⟩, True.intro⟩, step66921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66922 : Forces 13 101 10 [1,0,7,0,0,6,8,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step195993 : Forces 13 101 12 [1,9,7,0,0,6,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step195994 : Forces 13 101 12 [1,9,7,11,0,6,8,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step195995 : Forces 13 101 12 [1,9,7,0,11,6,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step285087 : Forces 13 101 13 [1,9,7,0,0,6,8,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step285088 : Forces 13 101 13 [1,9,7,12,0,6,8,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step366513 : Forces 13 101 14 [1,9,7,0,12,6,8,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366514 : Forces 13 101 14 [1,9,7,13,12,6,8,11,4,0,2,3] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step366515 : Forces 13 101 14 [1,9,7,0,12,6,8,11,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step285089 : Forces 13 101 13 [1,9,7,0,12,6,8,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285090 : Forces 13 101 13 [1,9,7,0,0,6,8,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195996 : Forces 13 101 12 [1,9,7,0,0,6,8,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285088⟩, step285089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195997 : Forces 13 101 12 [1,9,7,0,0,6,8,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122540 : Forces 13 101 11 [1,9,7,0,0,6,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195994⟩, step195995⟩, True.intro⟩, True.intro⟩, step195996⟩, True.intro⟩, step195997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66923 : Forces 13 101 10 [1,9,7,0,0,6,8,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122540
  decide +kernel

theorem step66924 : Forces 13 101 10 [1,0,7,9,0,6,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step122541 : Forces 13 101 11 [1,0,7,0,9,6,8,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step285091 : Forces 13 101 13 [1,10,7,0,9,6,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285092 : Forces 13 101 13 [1,10,7,12,9,6,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step366516 : Forces 13 101 14 [1,10,7,0,9,6,8,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366517 : Forces 13 101 14 [1,10,7,13,9,6,8,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step366518 : Forces 13 101 14 [1,10,7,0,9,6,8,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step285093 : Forces 13 101 13 [1,10,7,0,9,6,8,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285094 : Forces 13 101 13 [1,10,7,0,9,6,8,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195998 : Forces 13 101 12 [1,10,7,0,9,6,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285093⟩, True.intro⟩, step285094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122542 : Forces 13 101 11 [1,10,7,0,9,6,8,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step195998
  decide +kernel

theorem step122543 : Forces 13 101 11 [1,0,7,10,9,6,8,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step122544 : Forces 13 101 11 [1,0,7,0,9,6,8,10,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step122545 : Forces 13 101 11 [1,0,7,0,9,6,8,0,4,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66925 : Forces 13 101 10 [1,0,7,0,9,6,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122542⟩, True.intro⟩, step122543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122544⟩, True.intro⟩, step122545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122546 : Forces 13 101 11 [1,0,7,0,0,6,8,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step122547 : Forces 13 101 11 [1,10,7,0,0,6,8,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step122548 : Forces 13 101 11 [1,0,7,10,0,6,8,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step122549 : Forces 13 101 11 [1,0,7,0,10,6,8,9,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122550 : Forces 13 101 11 [1,0,7,0,0,6,8,9,4,10,2,3] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step66926 : Forces 13 101 10 [1,0,7,0,0,6,8,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122547⟩, True.intro⟩, step122548⟩, step122549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66927 : Forces 13 101 10 [1,0,7,0,0,6,8,0,4,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step31608 : Forces 13 101 9 [1,0,7,0,0,6,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66923⟩, True.intro⟩, step66924⟩, step66925⟩, True.intro⟩, True.intro⟩, step66926⟩, True.intro⟩, step66927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66928 : Forces 13 101 10 [1,0,7,0,0,6,0,8,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step195999 : Forces 13 101 12 [1,9,7,0,0,6,0,8,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step366519 : Forces 13 101 14 [1,9,7,11,0,6,0,8,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step366520 : Forces 13 101 14 [1,9,7,11,13,6,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step366521 : Forces 13 101 14 [1,9,7,11,0,6,13,8,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step366522 : Forces 13 101 14 [1,9,7,11,0,6,0,8,4,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step285095 : Forces 13 101 13 [1,9,7,11,0,6,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step366519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366520⟩, True.intro⟩, step366521⟩, True.intro⟩, True.intro⟩, step366522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196000 : Forces 13 101 12 [1,9,7,11,0,6,0,8,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step285095
  decide +kernel

theorem step196001 : Forces 13 101 12 [1,9,7,0,11,6,0,8,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step196002 : Forces 13 101 12 [1,9,7,0,0,6,11,8,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step196003 : Forces 13 101 12 [1,9,7,0,0,6,0,8,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122551 : Forces 13 101 11 [1,9,7,0,0,6,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step195999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196000⟩, step196001⟩, True.intro⟩, step196002⟩, True.intro⟩, True.intro⟩, step196003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66929 : Forces 13 101 10 [1,9,7,0,0,6,0,8,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122551
  decide +kernel

theorem step66930 : Forces 13 101 10 [1,0,7,9,0,6,0,8,4,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e622314818a3162882),(555,p 0x19314918a41324e622314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step66931 : Forces 13 101 10 [1,0,7,0,9,6,0,8,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step66932 : Forces 13 101 10 [1,0,7,0,0,6,9,8,4,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a9044d1483122082),(1,p 0xb10840a1082)] ?_
  decide +kernel

theorem step66933 : Forces 13 101 10 [1,0,7,0,0,6,0,8,4,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step31609 : Forces 13 101 9 [1,0,7,0,0,6,0,8,4,0,2,3] [] Required := by
  refine splitGap ?_ step66928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66929⟩, True.intro⟩, step66930⟩, step66931⟩, True.intro⟩, step66932⟩, True.intro⟩, True.intro⟩, step66933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31610 : Forces 13 101 9 [1,0,7,0,0,6,0,0,4,8,2,3] [] Required := by
  refine priced 10000 [(102,p 0xcae49cc44f1c83122082),(306,p 0xca641cc3cd1883122082),(408,p 0x9a641cc3cd1483122082),(102,p 0x9a641cc3cd1083122082),(102,p 0x9a241cc3cd10830e1882),(307,p 0x9a241cc34d10830e1882),(714,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step14285 : Forces 13 101 8 [1,0,7,0,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31605⟩, True.intro⟩, step31606⟩, step31607⟩, True.intro⟩, step31608⟩, step31609⟩, True.intro⟩, step31610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31611 : Forces 13 101 9 [1,0,0,7,0,6,0,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step122552 : Forces 13 101 11 [1,8,0,7,0,6,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196004 : Forces 13 101 12 [1,8,10,7,0,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step196005 : Forces 13 101 12 [1,8,10,7,11,6,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step196006 : Forces 13 101 12 [1,8,10,7,0,6,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step285096 : Forces 13 101 13 [1,8,10,7,0,6,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step285097 : Forces 13 101 13 [1,8,10,7,12,6,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step285098 : Forces 13 101 13 [1,8,10,7,0,6,12,11,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step285099 : Forces 13 101 13 [1,8,10,7,0,6,0,11,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step196007 : Forces 13 101 12 [1,8,10,7,0,6,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285097⟩, True.intro⟩, step285098⟩, True.intro⟩, True.intro⟩, step285099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196008 : Forces 13 101 12 [1,8,10,7,0,6,0,0,4,11,2,3] [] Required := by
  refine collision 2 4 8 11 17 ?_
  decide +kernel

theorem step122553 : Forces 13 101 11 [1,8,10,7,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196005⟩, True.intro⟩, step196006⟩, step196007⟩, True.intro⟩, step196008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196009 : Forces 13 101 12 [1,8,0,7,10,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step196010 : Forces 13 101 12 [1,8,11,7,10,6,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step196011 : Forces 13 101 12 [1,8,0,7,10,6,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step285100 : Forces 13 101 13 [1,8,0,7,10,6,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step285101 : Forces 13 101 13 [1,8,12,7,10,6,0,11,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step285102 : Forces 13 101 13 [1,8,0,7,10,6,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step285103 : Forces 13 101 13 [1,8,0,7,10,6,0,11,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step196012 : Forces 13 101 12 [1,8,0,7,10,6,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285102⟩, True.intro⟩, True.intro⟩, step285103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196013 : Forces 13 101 12 [1,8,0,7,10,6,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step122554 : Forces 13 101 11 [1,8,0,7,10,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196011⟩, step196012⟩, True.intro⟩, step196013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196014 : Forces 13 101 12 [1,8,0,7,0,6,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step285104 : Forces 13 101 13 [1,8,11,7,0,6,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step285105 : Forces 13 101 13 [1,8,11,7,12,6,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step285106 : Forces 13 101 13 [1,8,11,7,0,6,10,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step285107 : Forces 13 101 13 [1,8,11,7,0,6,10,0,4,12,2,3] [] Required := by
  refine collision 2 4 8 11 18 ?_
  decide +kernel

theorem step196015 : Forces 13 101 12 [1,8,11,7,0,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285105⟩, True.intro⟩, True.intro⟩, step285106⟩, True.intro⟩, step285107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285108 : Forces 13 101 13 [1,8,0,7,11,6,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285109 : Forces 13 101 13 [1,8,12,7,11,6,10,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step285110 : Forces 13 101 13 [1,8,0,7,11,6,10,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step285111 : Forces 13 101 13 [1,8,0,7,11,6,10,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196016 : Forces 13 101 12 [1,8,0,7,11,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285110⟩, True.intro⟩, step285111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285112 : Forces 13 101 13 [1,8,0,7,0,6,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285113 : Forces 13 101 13 [1,8,12,7,0,6,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step285114 : Forces 13 101 13 [1,8,0,7,12,6,10,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step285115 : Forces 13 101 13 [1,8,0,7,0,6,10,11,4,12,2,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step196017 : Forces 13 101 12 [1,8,0,7,0,6,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285113⟩, True.intro⟩, step285114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196018 : Forces 13 101 12 [1,8,0,7,0,6,10,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122555 : Forces 13 101 11 [1,8,0,7,0,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196015⟩, True.intro⟩, step196016⟩, True.intro⟩, True.intro⟩, step196017⟩, True.intro⟩, step196018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196019 : Forces 13 101 12 [1,8,0,7,0,6,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285116 : Forces 13 101 13 [1,8,11,7,0,6,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step285117 : Forces 13 101 13 [1,8,11,7,12,6,0,10,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step285118 : Forces 13 101 13 [1,8,11,7,0,6,12,10,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step285119 : Forces 13 101 13 [1,8,11,7,0,6,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step196020 : Forces 13 101 12 [1,8,11,7,0,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285117⟩, True.intro⟩, step285118⟩, True.intro⟩, True.intro⟩, step285119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285120 : Forces 13 101 13 [1,8,0,7,11,6,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step285121 : Forces 13 101 13 [1,8,12,7,11,6,0,10,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step285122 : Forces 13 101 13 [1,8,0,7,11,6,12,10,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step285123 : Forces 13 101 13 [1,8,0,7,11,6,0,10,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196021 : Forces 13 101 12 [1,8,0,7,11,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285122⟩, True.intro⟩, True.intro⟩, step285123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285124 : Forces 13 101 13 [1,8,0,7,0,6,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285125 : Forces 13 101 13 [1,8,12,7,0,6,11,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step285126 : Forces 13 101 13 [1,8,0,7,12,6,11,10,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step285127 : Forces 13 101 13 [1,8,0,7,0,6,11,10,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196022 : Forces 13 101 12 [1,8,0,7,0,6,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285125⟩, True.intro⟩, step285126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196023 : Forces 13 101 12 [1,8,0,7,0,6,0,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122556 : Forces 13 101 11 [1,8,0,7,0,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step196019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196020⟩, True.intro⟩, step196021⟩, True.intro⟩, step196022⟩, True.intro⟩, True.intro⟩, step196023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122557 : Forces 13 101 11 [1,8,0,7,0,6,0,0,4,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x5d320e61e314824418820c2),(715,p 0x4d120e61e314824318818c2),(714,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step66934 : Forces 13 101 10 [1,8,0,7,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122553⟩, True.intro⟩, step122554⟩, True.intro⟩, step122555⟩, step122556⟩, True.intro⟩, step122557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31612 : Forces 13 101 9 [1,8,0,7,0,6,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66934
  decide +kernel

theorem step31613 : Forces 13 101 9 [1,0,8,7,0,6,0,0,4,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925d324e61e314818a3122082),(715,p 0x3262924d324e61e314818a3122082)] ?_
  decide +kernel

theorem step66935 : Forces 13 101 10 [1,0,0,7,8,6,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step196024 : Forces 13 101 12 [1,9,0,7,8,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step196025 : Forces 13 101 12 [1,9,11,7,8,6,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step285128 : Forces 13 101 13 [1,9,0,7,8,6,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285129 : Forces 13 101 13 [1,9,12,7,8,6,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step285130 : Forces 13 101 13 [1,9,0,7,8,6,11,12,4,0,2,3] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c44618830c2)] ?_
  decide +kernel

theorem step285131 : Forces 13 101 13 [1,9,0,7,8,6,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196026 : Forces 13 101 12 [1,9,0,7,8,6,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285130⟩, True.intro⟩, step285131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196027 : Forces 13 101 12 [1,9,0,7,8,6,0,11,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step196028 : Forces 13 101 12 [1,9,0,7,8,6,0,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step122558 : Forces 13 101 11 [1,9,0,7,8,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196026⟩, step196027⟩, True.intro⟩, step196028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66936 : Forces 13 101 10 [1,9,0,7,8,6,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122558
  decide +kernel

theorem step66937 : Forces 13 101 10 [1,0,9,7,8,6,0,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step66938 : Forces 13 101 10 [1,0,0,7,8,6,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step66939 : Forces 13 101 10 [1,0,0,7,8,6,0,9,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step66940 : Forces 13 101 10 [1,0,0,7,8,6,0,0,4,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step31614 : Forces 13 101 9 [1,0,0,7,8,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66936⟩, step66937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66938⟩, step66939⟩, True.intro⟩, step66940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31615 : Forces 13 101 9 [1,0,0,7,0,6,8,0,4,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step31616 : Forces 13 101 9 [1,0,0,7,0,6,0,8,4,0,2,3] [] Required := by
  refine priced 10001 [(385,p 0x32629231482649cc4472906962882),(384,p 0x32629231482649cc4472906922082),(385,p 0x3262922d482649cc3c62905922082),(384,p 0x739c38a1082)] ?_
  decide +kernel

theorem step31617 : Forces 13 101 9 [1,0,0,7,0,6,0,0,4,8,2,3] [] Required := by
  refine priced 10001 [(857,p 0xca641cc3c72905922082),(572,p 0x9a641cc3c62904922082),(285,p 0x89e39cc34629038a1082)] ?_
  decide +kernel

theorem step14286 : Forces 13 101 8 [1,0,0,7,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31612⟩, step31613⟩, True.intro⟩, step31614⟩, True.intro⟩, step31615⟩, step31616⟩, True.intro⟩, step31617⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
