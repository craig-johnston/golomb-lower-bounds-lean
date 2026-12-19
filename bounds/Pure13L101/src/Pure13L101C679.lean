import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30793 : Forces 13 101 9 [1,0,7,0,4,0,0,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step119958 : Forces 13 101 11 [1,8,7,0,4,0,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step119959 : Forces 13 101 11 [1,8,7,10,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step190957 : Forces 13 101 12 [1,8,7,0,4,10,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step190958 : Forces 13 101 12 [1,8,7,11,4,10,0,6,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step278876 : Forces 13 101 13 [1,8,7,0,4,10,11,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step278877 : Forces 13 101 13 [1,8,7,12,4,10,11,6,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step362991 : Forces 13 101 14 [1,8,7,0,4,10,11,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362992 : Forces 13 101 14 [1,8,7,13,4,10,11,6,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step362993 : Forces 13 101 14 [1,8,7,0,4,10,11,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278878 : Forces 13 101 13 [1,8,7,0,4,10,11,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step362991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278879 : Forces 13 101 13 [1,8,7,0,4,10,11,6,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190959 : Forces 13 101 12 [1,8,7,0,4,10,11,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278878⟩, step278879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278880 : Forces 13 101 13 [1,8,7,0,4,10,0,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278881 : Forces 13 101 13 [1,8,7,12,4,10,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step362994 : Forces 13 101 14 [1,8,7,0,4,10,12,6,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362995 : Forces 13 101 14 [1,8,7,13,4,10,12,6,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step362996 : Forces 13 101 14 [1,8,7,0,4,10,12,6,11,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step278882 : Forces 13 101 13 [1,8,7,0,4,10,12,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step362994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278883 : Forces 13 101 13 [1,8,7,0,4,10,0,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190960 : Forces 13 101 12 [1,8,7,0,4,10,0,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step278880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278881⟩, True.intro⟩, True.intro⟩, step278882⟩, True.intro⟩, True.intro⟩, step278883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190961 : Forces 13 101 12 [1,8,7,0,4,10,0,6,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119960 : Forces 13 101 11 [1,8,7,0,4,10,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190958⟩, True.intro⟩, True.intro⟩, step190959⟩, True.intro⟩, step190960⟩, step190961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119961 : Forces 13 101 11 [1,8,7,0,4,0,10,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step119962 : Forces 13 101 11 [1,8,7,0,4,0,0,6,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step119963 : Forces 13 101 11 [1,8,7,0,4,0,0,6,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65207 : Forces 13 101 10 [1,8,7,0,4,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119959⟩, True.intro⟩, step119960⟩, step119961⟩, True.intro⟩, step119962⟩, step119963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30794 : Forces 13 101 9 [1,8,7,0,4,0,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65207
  decide +kernel

theorem step30795 : Forces 13 101 9 [1,0,7,8,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(238,p 0x32c9894194c9314418820c31a3082),(476,p 0x1964c4a09a6418a1cc4162882),(953,p 0xca64a5044d18c50e1882)] ?_
  decide +kernel

theorem step65208 : Forces 13 101 10 [1,0,7,0,4,8,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step190962 : Forces 13 101 12 [1,9,7,0,4,8,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step190963 : Forces 13 101 12 [1,9,7,11,4,8,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step190964 : Forces 13 101 12 [1,9,7,0,4,8,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step190965 : Forces 13 101 12 [1,9,7,0,4,8,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step190966 : Forces 13 101 12 [1,9,7,0,4,8,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119964 : Forces 13 101 11 [1,9,7,0,4,8,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190963⟩, True.intro⟩, True.intro⟩, step190964⟩, True.intro⟩, step190965⟩, step190966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65209 : Forces 13 101 10 [1,9,7,0,4,8,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119964
  decide +kernel

theorem step65210 : Forces 13 101 10 [1,0,7,9,4,8,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step119965 : Forces 13 101 11 [1,0,7,0,4,8,9,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step119966 : Forces 13 101 11 [1,10,7,0,4,8,9,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step119967 : Forces 13 101 11 [1,0,7,10,4,8,9,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step119968 : Forces 13 101 11 [1,0,7,0,4,8,9,6,10,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119969 : Forces 13 101 11 [1,0,7,0,4,8,9,6,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step65211 : Forces 13 101 10 [1,0,7,0,4,8,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119966⟩, True.intro⟩, step119967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119968⟩, step119969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119970 : Forces 13 101 11 [1,0,7,0,4,8,0,6,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step362997 : Forces 13 101 14 [1,10,7,0,4,8,0,6,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362998 : Forces 13 101 14 [1,10,7,13,4,8,0,6,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step411123 : Forces 13 101 15 [1,10,7,0,4,8,13,6,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411124 : Forces 13 101 15 [1,10,7,14,4,8,13,6,9,0,2,3] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step411125 : Forces 13 101 15 [1,10,7,0,4,8,13,6,9,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step362999 : Forces 13 101 14 [1,10,7,0,4,8,13,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step411123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363000 : Forces 13 101 14 [1,10,7,0,4,8,0,6,9,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step278884 : Forces 13 101 13 [1,10,7,0,4,8,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step362997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362998⟩, True.intro⟩, True.intro⟩, step362999⟩, True.intro⟩, True.intro⟩, step363000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190967 : Forces 13 101 12 [1,10,7,0,4,8,0,6,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step278884
  decide +kernel

theorem step119971 : Forces 13 101 11 [1,10,7,0,4,8,0,6,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step190967
  decide +kernel

theorem step119972 : Forces 13 101 11 [1,0,7,10,4,8,0,6,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step119973 : Forces 13 101 11 [1,0,7,0,4,8,10,6,9,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119974 : Forces 13 101 11 [1,0,7,0,4,8,0,6,9,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65212 : Forces 13 101 10 [1,0,7,0,4,8,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step119970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119971⟩, True.intro⟩, step119972⟩, True.intro⟩, True.intro⟩, step119973⟩, True.intro⟩, True.intro⟩, step119974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119975 : Forces 13 101 11 [1,0,7,0,4,8,0,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step119976 : Forces 13 101 11 [1,10,7,0,4,8,0,6,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step119977 : Forces 13 101 11 [1,0,7,10,4,8,0,6,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step119978 : Forces 13 101 11 [1,0,7,0,4,8,10,6,0,9,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92940b14830e1882)] ?_
  decide +kernel

theorem step119979 : Forces 13 101 11 [1,0,7,0,4,8,0,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step65213 : Forces 13 101 10 [1,0,7,0,4,8,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step119975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119976⟩, True.intro⟩, step119977⟩, True.intro⟩, True.intro⟩, step119978⟩, True.intro⟩, step119979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30796 : Forces 13 101 9 [1,0,7,0,4,8,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step65208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65209⟩, True.intro⟩, step65210⟩, True.intro⟩, True.intro⟩, step65211⟩, True.intro⟩, step65212⟩, step65213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65214 : Forces 13 101 10 [1,0,7,0,4,0,8,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step190968 : Forces 13 101 12 [1,9,7,0,4,0,8,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190969 : Forces 13 101 12 [1,9,7,11,4,0,8,6,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32c98940949c89062873103186)] ?_
  decide +kernel

theorem step278885 : Forces 13 101 13 [1,9,7,0,4,11,8,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step278886 : Forces 13 101 13 [1,9,7,12,4,11,8,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step363001 : Forces 13 101 14 [1,9,7,0,4,11,8,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step363002 : Forces 13 101 14 [1,9,7,13,4,11,8,6,12,0,2,3] [] Required := by
  refine collision 1 4 4 8 29 ?_
  decide +kernel

theorem step363003 : Forces 13 101 14 [1,9,7,0,4,11,8,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278887 : Forces 13 101 13 [1,9,7,0,4,11,8,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step363001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278888 : Forces 13 101 13 [1,9,7,0,4,11,8,6,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190970 : Forces 13 101 12 [1,9,7,0,4,11,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278887⟩, step278888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190971 : Forces 13 101 12 [1,9,7,0,4,0,8,6,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step190972 : Forces 13 101 12 [1,9,7,0,4,0,8,6,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119980 : Forces 13 101 11 [1,9,7,0,4,0,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190969⟩, True.intro⟩, step190970⟩, True.intro⟩, True.intro⟩, step190971⟩, step190972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65215 : Forces 13 101 10 [1,9,7,0,4,0,8,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119980
  decide +kernel

theorem step65216 : Forces 13 101 10 [1,0,7,9,4,0,8,6,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a04a4e448314398818c3162882)] ?_
  decide +kernel

theorem step65217 : Forces 13 101 10 [1,0,7,0,4,9,8,6,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step65218 : Forces 13 101 10 [1,0,7,0,4,0,8,6,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step65219 : Forces 13 101 10 [1,0,7,0,4,0,8,6,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30797 : Forces 13 101 9 [1,0,7,0,4,0,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step65214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65215⟩, True.intro⟩, step65216⟩, True.intro⟩, step65217⟩, True.intro⟩, True.intro⟩, step65218⟩, step65219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65220 : Forces 13 101 10 [1,0,7,0,4,0,0,6,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step190973 : Forces 13 101 12 [1,9,7,0,4,0,0,6,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step190974 : Forces 13 101 12 [1,9,7,11,4,0,0,6,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482689062873103186)] ?_
  decide +kernel

theorem step278889 : Forces 13 101 13 [1,9,7,0,4,11,0,6,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278890 : Forces 13 101 13 [1,9,7,12,4,11,0,6,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step363004 : Forces 13 101 14 [1,9,7,0,4,11,12,6,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step363005 : Forces 13 101 14 [1,9,7,13,4,11,12,6,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step363006 : Forces 13 101 14 [1,9,7,0,4,11,12,6,8,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step278891 : Forces 13 101 13 [1,9,7,0,4,11,12,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step363004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278892 : Forces 13 101 13 [1,9,7,0,4,11,0,6,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190975 : Forces 13 101 12 [1,9,7,0,4,11,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step278889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278890⟩, True.intro⟩, True.intro⟩, step278891⟩, True.intro⟩, True.intro⟩, step278892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190976 : Forces 13 101 12 [1,9,7,0,4,0,11,6,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step190977 : Forces 13 101 12 [1,9,7,0,4,0,0,6,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119981 : Forces 13 101 11 [1,9,7,0,4,0,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step190973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190974⟩, True.intro⟩, step190975⟩, step190976⟩, True.intro⟩, True.intro⟩, step190977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65221 : Forces 13 101 10 [1,9,7,0,4,0,0,6,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119981
  decide +kernel

theorem step65222 : Forces 13 101 10 [1,0,7,9,4,0,0,6,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c5209a6418a1cc4162882)] ?_
  decide +kernel

theorem step65223 : Forces 13 101 10 [1,0,7,0,4,9,0,6,8,0,2,3] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e612728d1883162882),(357,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e612728d1883122082),(1072,p 0xa1082)] ?_
  decide +kernel

theorem step65224 : Forces 13 101 10 [1,0,7,0,4,0,9,6,8,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step65225 : Forces 13 101 10 [1,0,7,0,4,0,0,6,8,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30798 : Forces 13 101 9 [1,0,7,0,4,0,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step65220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65221⟩, True.intro⟩, step65222⟩, True.intro⟩, step65223⟩, step65224⟩, True.intro⟩, True.intro⟩, step65225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65226 : Forces 13 101 10 [1,0,7,0,4,0,0,6,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step65227 : Forces 13 101 10 [1,9,7,0,4,0,0,6,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step65228 : Forces 13 101 10 [1,0,7,9,4,0,0,6,0,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step65229 : Forces 13 101 10 [1,0,7,0,4,9,0,6,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step190978 : Forces 13 101 12 [1,0,7,0,4,0,9,6,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step411126 : Forces 13 101 15 [1,11,7,0,4,0,9,6,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step411127 : Forces 13 101 15 [1,11,7,14,4,0,9,6,0,8,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step411128 : Forces 13 101 15 [1,11,7,0,4,14,9,6,0,8,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step411129 : Forces 13 101 15 [1,11,7,0,4,0,9,6,14,8,2,3] [] Required := by
  refine priced 10002 [(667,p 0x44831468a41852082902),(1333,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step363007 : Forces 13 101 14 [1,11,7,0,4,0,9,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step411126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411127⟩, True.intro⟩, step411128⟩, True.intro⟩, True.intro⟩, step411129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278893 : Forces 13 101 13 [1,11,7,0,4,0,9,6,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step363007
  decide +kernel

theorem step190979 : Forces 13 101 12 [1,11,7,0,4,0,9,6,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step278893
  decide +kernel

theorem step190980 : Forces 13 101 12 [1,0,7,11,4,0,9,6,0,8,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step190981 : Forces 13 101 12 [1,0,7,0,4,11,9,6,0,8,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step190982 : Forces 13 101 12 [1,0,7,0,4,0,9,6,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step119982 : Forces 13 101 11 [1,0,7,0,4,0,9,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step190978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190979⟩, True.intro⟩, step190980⟩, True.intro⟩, step190981⟩, True.intro⟩, True.intro⟩, step190982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65230 : Forces 13 101 10 [1,0,7,0,4,0,9,6,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step119982
  decide +kernel

theorem step65231 : Forces 13 101 10 [1,0,7,0,4,0,0,6,9,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step30799 : Forces 13 101 9 [1,0,7,0,4,0,0,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step65226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65227⟩, True.intro⟩, step65228⟩, True.intro⟩, step65229⟩, step65230⟩, True.intro⟩, step65231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14081 : Forces 13 101 8 [1,0,7,0,4,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step30793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30794⟩, True.intro⟩, step30795⟩, True.intro⟩, step30796⟩, step30797⟩, True.intro⟩, step30798⟩, step30799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14082 : Forces 13 101 8 [1,0,0,7,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(57,p 0x65931283299262883106962882),(227,p 0x65931282e89062883106962882),(511,p 0x65931282689062883106962882),(228,p 0x65931282689062873105962882),(57,p 0x324a5244d18c50a1082),(170,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step30800 : Forces 13 101 9 [1,0,0,0,4,7,0,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step119983 : Forces 13 101 11 [1,8,0,0,4,7,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step278894 : Forces 13 101 13 [1,8,10,0,4,7,0,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step278895 : Forces 13 101 13 [1,8,10,12,4,7,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step278896 : Forces 13 101 13 [1,8,10,0,4,7,12,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step278897 : Forces 13 101 13 [1,8,10,0,4,7,0,6,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step363008 : Forces 13 101 14 [1,8,10,0,4,7,0,6,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step363009 : Forces 13 101 14 [1,8,10,13,4,7,0,6,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step363010 : Forces 13 101 14 [1,8,10,0,4,7,13,6,0,12,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step363011 : Forces 13 101 14 [1,8,10,0,4,7,0,6,13,12,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step278898 : Forces 13 101 13 [1,8,10,0,4,7,0,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step363008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363009⟩, True.intro⟩, True.intro⟩, step363010⟩, True.intro⟩, step363011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190983 : Forces 13 101 12 [1,8,10,0,4,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278895⟩, True.intro⟩, True.intro⟩, step278896⟩, True.intro⟩, step278897⟩, step278898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119984 : Forces 13 101 11 [1,8,10,0,4,7,0,6,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step190983
  decide +kernel

theorem step119985 : Forces 13 101 11 [1,8,0,10,4,7,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x1964c4a0992730839441c834518828c2),(477,p 0xc92948739c18c6)] ?_
  decide +kernel

theorem step278899 : Forces 13 101 13 [1,8,0,0,4,7,10,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step278900 : Forces 13 101 13 [1,8,12,0,4,7,10,6,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step278901 : Forces 13 101 13 [1,8,0,12,4,7,10,6,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step363012 : Forces 13 101 14 [1,8,0,0,4,7,10,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363013 : Forces 13 101 14 [1,8,13,0,4,7,10,6,12,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step363014 : Forces 13 101 14 [1,8,0,13,4,7,10,6,12,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step363015 : Forces 13 101 14 [1,8,0,0,4,7,10,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278902 : Forces 13 101 13 [1,8,0,0,4,7,10,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step363012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363013⟩, step363014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278903 : Forces 13 101 13 [1,8,0,0,4,7,10,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190984 : Forces 13 101 12 [1,8,0,0,4,7,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278900⟩, step278901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278902⟩, step278903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119986 : Forces 13 101 11 [1,8,0,0,4,7,10,6,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step190984
  decide +kernel

theorem step278904 : Forces 13 101 13 [1,8,0,0,4,7,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step363016 : Forces 13 101 14 [1,8,12,0,4,7,0,6,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363017 : Forces 13 101 14 [1,8,12,13,4,7,0,6,10,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step363018 : Forces 13 101 14 [1,8,12,0,4,7,13,6,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step411130 : Forces 13 101 15 [1,8,12,0,4,7,0,6,10,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step411131 : Forces 13 101 15 [1,8,12,14,4,7,0,6,10,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step411132 : Forces 13 101 15 [1,8,12,0,4,7,14,6,10,13,2,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step363019 : Forces 13 101 14 [1,8,12,0,4,7,0,6,10,13,2,3] [] Required := by
  refine splitGap ?_ step411130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411131⟩, True.intro⟩, True.intro⟩, step411132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278905 : Forces 13 101 13 [1,8,12,0,4,7,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step363016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363017⟩, True.intro⟩, True.intro⟩, step363018⟩, True.intro⟩, True.intro⟩, step363019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278906 : Forces 13 101 13 [1,8,0,12,4,7,0,6,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step363020 : Forces 13 101 14 [1,8,0,0,4,7,12,6,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step411133 : Forces 13 101 15 [1,8,13,0,4,7,12,6,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411134 : Forces 13 101 15 [1,8,13,14,4,7,12,6,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step411135 : Forces 13 101 15 [1,8,13,0,4,7,12,6,10,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step363021 : Forces 13 101 14 [1,8,13,0,4,7,12,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step411133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363022 : Forces 13 101 14 [1,8,0,13,4,7,12,6,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step363023 : Forces 13 101 14 [1,8,0,0,4,7,12,6,10,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step278907 : Forces 13 101 13 [1,8,0,0,4,7,12,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step363020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363021⟩, step363022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363024 : Forces 13 101 14 [1,8,0,0,4,7,0,6,10,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step363025 : Forces 13 101 14 [1,8,13,0,4,7,0,6,10,12,2,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step363026 : Forces 13 101 14 [1,8,0,13,4,7,0,6,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step363027 : Forces 13 101 14 [1,8,0,0,4,7,13,6,10,12,2,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step278908 : Forces 13 101 13 [1,8,0,0,4,7,0,6,10,12,2,3] [] Required := by
  refine splitGap ?_ step363024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363025⟩, step363026⟩, True.intro⟩, True.intro⟩, step363027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190985 : Forces 13 101 12 [1,8,0,0,4,7,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step278904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278905⟩, step278906⟩, True.intro⟩, True.intro⟩, step278907⟩, True.intro⟩, True.intro⟩, step278908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119987 : Forces 13 101 11 [1,8,0,0,4,7,0,6,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step190985
  decide +kernel

theorem step119988 : Forces 13 101 11 [1,8,0,0,4,7,0,6,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step65232 : Forces 13 101 10 [1,8,0,0,4,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119984⟩, step119985⟩, True.intro⟩, True.intro⟩, step119986⟩, True.intro⟩, step119987⟩, step119988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30801 : Forces 13 101 9 [1,8,0,0,4,7,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65232
  decide +kernel

theorem step65233 : Forces 13 101 10 [1,0,8,0,4,7,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step278909 : Forces 13 101 13 [1,9,8,0,4,7,0,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step278910 : Forces 13 101 13 [1,9,8,12,4,7,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step278911 : Forces 13 101 13 [1,9,8,0,4,7,12,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step278912 : Forces 13 101 13 [1,9,8,0,4,7,0,6,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step278913 : Forces 13 101 13 [1,9,8,0,4,7,0,6,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step190986 : Forces 13 101 12 [1,9,8,0,4,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278910⟩, True.intro⟩, True.intro⟩, step278911⟩, True.intro⟩, step278912⟩, step278913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119989 : Forces 13 101 11 [1,9,8,0,4,7,0,6,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step190986
  decide +kernel

theorem step65234 : Forces 13 101 10 [1,9,8,0,4,7,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119989
  decide +kernel

theorem step65235 : Forces 13 101 10 [1,0,8,9,4,7,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step65236 : Forces 13 101 10 [1,0,8,0,4,7,9,6,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step65237 : Forces 13 101 10 [1,0,8,0,4,7,0,6,9,0,2,3] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e612728d1883162882),(357,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e612728d1883122082),(1072,p 0xa1082)] ?_
  decide +kernel

theorem step65238 : Forces 13 101 10 [1,0,8,0,4,7,0,6,0,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step30802 : Forces 13 101 9 [1,0,8,0,4,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step65233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65234⟩, True.intro⟩, step65235⟩, True.intro⟩, True.intro⟩, step65236⟩, True.intro⟩, step65237⟩, step65238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30803 : Forces 13 101 9 [1,0,0,8,4,7,0,6,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step30804 : Forces 13 101 9 [1,0,0,0,4,7,8,6,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step30805 : Forces 13 101 9 [1,0,0,0,4,7,0,6,8,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x32629231482649cc24e51e6962882),(370,p 0x32629231482641cc20e51a58e1882),(741,p 0x38a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step30806 : Forces 13 101 9 [1,0,0,0,4,7,0,6,0,8,2,3] [] Required := by
  refine priced 9998 [(714,p 0x1931282641cc20e51e6922082),(238,p 0x1931282641cc20e51a58e1882),(238,p 0x1929282241cc20e51a58e1882),(1191,p 0x1ce71238a1082),(714,p 0x38a1082)] ?_
  decide +kernel

theorem step14083 : Forces 13 101 8 [1,0,0,0,4,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step30800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30801⟩, step30802⟩, step30803⟩, True.intro⟩, True.intro⟩, step30804⟩, True.intro⟩, step30805⟩, step30806⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
