import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36474 : Forces 13 101 9 [1,0,5,0,3,0,0,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step137156 : Forces 13 101 11 [1,8,5,0,3,0,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step137157 : Forces 13 101 11 [1,8,5,10,3,0,0,7,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step137158 : Forces 13 101 11 [1,8,5,0,3,10,0,7,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step213770 : Forces 13 101 12 [1,8,5,0,3,0,10,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213771 : Forces 13 101 12 [1,8,5,11,3,0,10,7,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213772 : Forces 13 101 12 [1,8,5,0,3,11,10,7,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step306324 : Forces 13 101 13 [1,8,5,0,3,0,10,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306325 : Forces 13 101 13 [1,8,5,12,3,0,10,7,11,0,4,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step446967 : Forces 13 101 17 [1,8,5,0,3,12,10,7,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446968 : Forces 13 101 17 [1,8,5,16,3,12,10,7,11,0,4,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step446969 : Forces 13 101 17 [1,8,5,0,3,12,10,7,11,16,4,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step439068 : Forces 13 101 16 [1,8,5,0,3,12,10,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step446967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419478 : Forces 13 101 15 [1,8,5,0,3,12,10,7,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step439068
  decide +kernel

theorem step379046 : Forces 13 101 14 [1,8,5,0,3,12,10,7,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step419478
  decide +kernel

theorem step306326 : Forces 13 101 13 [1,8,5,0,3,12,10,7,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step379046
  decide +kernel

theorem step306327 : Forces 13 101 13 [1,8,5,0,3,0,10,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step213773 : Forces 13 101 12 [1,8,5,0,3,0,10,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step306324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306325⟩, True.intro⟩, step306326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213774 : Forces 13 101 12 [1,8,5,0,3,0,10,7,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step137159 : Forces 13 101 11 [1,8,5,0,3,0,10,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step213770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213771⟩, True.intro⟩, step213772⟩, True.intro⟩, True.intro⟩, step213773⟩, step213774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213775 : Forces 13 101 12 [1,8,5,0,3,0,0,7,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step213776 : Forces 13 101 12 [1,8,5,11,3,0,0,7,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213777 : Forces 13 101 12 [1,8,5,0,3,11,0,7,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step306328 : Forces 13 101 13 [1,8,5,0,3,0,11,7,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306329 : Forces 13 101 13 [1,8,5,12,3,0,11,7,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step446970 : Forces 13 101 17 [1,8,5,0,3,12,11,7,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446971 : Forces 13 101 17 [1,8,5,16,3,12,11,7,10,0,4,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step446972 : Forces 13 101 17 [1,8,5,0,3,12,11,7,10,16,4,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step439069 : Forces 13 101 16 [1,8,5,0,3,12,11,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step446970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419479 : Forces 13 101 15 [1,8,5,0,3,12,11,7,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step439069
  decide +kernel

theorem step379047 : Forces 13 101 14 [1,8,5,0,3,12,11,7,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step419479
  decide +kernel

theorem step306330 : Forces 13 101 13 [1,8,5,0,3,12,11,7,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step379047
  decide +kernel

theorem step306331 : Forces 13 101 13 [1,8,5,0,3,0,11,7,10,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step213778 : Forces 13 101 12 [1,8,5,0,3,0,11,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step306328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306329⟩, True.intro⟩, step306330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213779 : Forces 13 101 12 [1,8,5,0,3,0,0,7,10,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137160 : Forces 13 101 11 [1,8,5,0,3,0,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step213775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213776⟩, True.intro⟩, step213777⟩, step213778⟩, True.intro⟩, True.intro⟩, step213779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137161 : Forces 13 101 11 [1,8,5,0,3,0,0,7,0,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step77090 : Forces 13 101 10 [1,8,5,0,3,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step137156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137157⟩, True.intro⟩, step137158⟩, step137159⟩, True.intro⟩, step137160⟩, step137161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36475 : Forces 13 101 9 [1,8,5,0,3,0,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77090
  decide +kernel

theorem step36476 : Forces 13 101 9 [1,0,5,8,3,0,0,7,0,0,4,2] [] Required := by
  refine priced 10001 [(385,p 0x32c9894154c8314418820c3162882),(384,p 0x32c989413447314318818c3162882),(385,p 0xcaa4a504cf18c5122082),(384,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step77091 : Forces 13 101 10 [1,0,5,0,3,8,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step306332 : Forces 13 101 13 [1,9,5,0,3,8,0,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step306333 : Forces 13 101 13 [1,9,5,12,3,8,0,7,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step379048 : Forces 13 101 14 [1,9,5,0,3,8,12,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step379049 : Forces 13 101 14 [1,9,5,13,3,8,12,7,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step379050 : Forces 13 101 14 [1,9,5,0,3,8,12,7,13,0,4,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step379051 : Forces 13 101 14 [1,9,5,0,3,8,12,7,0,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step306334 : Forces 13 101 13 [1,9,5,0,3,8,12,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step379048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379050⟩, step379051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379052 : Forces 13 101 14 [1,9,5,0,3,8,0,7,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379053 : Forces 13 101 14 [1,9,5,13,3,8,0,7,12,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446973 : Forces 13 101 17 [1,9,5,0,3,8,13,7,12,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446974 : Forces 13 101 17 [1,9,5,16,3,8,13,7,12,0,4,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step446975 : Forces 13 101 17 [1,9,5,0,3,8,13,7,12,16,4,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step439070 : Forces 13 101 16 [1,9,5,0,3,8,13,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step446973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419480 : Forces 13 101 15 [1,9,5,0,3,8,13,7,12,0,4,2] [] Required := by
  refine advance 0 3 ?_ step439070
  decide +kernel

theorem step379054 : Forces 13 101 14 [1,9,5,0,3,8,13,7,12,0,4,2] [] Required := by
  refine advance 1 3 ?_ step419480
  decide +kernel

theorem step379055 : Forces 13 101 14 [1,9,5,0,3,8,0,7,12,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step306335 : Forces 13 101 13 [1,9,5,0,3,8,0,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step379052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379053⟩, True.intro⟩, True.intro⟩, step379054⟩, True.intro⟩, True.intro⟩, step379055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379056 : Forces 13 101 14 [1,9,5,0,3,8,0,7,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379057 : Forces 13 101 14 [1,9,5,13,3,8,0,7,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step449960 : Forces 13 101 18 [1,9,5,0,3,8,13,7,0,12,4,2] [17] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step449961 : Forces 13 101 18 [1,9,5,17,3,8,13,7,0,12,4,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step449962 : Forces 13 101 18 [1,9,5,0,3,8,13,7,17,12,4,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step446976 : Forces 13 101 17 [1,9,5,0,3,8,13,7,0,12,4,2] [] Required := by
  refine splitGap ?_ step449960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439071 : Forces 13 101 16 [1,9,5,0,3,8,13,7,0,12,4,2] [] Required := by
  refine advance 9 11 ?_ step446976
  decide +kernel

theorem step419481 : Forces 13 101 15 [1,9,5,0,3,8,13,7,0,12,4,2] [] Required := by
  refine advance 0 3 ?_ step439071
  decide +kernel

theorem step379058 : Forces 13 101 14 [1,9,5,0,3,8,13,7,0,12,4,2] [] Required := by
  refine advance 1 3 ?_ step419481
  decide +kernel

theorem step379059 : Forces 13 101 14 [1,9,5,0,3,8,0,7,13,12,4,2] [] Required := by
  refine priced 10 [(1,p 0x990730839468c41852082902),(3,p 0x39ce)] ?_
  decide +kernel

theorem step306336 : Forces 13 101 13 [1,9,5,0,3,8,0,7,0,12,4,2] [] Required := by
  refine splitGap ?_ step379056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379057⟩, True.intro⟩, True.intro⟩, step379058⟩, True.intro⟩, step379059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213780 : Forces 13 101 12 [1,9,5,0,3,8,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step306332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306333⟩, True.intro⟩, True.intro⟩, step306334⟩, True.intro⟩, step306335⟩, step306336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137162 : Forces 13 101 11 [1,9,5,0,3,8,0,7,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step213780
  decide +kernel

theorem step77092 : Forces 13 101 10 [1,9,5,0,3,8,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137162
  decide +kernel

theorem step77093 : Forces 13 101 10 [1,0,5,9,3,8,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step137163 : Forces 13 101 11 [1,0,5,0,3,8,9,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step137164 : Forces 13 101 11 [1,10,5,0,3,8,9,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step137165 : Forces 13 101 11 [1,0,5,10,3,8,9,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step137166 : Forces 13 101 11 [1,0,5,0,3,8,9,7,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step137167 : Forces 13 101 11 [1,0,5,0,3,8,9,7,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step77094 : Forces 13 101 10 [1,0,5,0,3,8,9,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step137163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137164⟩, True.intro⟩, step137165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137166⟩, step137167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137168 : Forces 13 101 11 [1,0,5,0,3,8,0,7,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step137169 : Forces 13 101 11 [1,10,5,0,3,8,0,7,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step137170 : Forces 13 101 11 [1,0,5,10,3,8,0,7,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step137171 : Forces 13 101 11 [1,0,5,0,3,8,10,7,9,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a38f1c83162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step137172 : Forces 13 101 11 [1,0,5,0,3,8,0,7,9,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step77095 : Forces 13 101 10 [1,0,5,0,3,8,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step137168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137169⟩, True.intro⟩, step137170⟩, True.intro⟩, True.intro⟩, step137171⟩, True.intro⟩, True.intro⟩, step137172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137173 : Forces 13 101 11 [1,0,5,0,3,8,0,7,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step137174 : Forces 13 101 11 [1,10,5,0,3,8,0,7,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step137175 : Forces 13 101 11 [1,0,5,10,3,8,0,7,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step137176 : Forces 13 101 11 [1,0,5,0,3,8,10,7,0,9,4,2] [] Required := by
  refine priced 10000 [(714,p 0x19292812938d14830e1882),(1607,p 0xa92940b14830e1882),(179,p 0x25290e1882)] ?_
  decide +kernel

theorem step137177 : Forces 13 101 11 [1,0,5,0,3,8,0,7,10,9,4,2] [] Required := by
  refine priced 6 [(1,p 0x1120e610728d18830e1882)] ?_
  decide +kernel

theorem step77096 : Forces 13 101 10 [1,0,5,0,3,8,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step137173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137174⟩, True.intro⟩, step137175⟩, True.intro⟩, True.intro⟩, step137176⟩, True.intro⟩, step137177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36477 : Forces 13 101 9 [1,0,5,0,3,8,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step77091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77092⟩, True.intro⟩, step77093⟩, True.intro⟩, True.intro⟩, step77094⟩, True.intro⟩, step77095⟩, step77096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77097 : Forces 13 101 10 [1,0,5,0,3,0,8,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step77098 : Forces 13 101 10 [1,9,5,0,3,0,8,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step77099 : Forces 13 101 10 [1,0,5,9,3,0,8,7,0,0,4,2] [] Required := by
  refine priced 10002 [(313,p 0x1964c4a05a4e44831439881cc3162882),(187,p 0x1964a4a04a4e44831439881cc3162882),(313,p 0x1964a4a04a4e448314398818c3162882),(437,p 0xcb2525025271e398a18c4162882)] ?_
  decide +kernel

theorem step77100 : Forces 13 101 10 [1,0,5,0,3,9,8,7,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step137178 : Forces 13 101 11 [1,0,5,0,3,0,8,7,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step137179 : Forces 13 101 11 [1,10,5,0,3,0,8,7,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step137180 : Forces 13 101 11 [1,0,5,10,3,0,8,7,9,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step137181 : Forces 13 101 11 [1,0,5,0,3,10,8,7,9,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a38f1c83162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step137182 : Forces 13 101 11 [1,0,5,0,3,0,8,7,9,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step77101 : Forces 13 101 10 [1,0,5,0,3,0,8,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step137178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137179⟩, True.intro⟩, step137180⟩, True.intro⟩, step137181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77102 : Forces 13 101 10 [1,0,5,0,3,0,8,7,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step36478 : Forces 13 101 9 [1,0,5,0,3,0,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step77097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77098⟩, True.intro⟩, step77099⟩, True.intro⟩, step77100⟩, True.intro⟩, True.intro⟩, step77101⟩, step77102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77103 : Forces 13 101 10 [1,0,5,0,3,0,0,7,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step77104 : Forces 13 101 10 [1,9,5,0,3,0,0,7,8,0,4,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77105 : Forces 13 101 10 [1,0,5,9,3,0,0,7,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c5209a6418a1cc4162882)] ?_
  decide +kernel

theorem step137183 : Forces 13 101 11 [1,0,5,0,3,9,0,7,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step137184 : Forces 13 101 11 [1,10,5,0,3,9,0,7,8,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step137185 : Forces 13 101 11 [1,0,5,10,3,9,0,7,8,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step137186 : Forces 13 101 11 [1,0,5,0,3,9,10,7,8,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a38f1c83162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step137187 : Forces 13 101 11 [1,0,5,0,3,9,0,7,8,10,4,2] [] Required := by
  refine priced 6 [(1,p 0x1120e610728d18830e1882)] ?_
  decide +kernel

theorem step77106 : Forces 13 101 10 [1,0,5,0,3,9,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step137183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137184⟩, True.intro⟩, step137185⟩, True.intro⟩, True.intro⟩, step137186⟩, True.intro⟩, True.intro⟩, step137187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137188 : Forces 13 101 11 [1,0,5,0,3,0,9,7,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step137189 : Forces 13 101 11 [1,10,5,0,3,0,9,7,8,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step137190 : Forces 13 101 11 [1,0,5,10,3,0,9,7,8,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step137191 : Forces 13 101 11 [1,0,5,0,3,10,9,7,8,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a38f1c83162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step137192 : Forces 13 101 11 [1,0,5,0,3,0,9,7,8,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step77107 : Forces 13 101 10 [1,0,5,0,3,0,9,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step137188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137189⟩, True.intro⟩, step137190⟩, True.intro⟩, step137191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77108 : Forces 13 101 10 [1,0,5,0,3,0,0,7,8,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step36479 : Forces 13 101 9 [1,0,5,0,3,0,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step77103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77104⟩, True.intro⟩, step77105⟩, True.intro⟩, step77106⟩, step77107⟩, True.intro⟩, True.intro⟩, step77108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77109 : Forces 13 101 10 [1,0,5,0,3,0,0,7,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step77110 : Forces 13 101 10 [1,9,5,0,3,0,0,7,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step77111 : Forces 13 101 10 [1,0,5,9,3,0,0,7,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step77112 : Forces 13 101 10 [1,0,5,0,3,9,0,7,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step137193 : Forces 13 101 11 [1,0,5,0,3,0,9,7,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step137194 : Forces 13 101 11 [1,10,5,0,3,0,9,7,0,8,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step137195 : Forces 13 101 11 [1,0,5,10,3,0,9,7,0,8,4,2] [] Required := by
  refine priced 9998 [(294,p 0x64c4a0524e44831441881cc3162882),(882,p 0x326250447314318818c3162882),(295,p 0xd18c50a1082)] ?_
  decide +kernel

theorem step213781 : Forces 13 101 12 [1,0,5,0,3,10,9,7,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step213782 : Forces 13 101 12 [1,11,5,0,3,10,9,7,0,8,4,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step213783 : Forces 13 101 12 [1,0,5,11,3,10,9,7,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step213784 : Forces 13 101 12 [1,0,5,0,3,10,9,7,11,8,4,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step137196 : Forces 13 101 11 [1,0,5,0,3,10,9,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step213781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213782⟩, True.intro⟩, step213783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137197 : Forces 13 101 11 [1,0,5,0,3,0,9,7,10,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step77113 : Forces 13 101 10 [1,0,5,0,3,0,9,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step137193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137194⟩, True.intro⟩, step137195⟩, True.intro⟩, step137196⟩, True.intro⟩, True.intro⟩, step137197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77114 : Forces 13 101 10 [1,0,5,0,3,0,0,7,9,8,4,2] [] Required := by
  refine priced 10000 [(48,p 0x2ea92629120831a3082),(104,p 0x2ea92628f1c831a3082),(48,p 0x2ea90628f1c831a3082),(19,p 0x2e890628f1c83162882),(200,p 0x2e890628d1883162882),(219,p 0x2a890628d1883162882),(19,p 0x2288e628d1483162882),(95,p 0x2288e628b1483122082),(19,p 0x2288c628b1483122082),(915,p 0x2278c628910830e1882)] ?_
  decide +kernel

theorem step36480 : Forces 13 101 9 [1,0,5,0,3,0,0,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step77109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77110⟩, True.intro⟩, step77111⟩, True.intro⟩, step77112⟩, step77113⟩, True.intro⟩, step77114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16369 : Forces 13 101 8 [1,0,5,0,3,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step36474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36475⟩, True.intro⟩, step36476⟩, True.intro⟩, step36477⟩, step36478⟩, True.intro⟩, step36479⟩, step36480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36481 : Forces 13 101 9 [1,0,5,0,3,0,0,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step137198 : Forces 13 101 11 [1,8,5,0,3,0,0,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step137199 : Forces 13 101 11 [1,8,5,10,3,0,0,0,7,0,4,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step137200 : Forces 13 101 11 [1,8,5,0,3,10,0,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step213785 : Forces 13 101 12 [1,8,5,0,3,0,10,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213786 : Forces 13 101 12 [1,8,5,11,3,0,10,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213787 : Forces 13 101 12 [1,8,5,0,3,11,10,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step306337 : Forces 13 101 13 [1,8,5,0,3,0,10,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306338 : Forces 13 101 13 [1,8,5,12,3,0,10,11,7,0,4,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step446977 : Forces 13 101 17 [1,8,5,0,3,12,10,11,7,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446978 : Forces 13 101 17 [1,8,5,16,3,12,10,11,7,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step446979 : Forces 13 101 17 [1,8,5,0,3,12,10,11,7,16,4,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step439072 : Forces 13 101 16 [1,8,5,0,3,12,10,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step446977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419482 : Forces 13 101 15 [1,8,5,0,3,12,10,11,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step439072
  decide +kernel

theorem step379060 : Forces 13 101 14 [1,8,5,0,3,12,10,11,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step419482
  decide +kernel

theorem step306339 : Forces 13 101 13 [1,8,5,0,3,12,10,11,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step379060
  decide +kernel

theorem step306340 : Forces 13 101 13 [1,8,5,0,3,0,10,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step213788 : Forces 13 101 12 [1,8,5,0,3,0,10,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step306337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306338⟩, True.intro⟩, step306339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213789 : Forces 13 101 12 [1,8,5,0,3,0,10,0,7,11,4,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458a41842082102),(1,p 0x990838f1cc5162106),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step137201 : Forces 13 101 11 [1,8,5,0,3,0,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step213785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213786⟩, True.intro⟩, step213787⟩, True.intro⟩, step213788⟩, True.intro⟩, step213789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213790 : Forces 13 101 12 [1,8,5,0,3,0,0,10,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step213791 : Forces 13 101 12 [1,8,5,11,3,0,0,10,7,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213792 : Forces 13 101 12 [1,8,5,0,3,11,0,10,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step306341 : Forces 13 101 13 [1,8,5,0,3,0,11,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306342 : Forces 13 101 13 [1,8,5,12,3,0,11,10,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step446980 : Forces 13 101 17 [1,8,5,0,3,12,11,10,7,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446981 : Forces 13 101 17 [1,8,5,16,3,12,11,10,7,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step446982 : Forces 13 101 17 [1,8,5,0,3,12,11,10,7,16,4,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step439073 : Forces 13 101 16 [1,8,5,0,3,12,11,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step446980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419483 : Forces 13 101 15 [1,8,5,0,3,12,11,10,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step439073
  decide +kernel

theorem step379061 : Forces 13 101 14 [1,8,5,0,3,12,11,10,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step419483
  decide +kernel

theorem step306343 : Forces 13 101 13 [1,8,5,0,3,12,11,10,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step379061
  decide +kernel

theorem step306344 : Forces 13 101 13 [1,8,5,0,3,0,11,10,7,12,4,2] [] Required := by
  refine priced 10000 [(1667,p 0xf18c5162906),(1666,p 0x3c63142908)] ?_
  decide +kernel

theorem step213793 : Forces 13 101 12 [1,8,5,0,3,0,11,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step306341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306342⟩, True.intro⟩, step306343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213794 : Forces 13 101 12 [1,8,5,0,3,0,0,10,7,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137202 : Forces 13 101 11 [1,8,5,0,3,0,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step213790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213791⟩, True.intro⟩, step213792⟩, step213793⟩, True.intro⟩, True.intro⟩, step213794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137203 : Forces 13 101 11 [1,8,5,0,3,0,0,0,7,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step77115 : Forces 13 101 10 [1,8,5,0,3,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step137198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137199⟩, True.intro⟩, step137200⟩, step137201⟩, step137202⟩, True.intro⟩, step137203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36482 : Forces 13 101 9 [1,8,5,0,3,0,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77115
  decide +kernel

theorem step36483 : Forces 13 101 9 [1,0,5,8,3,0,0,0,7,0,4,2] [] Required := by
  refine priced 10000 [(227,p 0x3262926534c8314398818c31a3082),(455,p 0x193149329a6418a1cc4162882),(113,p 0x1931492e9a2398a1cc4162882),(114,p 0x1931492a9a2398a1cc4162882),(114,p 0x1931492a9a2398a18c4162882),(113,p 0x193149269a2398a18c4122082),(114,p 0xc98a4934cd18c5122082)] ?_
  decide +kernel

theorem step77116 : Forces 13 101 10 [1,0,5,0,3,8,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step306345 : Forces 13 101 13 [1,9,5,0,3,8,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step306346 : Forces 13 101 13 [1,9,5,12,3,8,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step379062 : Forces 13 101 14 [1,9,5,0,3,8,12,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379063 : Forces 13 101 14 [1,9,5,13,3,8,12,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step379064 : Forces 13 101 14 [1,9,5,0,3,8,12,13,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step379065 : Forces 13 101 14 [1,9,5,0,3,8,12,0,7,13,4,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step306347 : Forces 13 101 13 [1,9,5,0,3,8,12,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step379062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379064⟩, True.intro⟩, step379065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379066 : Forces 13 101 14 [1,9,5,0,3,8,0,12,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379067 : Forces 13 101 14 [1,9,5,13,3,8,0,12,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446983 : Forces 13 101 17 [1,9,5,0,3,8,13,12,7,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446984 : Forces 13 101 17 [1,9,5,16,3,8,13,12,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step449963 : Forces 13 101 18 [1,9,5,0,3,8,13,12,7,16,4,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449964 : Forces 13 101 18 [1,9,5,17,3,8,13,12,7,16,4,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step446985 : Forces 13 101 17 [1,9,5,0,3,8,13,12,7,16,4,2] [] Required := by
  refine splitGap ?_ step449963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439074 : Forces 13 101 16 [1,9,5,0,3,8,13,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step446983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419484 : Forces 13 101 15 [1,9,5,0,3,8,13,12,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step439074
  decide +kernel

theorem step379068 : Forces 13 101 14 [1,9,5,0,3,8,13,12,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step419484
  decide +kernel

theorem step379069 : Forces 13 101 14 [1,9,5,0,3,8,0,12,7,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step306348 : Forces 13 101 13 [1,9,5,0,3,8,0,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step379066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379067⟩, True.intro⟩, True.intro⟩, step379068⟩, True.intro⟩, True.intro⟩, step379069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306349 : Forces 13 101 13 [1,9,5,0,3,8,0,0,7,12,4,2] [] Required := by
  refine priced 5 [(1,p 0x9a239cc1ce51a2906),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step213795 : Forces 13 101 12 [1,9,5,0,3,8,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306346⟩, True.intro⟩, True.intro⟩, step306347⟩, step306348⟩, True.intro⟩, step306349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137204 : Forces 13 101 11 [1,9,5,0,3,8,0,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step213795
  decide +kernel

theorem step77117 : Forces 13 101 10 [1,9,5,0,3,8,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137204
  decide +kernel

theorem step77118 : Forces 13 101 10 [1,0,5,9,3,8,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step137205 : Forces 13 101 11 [1,0,5,0,3,8,9,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step137206 : Forces 13 101 11 [1,10,5,0,3,8,9,0,7,0,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step137207 : Forces 13 101 11 [1,0,5,10,3,8,9,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step137208 : Forces 13 101 11 [1,0,5,0,3,8,9,10,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step137209 : Forces 13 101 11 [1,0,5,0,3,8,9,0,7,10,4,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step77119 : Forces 13 101 10 [1,0,5,0,3,8,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step137205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137206⟩, True.intro⟩, step137207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137208⟩, True.intro⟩, step137209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137210 : Forces 13 101 11 [1,0,5,0,3,8,0,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step137211 : Forces 13 101 11 [1,10,5,0,3,8,0,9,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step137212 : Forces 13 101 11 [1,0,5,10,3,8,0,9,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step137213 : Forces 13 101 11 [1,0,5,0,3,8,10,9,7,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a38f1c83162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step137214 : Forces 13 101 11 [1,0,5,0,3,8,0,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step77120 : Forces 13 101 10 [1,0,5,0,3,8,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step137210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137211⟩, True.intro⟩, step137212⟩, True.intro⟩, True.intro⟩, step137213⟩, True.intro⟩, True.intro⟩, step137214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77121 : Forces 13 101 10 [1,0,5,0,3,8,0,0,7,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728b14830e1882)] ?_
  decide +kernel

theorem step36484 : Forces 13 101 9 [1,0,5,0,3,8,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step77116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77117⟩, True.intro⟩, step77118⟩, True.intro⟩, True.intro⟩, step77119⟩, step77120⟩, True.intro⟩, step77121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77122 : Forces 13 101 10 [1,0,5,0,3,0,8,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step213796 : Forces 13 101 12 [1,9,5,0,3,0,8,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213797 : Forces 13 101 12 [1,9,5,11,3,0,8,0,7,0,4,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213798 : Forces 13 101 12 [1,9,5,0,3,11,8,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step306350 : Forces 13 101 13 [1,9,5,0,3,0,8,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306351 : Forces 13 101 13 [1,9,5,12,3,0,8,11,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step306352 : Forces 13 101 13 [1,9,5,0,3,12,8,11,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step306353 : Forces 13 101 13 [1,9,5,0,3,0,8,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step213799 : Forces 13 101 12 [1,9,5,0,3,0,8,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step306350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306351⟩, True.intro⟩, step306352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213800 : Forces 13 101 12 [1,9,5,0,3,0,8,0,7,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step137215 : Forces 13 101 11 [1,9,5,0,3,0,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step213796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213797⟩, True.intro⟩, step213798⟩, True.intro⟩, step213799⟩, True.intro⟩, step213800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77123 : Forces 13 101 10 [1,9,5,0,3,0,8,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137215
  decide +kernel

theorem step77124 : Forces 13 101 10 [1,0,5,9,3,0,8,0,7,0,4,2] [] Required := by
  refine priced 400 [(1,p 0x193149324a0e4c9314498820c31e3882),(28,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a495250726418a1cc4162882),(10,p 0xc98a493250722398a18c4162882),(2,p 0xc98a49325071e398a18c4162882),(10,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step137216 : Forces 13 101 11 [1,0,5,0,3,9,8,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step379070 : Forces 13 101 14 [1,10,5,0,3,9,8,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379071 : Forces 13 101 14 [1,10,5,13,3,9,8,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step379072 : Forces 13 101 14 [1,10,5,0,3,9,8,13,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step379073 : Forces 13 101 14 [1,10,5,0,3,9,8,0,7,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step306354 : Forces 13 101 13 [1,10,5,0,3,9,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step379070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379072⟩, True.intro⟩, step379073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213801 : Forces 13 101 12 [1,10,5,0,3,9,8,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306354
  decide +kernel

theorem step137217 : Forces 13 101 11 [1,10,5,0,3,9,8,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step213801
  decide +kernel

theorem step137218 : Forces 13 101 11 [1,0,5,10,3,9,8,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step137219 : Forces 13 101 11 [1,0,5,0,3,9,8,10,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step137220 : Forces 13 101 11 [1,0,5,0,3,9,8,0,7,10,4,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step77125 : Forces 13 101 10 [1,0,5,0,3,9,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step137216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137217⟩, True.intro⟩, step137218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137219⟩, True.intro⟩, step137220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137221 : Forces 13 101 11 [1,0,5,0,3,0,8,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step137222 : Forces 13 101 11 [1,10,5,0,3,0,8,9,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step137223 : Forces 13 101 11 [1,0,5,10,3,0,8,9,7,0,4,2] [] Required := by
  refine priced 10001 [(577,p 0xc98a48c520528e4c831439881cc3162882),(192,p 0x326292294822398a18c4162882),(289,p 0x19314922398a18c4162882),(192,p 0xc98a48f1cc5162882)] ?_
  decide +kernel

theorem step137224 : Forces 13 101 11 [1,0,5,0,3,10,8,9,7,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a38f1c83162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step137225 : Forces 13 101 11 [1,0,5,0,3,0,8,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step77126 : Forces 13 101 10 [1,0,5,0,3,0,8,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step137221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137222⟩, True.intro⟩, step137223⟩, True.intro⟩, step137224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77127 : Forces 13 101 10 [1,0,5,0,3,0,8,0,7,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36485 : Forces 13 101 9 [1,0,5,0,3,0,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step77122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77123⟩, True.intro⟩, step77124⟩, True.intro⟩, step77125⟩, True.intro⟩, step77126⟩, True.intro⟩, step77127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77128 : Forces 13 101 10 [1,0,5,0,3,0,0,8,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step77129 : Forces 13 101 10 [1,9,5,0,3,0,0,8,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77130 : Forces 13 101 10 [1,0,5,9,3,0,0,8,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c5209a6418a1cc4162882)] ?_
  decide +kernel

theorem step137226 : Forces 13 101 11 [1,0,5,0,3,9,0,8,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step137227 : Forces 13 101 11 [1,10,5,0,3,9,0,8,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step137228 : Forces 13 101 11 [1,0,5,10,3,9,0,8,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step137229 : Forces 13 101 11 [1,0,5,0,3,9,10,8,7,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a38f1c83162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step137230 : Forces 13 101 11 [1,0,5,0,3,9,0,8,7,10,4,2] [] Required := by
  refine priced 10000 [(667,p 0x1320e610728d1883162882),(666,p 0x1120e60e728d14830e1882),(1000,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step77131 : Forces 13 101 10 [1,0,5,0,3,9,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step137226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137227⟩, True.intro⟩, step137228⟩, True.intro⟩, True.intro⟩, step137229⟩, True.intro⟩, True.intro⟩, step137230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137231 : Forces 13 101 11 [1,0,5,0,3,0,9,8,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step137232 : Forces 13 101 11 [1,10,5,0,3,0,9,8,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step137233 : Forces 13 101 11 [1,0,5,10,3,0,9,8,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step137234 : Forces 13 101 11 [1,0,5,0,3,10,9,8,7,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a38f1c83162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step137235 : Forces 13 101 11 [1,0,5,0,3,0,9,8,7,10,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step77132 : Forces 13 101 10 [1,0,5,0,3,0,9,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step137231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137232⟩, True.intro⟩, step137233⟩, True.intro⟩, step137234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77133 : Forces 13 101 10 [1,0,5,0,3,0,0,8,7,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step36486 : Forces 13 101 9 [1,0,5,0,3,0,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step77128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77129⟩, True.intro⟩, step77130⟩, True.intro⟩, step77131⟩, step77132⟩, True.intro⟩, True.intro⟩, step77133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36487 : Forces 13 101 9 [1,0,5,0,3,0,0,0,7,8,4,2] [] Required := by
  refine priced 8 [(1,p 0xaa678e628b14830e1882),(1,p 0x9a278c628b14830e1882)] ?_
  decide +kernel

theorem step16370 : Forces 13 101 8 [1,0,5,0,3,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step36481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36482⟩, True.intro⟩, step36483⟩, True.intro⟩, step36484⟩, step36485⟩, step36486⟩, True.intro⟩, step36487⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
