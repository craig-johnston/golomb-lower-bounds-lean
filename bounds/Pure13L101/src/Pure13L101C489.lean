import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step61485 : Forces 13 101 10 [1,5,0,0,0,8,0,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step114246 : Forces 13 101 11 [1,5,9,0,0,8,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step182356 : Forces 13 101 12 [1,5,9,10,0,8,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step182357 : Forces 13 101 12 [1,5,9,10,11,8,0,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step182358 : Forces 13 101 12 [1,5,9,10,0,8,11,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step182359 : Forces 13 101 12 [1,5,9,10,0,8,0,11,2,0,4,3] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520992730f18a40a51852882942),(588,p 0x3262922d482649cc3c62902946),(1765,p 0x739c294a)] ?_
  decide +kernel

theorem step182360 : Forces 13 101 12 [1,5,9,10,0,8,0,0,2,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step114247 : Forces 13 101 11 [1,5,9,10,0,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182357⟩, True.intro⟩, step182358⟩, step182359⟩, True.intro⟩, step182360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182361 : Forces 13 101 12 [1,5,9,0,10,8,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step270092 : Forces 13 101 13 [1,5,9,11,10,8,0,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step270093 : Forces 13 101 13 [1,5,9,11,10,8,12,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step270094 : Forces 13 101 13 [1,5,9,11,10,8,0,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270095 : Forces 13 101 13 [1,5,9,11,10,8,0,0,2,12,4,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step182362 : Forces 13 101 12 [1,5,9,11,10,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270093⟩, step270094⟩, True.intro⟩, step270095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270096 : Forces 13 101 13 [1,5,9,0,10,8,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358812 : Forces 13 101 14 [1,5,9,12,10,8,11,0,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358813 : Forces 13 101 14 [1,5,9,12,10,8,11,13,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358814 : Forces 13 101 14 [1,5,9,12,10,8,11,0,2,13,4,3] [] Required := by
  refine collision 3 5 8 12 22 ?_
  decide +kernel

theorem step270097 : Forces 13 101 13 [1,5,9,12,10,8,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step358812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358813⟩, True.intro⟩, step358814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270098 : Forces 13 101 13 [1,5,9,0,10,8,11,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270099 : Forces 13 101 13 [1,5,9,0,10,8,11,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182363 : Forces 13 101 12 [1,5,9,0,10,8,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270098⟩, True.intro⟩, step270099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270100 : Forces 13 101 13 [1,5,9,0,10,8,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step270101 : Forces 13 101 13 [1,5,9,12,10,8,0,11,2,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939839ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step445195 : Forces 13 101 17 [1,5,9,0,10,8,12,11,2,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445196 : Forces 13 101 17 [1,5,9,16,10,8,12,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step445197 : Forces 13 101 17 [1,5,9,0,10,8,12,11,2,16,4,3] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step434195 : Forces 13 101 16 [1,5,9,0,10,8,12,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step445195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408903 : Forces 13 101 15 [1,5,9,0,10,8,12,11,2,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434195
  decide +kernel

theorem step358815 : Forces 13 101 14 [1,5,9,0,10,8,12,11,2,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408903
  decide +kernel

theorem step270102 : Forces 13 101 13 [1,5,9,0,10,8,12,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358815
  decide +kernel

theorem step270103 : Forces 13 101 13 [1,5,9,0,10,8,0,11,2,12,4,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step182364 : Forces 13 101 12 [1,5,9,0,10,8,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270101⟩, True.intro⟩, True.intro⟩, step270102⟩, True.intro⟩, True.intro⟩, step270103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182365 : Forces 13 101 12 [1,5,9,0,10,8,0,0,2,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step114248 : Forces 13 101 11 [1,5,9,0,10,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182362⟩, True.intro⟩, True.intro⟩, step182363⟩, step182364⟩, True.intro⟩, step182365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182366 : Forces 13 101 12 [1,5,9,0,0,8,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step270104 : Forces 13 101 13 [1,5,9,11,0,8,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step270105 : Forces 13 101 13 [1,5,9,11,12,8,10,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step270106 : Forces 13 101 13 [1,5,9,11,0,8,10,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270107 : Forces 13 101 13 [1,5,9,11,0,8,10,0,2,12,4,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step182367 : Forces 13 101 12 [1,5,9,11,0,8,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270105⟩, True.intro⟩, True.intro⟩, step270106⟩, True.intro⟩, step270107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270108 : Forces 13 101 13 [1,5,9,0,11,8,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358816 : Forces 13 101 14 [1,5,9,12,11,8,10,0,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358817 : Forces 13 101 14 [1,5,9,12,11,8,10,13,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358818 : Forces 13 101 14 [1,5,9,12,11,8,10,0,2,13,4,3] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step270109 : Forces 13 101 13 [1,5,9,12,11,8,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step358816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358817⟩, True.intro⟩, step358818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270110 : Forces 13 101 13 [1,5,9,0,11,8,10,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270111 : Forces 13 101 13 [1,5,9,0,11,8,10,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182368 : Forces 13 101 12 [1,5,9,0,11,8,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270110⟩, True.intro⟩, step270111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270112 : Forces 13 101 13 [1,5,9,0,0,8,10,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step270113 : Forces 13 101 13 [1,5,9,12,0,8,10,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step445198 : Forces 13 101 17 [1,5,9,0,12,8,10,11,2,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445199 : Forces 13 101 17 [1,5,9,16,12,8,10,11,2,0,4,3] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step445200 : Forces 13 101 17 [1,5,9,0,12,8,10,11,2,16,4,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step434196 : Forces 13 101 16 [1,5,9,0,12,8,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step445198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408904 : Forces 13 101 15 [1,5,9,0,12,8,10,11,2,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434196
  decide +kernel

theorem step358819 : Forces 13 101 14 [1,5,9,0,12,8,10,11,2,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408904
  decide +kernel

theorem step270114 : Forces 13 101 13 [1,5,9,0,12,8,10,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358819
  decide +kernel

theorem step270115 : Forces 13 101 13 [1,5,9,0,0,8,10,11,2,12,4,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step182369 : Forces 13 101 12 [1,5,9,0,0,8,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270113⟩, step270114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182370 : Forces 13 101 12 [1,5,9,0,0,8,10,0,2,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step114249 : Forces 13 101 11 [1,5,9,0,0,8,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182367⟩, step182368⟩, True.intro⟩, True.intro⟩, step182369⟩, True.intro⟩, step182370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182371 : Forces 13 101 12 [1,5,9,0,0,8,0,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step182372 : Forces 13 101 12 [1,5,9,11,0,8,0,10,2,0,4,3] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520992730f18a40a51852882942),(588,p 0x3262922d482649cc3c62902946),(1765,p 0x739c294a)] ?_
  decide +kernel

theorem step358820 : Forces 13 101 14 [1,5,9,0,11,8,0,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step358821 : Forces 13 101 14 [1,5,9,13,11,8,0,10,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step445201 : Forces 13 101 17 [1,5,9,0,11,8,13,10,2,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445202 : Forces 13 101 17 [1,5,9,16,11,8,13,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step445203 : Forces 13 101 17 [1,5,9,0,11,8,13,10,2,16,4,3] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step434197 : Forces 13 101 16 [1,5,9,0,11,8,13,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step445201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408905 : Forces 13 101 15 [1,5,9,0,11,8,13,10,2,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434197
  decide +kernel

theorem step358822 : Forces 13 101 14 [1,5,9,0,11,8,13,10,2,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408905
  decide +kernel

theorem step358823 : Forces 13 101 14 [1,5,9,0,11,8,0,10,2,13,4,3] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step270116 : Forces 13 101 13 [1,5,9,0,11,8,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358821⟩, True.intro⟩, True.intro⟩, step358822⟩, True.intro⟩, True.intro⟩, step358823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182373 : Forces 13 101 12 [1,5,9,0,11,8,0,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270116
  decide +kernel

theorem step182374 : Forces 13 101 12 [1,5,9,0,0,8,11,10,2,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x3262922d481e58841842082102),(3,p 0x162108)] ?_
  decide +kernel

theorem step182375 : Forces 13 101 12 [1,5,9,0,0,8,0,10,2,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step114250 : Forces 13 101 11 [1,5,9,0,0,8,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182372⟩, step182373⟩, True.intro⟩, step182374⟩, True.intro⟩, True.intro⟩, step182375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114251 : Forces 13 101 11 [1,5,9,0,0,8,0,0,2,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step61486 : Forces 13 101 10 [1,5,9,0,0,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114247⟩, step114248⟩, True.intro⟩, step114249⟩, step114250⟩, True.intro⟩, step114251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114252 : Forces 13 101 11 [1,5,0,9,0,8,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182376 : Forces 13 101 12 [1,5,10,9,0,8,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step182377 : Forces 13 101 12 [1,5,10,9,11,8,0,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step182378 : Forces 13 101 12 [1,5,10,9,0,8,11,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step270117 : Forces 13 101 13 [1,5,10,9,0,8,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step270118 : Forces 13 101 13 [1,5,10,9,12,8,0,11,2,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939839ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step270119 : Forces 13 101 13 [1,5,10,9,0,8,12,11,2,0,4,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step270120 : Forces 13 101 13 [1,5,10,9,0,8,0,11,2,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step182379 : Forces 13 101 12 [1,5,10,9,0,8,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270118⟩, True.intro⟩, step270119⟩, True.intro⟩, True.intro⟩, step270120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182380 : Forces 13 101 12 [1,5,10,9,0,8,0,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114253 : Forces 13 101 11 [1,5,10,9,0,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182377⟩, True.intro⟩, step182378⟩, step182379⟩, True.intro⟩, step182380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182381 : Forces 13 101 12 [1,5,0,9,10,8,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step182382 : Forces 13 101 12 [1,5,11,9,10,8,0,0,2,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x1931492e992730739439c8)] ?_
  decide +kernel

theorem step182383 : Forces 13 101 12 [1,5,0,9,10,8,11,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step270121 : Forces 13 101 13 [1,5,0,9,10,8,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step270122 : Forces 13 101 13 [1,5,12,9,10,8,0,11,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step408906 : Forces 13 101 15 [1,5,0,9,10,8,12,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408907 : Forces 13 101 15 [1,5,14,9,10,8,12,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step408908 : Forces 13 101 15 [1,5,0,9,10,8,12,11,2,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step358824 : Forces 13 101 14 [1,5,0,9,10,8,12,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270123 : Forces 13 101 13 [1,5,0,9,10,8,12,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358824
  decide +kernel

theorem step270124 : Forces 13 101 13 [1,5,0,9,10,8,0,11,2,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step182384 : Forces 13 101 12 [1,5,0,9,10,8,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270123⟩, True.intro⟩, True.intro⟩, step270124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182385 : Forces 13 101 12 [1,5,0,9,10,8,0,0,2,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step114254 : Forces 13 101 11 [1,5,0,9,10,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182383⟩, step182384⟩, True.intro⟩, step182385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182386 : Forces 13 101 12 [1,5,0,9,0,8,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step270125 : Forces 13 101 13 [1,5,11,9,0,8,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step270126 : Forces 13 101 13 [1,5,11,9,12,8,10,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step358825 : Forces 13 101 14 [1,5,11,9,0,8,10,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step358826 : Forces 13 101 14 [1,5,11,9,13,8,10,12,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step358827 : Forces 13 101 14 [1,5,11,9,0,8,10,12,2,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step270127 : Forces 13 101 13 [1,5,11,9,0,8,10,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270128 : Forces 13 101 13 [1,5,11,9,0,8,10,0,2,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step182387 : Forces 13 101 12 [1,5,11,9,0,8,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270126⟩, True.intro⟩, True.intro⟩, step270127⟩, True.intro⟩, step270128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270129 : Forces 13 101 13 [1,5,0,9,11,8,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270130 : Forces 13 101 13 [1,5,12,9,11,8,10,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step358828 : Forces 13 101 14 [1,5,0,9,11,8,10,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358829 : Forces 13 101 14 [1,5,13,9,11,8,10,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step358830 : Forces 13 101 14 [1,5,0,9,11,8,10,12,2,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step270131 : Forces 13 101 13 [1,5,0,9,11,8,10,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270132 : Forces 13 101 13 [1,5,0,9,11,8,10,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182388 : Forces 13 101 12 [1,5,0,9,11,8,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270131⟩, True.intro⟩, step270132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270133 : Forces 13 101 13 [1,5,0,9,0,8,10,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270134 : Forces 13 101 13 [1,5,12,9,0,8,10,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step270135 : Forces 13 101 13 [1,5,0,9,12,8,10,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step270136 : Forces 13 101 13 [1,5,0,9,0,8,10,11,2,12,4,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step182389 : Forces 13 101 12 [1,5,0,9,0,8,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270134⟩, True.intro⟩, step270135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182390 : Forces 13 101 12 [1,5,0,9,0,8,10,0,2,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step114255 : Forces 13 101 11 [1,5,0,9,0,8,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182387⟩, True.intro⟩, step182388⟩, True.intro⟩, True.intro⟩, step182389⟩, True.intro⟩, step182390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182391 : Forces 13 101 12 [1,5,0,9,0,8,0,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358831 : Forces 13 101 14 [1,5,11,9,0,8,0,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408909 : Forces 13 101 15 [1,5,11,9,13,8,0,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408910 : Forces 13 101 15 [1,5,11,9,13,8,14,10,2,0,4,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step408911 : Forces 13 101 15 [1,5,11,9,13,8,0,10,2,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step358832 : Forces 13 101 14 [1,5,11,9,13,8,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408910⟩, True.intro⟩, True.intro⟩, step408911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358833 : Forces 13 101 14 [1,5,11,9,0,8,13,10,2,0,4,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step358834 : Forces 13 101 14 [1,5,11,9,0,8,0,10,2,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step270137 : Forces 13 101 13 [1,5,11,9,0,8,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358832⟩, True.intro⟩, step358833⟩, True.intro⟩, True.intro⟩, step358834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182392 : Forces 13 101 12 [1,5,11,9,0,8,0,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270137
  decide +kernel

theorem step358835 : Forces 13 101 14 [1,5,0,9,11,8,0,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358836 : Forces 13 101 14 [1,5,13,9,11,8,0,10,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step408912 : Forces 13 101 15 [1,5,0,9,11,8,13,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408913 : Forces 13 101 15 [1,5,14,9,11,8,13,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step408914 : Forces 13 101 15 [1,5,0,9,11,8,13,10,2,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358837 : Forces 13 101 14 [1,5,0,9,11,8,13,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358838 : Forces 13 101 14 [1,5,0,9,11,8,0,10,2,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step270138 : Forces 13 101 13 [1,5,0,9,11,8,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358837⟩, True.intro⟩, True.intro⟩, step358838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182393 : Forces 13 101 12 [1,5,0,9,11,8,0,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270138
  decide +kernel

theorem step358839 : Forces 13 101 14 [1,5,0,9,0,8,11,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358840 : Forces 13 101 14 [1,5,13,9,0,8,11,10,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step358841 : Forces 13 101 14 [1,5,0,9,13,8,11,10,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step358842 : Forces 13 101 14 [1,5,0,9,0,8,11,10,2,13,4,3] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step270139 : Forces 13 101 13 [1,5,0,9,0,8,11,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358840⟩, True.intro⟩, step358841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182394 : Forces 13 101 12 [1,5,0,9,0,8,11,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270139
  decide +kernel

theorem step182395 : Forces 13 101 12 [1,5,0,9,0,8,0,10,2,11,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114256 : Forces 13 101 11 [1,5,0,9,0,8,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182392⟩, True.intro⟩, step182393⟩, True.intro⟩, step182394⟩, True.intro⟩, True.intro⟩, step182395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114257 : Forces 13 101 11 [1,5,0,9,0,8,0,0,2,10,4,3] [] Required := by
  refine priced 10000 [(238,p 0x65524e61e394824418820c2),(952,p 0x5531ce61e314824418820c2),(715,p 0x5511ce61a314824318818c2),(952,p 0x739c294a)] ?_
  decide +kernel

theorem step61487 : Forces 13 101 10 [1,5,0,9,0,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114253⟩, True.intro⟩, step114254⟩, True.intro⟩, step114255⟩, step114256⟩, True.intro⟩, step114257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114258 : Forces 13 101 11 [1,5,0,0,9,8,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step182396 : Forces 13 101 12 [1,5,10,0,9,8,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step270140 : Forces 13 101 13 [1,5,10,11,9,8,0,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step270141 : Forces 13 101 13 [1,5,10,11,9,8,12,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step270142 : Forces 13 101 13 [1,5,10,11,9,8,0,12,2,0,4,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step270143 : Forces 13 101 13 [1,5,10,11,9,8,0,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182397 : Forces 13 101 12 [1,5,10,11,9,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270141⟩, step270142⟩, True.intro⟩, step270143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270144 : Forces 13 101 13 [1,5,10,0,9,8,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270145 : Forces 13 101 13 [1,5,10,12,9,8,11,0,2,0,4,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step358843 : Forces 13 101 14 [1,5,10,0,9,8,11,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358844 : Forces 13 101 14 [1,5,10,13,9,8,11,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step358845 : Forces 13 101 14 [1,5,10,0,9,8,11,12,2,13,4,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step270146 : Forces 13 101 13 [1,5,10,0,9,8,11,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270147 : Forces 13 101 13 [1,5,10,0,9,8,11,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182398 : Forces 13 101 12 [1,5,10,0,9,8,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270146⟩, True.intro⟩, step270147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270148 : Forces 13 101 13 [1,5,10,0,9,8,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step408915 : Forces 13 101 15 [1,5,10,12,9,8,0,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408916 : Forces 13 101 15 [1,5,10,12,9,8,14,11,2,0,4,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step408917 : Forces 13 101 15 [1,5,10,12,9,8,0,11,2,14,4,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step358846 : Forces 13 101 14 [1,5,10,12,9,8,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408916⟩, True.intro⟩, True.intro⟩, step408917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270149 : Forces 13 101 13 [1,5,10,12,9,8,0,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358846
  decide +kernel

theorem step408918 : Forces 13 101 15 [1,5,10,0,9,8,12,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408919 : Forces 13 101 15 [1,5,10,14,9,8,12,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step408920 : Forces 13 101 15 [1,5,10,0,9,8,12,11,2,14,4,3] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step358847 : Forces 13 101 14 [1,5,10,0,9,8,12,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270150 : Forces 13 101 13 [1,5,10,0,9,8,12,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358847
  decide +kernel

theorem step270151 : Forces 13 101 13 [1,5,10,0,9,8,0,11,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182399 : Forces 13 101 12 [1,5,10,0,9,8,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270149⟩, True.intro⟩, True.intro⟩, step270150⟩, True.intro⟩, True.intro⟩, step270151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182400 : Forces 13 101 12 [1,5,10,0,9,8,0,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114259 : Forces 13 101 11 [1,5,10,0,9,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182397⟩, True.intro⟩, True.intro⟩, step182398⟩, step182399⟩, True.intro⟩, step182400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182401 : Forces 13 101 12 [1,5,0,10,9,8,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step182402 : Forces 13 101 12 [1,5,11,10,9,8,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step182403 : Forces 13 101 12 [1,5,0,10,9,8,11,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step270152 : Forces 13 101 13 [1,5,0,10,9,8,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step270153 : Forces 13 101 13 [1,5,12,10,9,8,0,11,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step408921 : Forces 13 101 15 [1,5,0,10,9,8,12,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408922 : Forces 13 101 15 [1,5,14,10,9,8,12,11,2,0,4,3] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step408923 : Forces 13 101 15 [1,5,0,10,9,8,12,11,2,14,4,3] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step358848 : Forces 13 101 14 [1,5,0,10,9,8,12,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270154 : Forces 13 101 13 [1,5,0,10,9,8,12,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358848
  decide +kernel

theorem step270155 : Forces 13 101 13 [1,5,0,10,9,8,0,11,2,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step182404 : Forces 13 101 12 [1,5,0,10,9,8,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270154⟩, True.intro⟩, True.intro⟩, step270155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182405 : Forces 13 101 12 [1,5,0,10,9,8,0,0,2,11,4,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step114260 : Forces 13 101 11 [1,5,0,10,9,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182403⟩, step182404⟩, True.intro⟩, step182405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182406 : Forces 13 101 12 [1,5,0,0,9,8,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step182407 : Forces 13 101 12 [1,5,11,0,9,8,10,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step270156 : Forces 13 101 13 [1,5,0,11,9,8,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270157 : Forces 13 101 13 [1,5,12,11,9,8,10,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step358849 : Forces 13 101 14 [1,5,0,11,9,8,10,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358850 : Forces 13 101 14 [1,5,13,11,9,8,10,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step358851 : Forces 13 101 14 [1,5,0,11,9,8,10,12,2,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step270158 : Forces 13 101 13 [1,5,0,11,9,8,10,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270159 : Forces 13 101 13 [1,5,0,11,9,8,10,0,2,12,4,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step182408 : Forces 13 101 12 [1,5,0,11,9,8,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270158⟩, True.intro⟩, step270159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270160 : Forces 13 101 13 [1,5,0,0,9,8,10,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270161 : Forces 13 101 13 [1,5,12,0,9,8,10,11,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step270162 : Forces 13 101 13 [1,5,0,12,9,8,10,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step270163 : Forces 13 101 13 [1,5,0,0,9,8,10,11,2,12,4,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step182409 : Forces 13 101 12 [1,5,0,0,9,8,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270161⟩, step270162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182410 : Forces 13 101 12 [1,5,0,0,9,8,10,0,2,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step114261 : Forces 13 101 11 [1,5,0,0,9,8,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182407⟩, step182408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182409⟩, True.intro⟩, step182410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182411 : Forces 13 101 12 [1,5,0,0,9,8,0,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step182412 : Forces 13 101 12 [1,5,11,0,9,8,0,10,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step358852 : Forces 13 101 14 [1,5,0,11,9,8,0,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step408924 : Forces 13 101 15 [1,5,13,11,9,8,0,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408925 : Forces 13 101 15 [1,5,13,11,9,8,14,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step408926 : Forces 13 101 15 [1,5,13,11,9,8,0,10,2,14,4,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step358853 : Forces 13 101 14 [1,5,13,11,9,8,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408925⟩, True.intro⟩, True.intro⟩, step408926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408927 : Forces 13 101 15 [1,5,0,11,9,8,13,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408928 : Forces 13 101 15 [1,5,14,11,9,8,13,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step408929 : Forces 13 101 15 [1,5,0,11,9,8,13,10,2,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358854 : Forces 13 101 14 [1,5,0,11,9,8,13,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358855 : Forces 13 101 14 [1,5,0,11,9,8,0,10,2,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step270164 : Forces 13 101 13 [1,5,0,11,9,8,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358854⟩, True.intro⟩, True.intro⟩, step358855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182413 : Forces 13 101 12 [1,5,0,11,9,8,0,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270164
  decide +kernel

theorem step358856 : Forces 13 101 14 [1,5,0,0,9,8,11,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step358857 : Forces 13 101 14 [1,5,13,0,9,8,11,10,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step408930 : Forces 13 101 15 [1,5,0,13,9,8,11,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408931 : Forces 13 101 15 [1,5,14,13,9,8,11,10,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step408932 : Forces 13 101 15 [1,5,0,13,9,8,11,10,2,14,4,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step358858 : Forces 13 101 14 [1,5,0,13,9,8,11,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358859 : Forces 13 101 14 [1,5,0,0,9,8,11,10,2,13,4,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step270165 : Forces 13 101 13 [1,5,0,0,9,8,11,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358857⟩, step358858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182414 : Forces 13 101 12 [1,5,0,0,9,8,11,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270165
  decide +kernel

theorem step182415 : Forces 13 101 12 [1,5,0,0,9,8,0,10,2,11,4,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step114262 : Forces 13 101 11 [1,5,0,0,9,8,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182412⟩, step182413⟩, True.intro⟩, True.intro⟩, step182414⟩, True.intro⟩, True.intro⟩, step182415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114263 : Forces 13 101 11 [1,5,0,0,9,8,0,0,2,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step61488 : Forces 13 101 10 [1,5,0,0,9,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114259⟩, step114260⟩, True.intro⟩, True.intro⟩, step114261⟩, step114262⟩, True.intro⟩, step114263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114264 : Forces 13 101 11 [1,5,0,0,0,8,9,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step182416 : Forces 13 101 12 [1,5,10,0,0,8,9,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step270166 : Forces 13 101 13 [1,5,10,11,0,8,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step358860 : Forces 13 101 14 [1,5,10,11,12,8,9,0,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358861 : Forces 13 101 14 [1,5,10,11,12,8,9,13,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step358862 : Forces 13 101 14 [1,5,10,11,12,8,9,0,2,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step270167 : Forces 13 101 13 [1,5,10,11,12,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step358860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358861⟩, True.intro⟩, step358862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270168 : Forces 13 101 13 [1,5,10,11,0,8,9,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step270169 : Forces 13 101 13 [1,5,10,11,0,8,9,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182417 : Forces 13 101 12 [1,5,10,11,0,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270167⟩, True.intro⟩, True.intro⟩, step270168⟩, True.intro⟩, step270169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270170 : Forces 13 101 13 [1,5,10,0,11,8,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270171 : Forces 13 101 13 [1,5,10,12,11,8,9,0,2,0,4,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step358863 : Forces 13 101 14 [1,5,10,0,11,8,9,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358864 : Forces 13 101 14 [1,5,10,13,11,8,9,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step358865 : Forces 13 101 14 [1,5,10,0,11,8,9,12,2,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step270172 : Forces 13 101 13 [1,5,10,0,11,8,9,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270173 : Forces 13 101 13 [1,5,10,0,11,8,9,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182418 : Forces 13 101 12 [1,5,10,0,11,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270172⟩, True.intro⟩, step270173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270174 : Forces 13 101 13 [1,5,10,0,0,8,9,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step270175 : Forces 13 101 13 [1,5,10,12,0,8,9,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step270176 : Forces 13 101 13 [1,5,10,0,12,8,9,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step270177 : Forces 13 101 13 [1,5,10,0,0,8,9,11,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182419 : Forces 13 101 12 [1,5,10,0,0,8,9,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270175⟩, step270176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182420 : Forces 13 101 12 [1,5,10,0,0,8,9,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114265 : Forces 13 101 11 [1,5,10,0,0,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182417⟩, step182418⟩, True.intro⟩, True.intro⟩, step182419⟩, True.intro⟩, step182420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182421 : Forces 13 101 12 [1,5,0,10,0,8,9,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step182422 : Forces 13 101 12 [1,5,11,10,0,8,9,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step270178 : Forces 13 101 13 [1,5,0,10,11,8,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270179 : Forces 13 101 13 [1,5,12,10,11,8,9,0,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step270180 : Forces 13 101 13 [1,5,0,10,11,8,9,12,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step270181 : Forces 13 101 13 [1,5,0,10,11,8,9,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182423 : Forces 13 101 12 [1,5,0,10,11,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270180⟩, True.intro⟩, step270181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270182 : Forces 13 101 13 [1,5,0,10,0,8,9,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270183 : Forces 13 101 13 [1,5,12,10,0,8,9,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step270184 : Forces 13 101 13 [1,5,0,10,12,8,9,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step270185 : Forces 13 101 13 [1,5,0,10,0,8,9,11,2,12,4,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step182424 : Forces 13 101 12 [1,5,0,10,0,8,9,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270183⟩, True.intro⟩, step270184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182425 : Forces 13 101 12 [1,5,0,10,0,8,9,0,2,11,4,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step114266 : Forces 13 101 11 [1,5,0,10,0,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182422⟩, True.intro⟩, step182423⟩, True.intro⟩, True.intro⟩, step182424⟩, True.intro⟩, step182425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182426 : Forces 13 101 12 [1,5,0,0,10,8,9,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step182427 : Forces 13 101 12 [1,5,11,0,10,8,9,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step270186 : Forces 13 101 13 [1,5,0,11,10,8,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270187 : Forces 13 101 13 [1,5,12,11,10,8,9,0,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step270188 : Forces 13 101 13 [1,5,0,11,10,8,9,12,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step270189 : Forces 13 101 13 [1,5,0,11,10,8,9,0,2,12,4,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step182428 : Forces 13 101 12 [1,5,0,11,10,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270188⟩, True.intro⟩, step270189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270190 : Forces 13 101 13 [1,5,0,0,10,8,9,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270191 : Forces 13 101 13 [1,5,12,0,10,8,9,11,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step270192 : Forces 13 101 13 [1,5,0,12,10,8,9,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step270193 : Forces 13 101 13 [1,5,0,0,10,8,9,11,2,12,4,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step182429 : Forces 13 101 12 [1,5,0,0,10,8,9,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270191⟩, step270192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182430 : Forces 13 101 12 [1,5,0,0,10,8,9,0,2,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step114267 : Forces 13 101 11 [1,5,0,0,10,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182427⟩, step182428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182429⟩, True.intro⟩, step182430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182431 : Forces 13 101 12 [1,5,0,0,0,8,9,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step182432 : Forces 13 101 12 [1,5,11,0,0,8,9,10,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step358866 : Forces 13 101 14 [1,5,0,11,0,8,9,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358867 : Forces 13 101 14 [1,5,13,11,0,8,9,10,2,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step358868 : Forces 13 101 14 [1,5,0,11,13,8,9,10,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step358869 : Forces 13 101 14 [1,5,0,11,0,8,9,10,2,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step270194 : Forces 13 101 13 [1,5,0,11,0,8,9,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358867⟩, True.intro⟩, step358868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182433 : Forces 13 101 12 [1,5,0,11,0,8,9,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270194
  decide +kernel

theorem step182434 : Forces 13 101 12 [1,5,0,0,11,8,9,10,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step182435 : Forces 13 101 12 [1,5,0,0,0,8,9,10,2,11,4,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step114268 : Forces 13 101 11 [1,5,0,0,0,8,9,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182432⟩, step182433⟩, step182434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114269 : Forces 13 101 11 [1,5,0,0,0,8,9,0,2,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step61489 : Forces 13 101 10 [1,5,0,0,0,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114265⟩, step114266⟩, step114267⟩, True.intro⟩, True.intro⟩, step114268⟩, True.intro⟩, step114269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114270 : Forces 13 101 11 [1,5,0,0,0,8,0,9,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step114271 : Forces 13 101 11 [1,5,10,0,0,8,0,9,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61e68a41842082102),(2,p 0x1ce7162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step114272 : Forces 13 101 11 [1,5,0,10,0,8,0,9,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61e31482c418820c2),(2,p 0xe738529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step270195 : Forces 13 101 13 [1,5,0,0,10,8,0,9,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step270196 : Forces 13 101 13 [1,5,12,0,10,8,0,9,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step358870 : Forces 13 101 14 [1,5,0,12,10,8,0,9,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358871 : Forces 13 101 14 [1,5,13,12,10,8,0,9,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step358872 : Forces 13 101 14 [1,5,0,12,10,8,13,9,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step358873 : Forces 13 101 14 [1,5,0,12,10,8,0,9,2,13,4,3] [] Required := by
  refine collision 3 5 8 12 22 ?_
  decide +kernel

theorem step270197 : Forces 13 101 13 [1,5,0,12,10,8,0,9,2,0,4,3] [] Required := by
  refine splitGap ?_ step358870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358872⟩, True.intro⟩, True.intro⟩, step358873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358874 : Forces 13 101 14 [1,5,0,0,10,8,12,9,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step358875 : Forces 13 101 14 [1,5,13,0,10,8,12,9,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step358876 : Forces 13 101 14 [1,5,0,13,10,8,12,9,2,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step358877 : Forces 13 101 14 [1,5,0,0,10,8,12,9,2,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step270198 : Forces 13 101 13 [1,5,0,0,10,8,12,9,2,0,4,3] [] Required := by
  refine splitGap ?_ step358874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358875⟩, step358876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270199 : Forces 13 101 13 [1,5,0,0,10,8,0,9,2,12,4,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step182436 : Forces 13 101 12 [1,5,0,0,10,8,0,9,2,0,4,3] [] Required := by
  refine splitGap ?_ step270195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270196⟩, step270197⟩, True.intro⟩, True.intro⟩, step270198⟩, True.intro⟩, True.intro⟩, step270199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114273 : Forces 13 101 11 [1,5,0,0,10,8,0,9,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step182436
  decide +kernel

theorem step114274 : Forces 13 101 11 [1,5,0,0,0,8,10,9,2,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a903cd24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step114275 : Forces 13 101 11 [1,5,0,0,0,8,0,9,2,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step61490 : Forces 13 101 10 [1,5,0,0,0,8,0,9,2,0,4,3] [] Required := by
  refine splitGap ?_ step114270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114271⟩, step114272⟩, step114273⟩, True.intro⟩, step114274⟩, True.intro⟩, True.intro⟩, step114275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61491 : Forces 13 101 10 [1,5,0,0,0,8,0,0,2,9,4,3] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28857 : Forces 13 101 9 [1,5,0,0,0,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61486⟩, step61487⟩, step61488⟩, True.intro⟩, step61489⟩, step61490⟩, True.intro⟩, step61491⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
