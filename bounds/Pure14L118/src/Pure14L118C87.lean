import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24670 : Forces 14 118 11 [1,6,9,0,4,0,8,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step24671 : Forces 14 118 11 [1,6,9,10,4,0,8,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step24672 : Forces 14 118 11 [1,6,9,0,4,10,8,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x6db6d5290712830941478c41852082902),(666,p 0x1b5554c841c2908),(667,p 0x1b55344841c2908)] ?_
  decide +kernel

theorem step45704 : Forces 14 118 12 [1,6,9,0,4,0,8,10,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step45705 : Forces 14 118 12 [1,6,9,11,4,0,8,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45706 : Forces 14 118 12 [1,6,9,0,4,11,8,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84244 : Forces 14 118 13 [1,6,9,0,4,0,8,10,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84245 : Forces 14 118 13 [1,6,9,12,4,0,8,10,11,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step84246 : Forces 14 118 13 [1,6,9,0,4,12,8,10,11,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131656 : Forces 14 118 14 [1,6,9,0,4,0,8,10,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131657 : Forces 14 118 14 [1,6,9,13,4,0,8,10,11,12,0,2,3] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step131658 : Forces 14 118 14 [1,6,9,0,4,13,8,10,11,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step131659 : Forces 14 118 14 [1,6,9,0,4,0,8,10,11,12,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step84247 : Forces 14 118 13 [1,6,9,0,4,0,8,10,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step131656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131657⟩, True.intro⟩, step131658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84248 : Forces 14 118 13 [1,6,9,0,4,0,8,10,11,0,12,2,3] [] Required := by
  refine priced 10003 [(667,p 0xd9aa48a520528e44831468a41852082902),(2000,p 0x52943463142908),(1333,p 0xa528318c)] ?_
  decide +kernel

theorem step45707 : Forces 14 118 12 [1,6,9,0,4,0,8,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84245⟩, True.intro⟩, step84246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84247⟩, step84248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84249 : Forces 14 118 13 [1,6,9,0,4,0,8,10,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84250 : Forces 14 118 13 [1,6,9,12,4,0,8,10,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84251 : Forces 14 118 13 [1,6,9,0,4,12,8,10,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131660 : Forces 14 118 14 [1,6,9,0,4,0,8,10,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131661 : Forces 14 118 14 [1,6,9,13,4,0,8,10,12,11,0,2,3] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step160100 : Forces 14 118 15 [1,6,9,0,4,13,8,10,12,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160101 : Forces 14 118 15 [1,6,9,14,4,13,8,10,12,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step160102 : Forces 14 118 15 [1,6,9,0,4,13,8,10,12,11,14,2,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step131662 : Forces 14 118 14 [1,6,9,0,4,13,8,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step160100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131663 : Forces 14 118 14 [1,6,9,0,4,0,8,10,12,11,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step84252 : Forces 14 118 13 [1,6,9,0,4,0,8,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step131660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131661⟩, True.intro⟩, step131662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84253 : Forces 14 118 13 [1,6,9,0,4,0,8,10,0,11,12,2,3] [] Required := by
  refine priced 11 [(1,p 0x64a4a04a4e44831468a41852082902),(1,p 0x2a4a503c73142908)] ?_
  decide +kernel

theorem step45708 : Forces 14 118 12 [1,6,9,0,4,0,8,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84250⟩, True.intro⟩, step84251⟩, True.intro⟩, True.intro⟩, step84252⟩, True.intro⟩, step84253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45709 : Forces 14 118 12 [1,6,9,0,4,0,8,10,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24673 : Forces 14 118 11 [1,6,9,0,4,0,8,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45705⟩, True.intro⟩, step45706⟩, True.intro⟩, True.intro⟩, step45707⟩, step45708⟩, step45709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45710 : Forces 14 118 12 [1,6,9,0,4,0,8,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step45711 : Forces 14 118 12 [1,6,9,11,4,0,8,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45712 : Forces 14 118 12 [1,6,9,0,4,11,8,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84254 : Forces 14 118 13 [1,6,9,0,4,0,8,11,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84255 : Forces 14 118 13 [1,6,9,12,4,0,8,11,10,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step84256 : Forces 14 118 13 [1,6,9,0,4,12,8,11,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131664 : Forces 14 118 14 [1,6,9,0,4,0,8,11,10,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131665 : Forces 14 118 14 [1,6,9,13,4,0,8,11,10,12,0,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step131666 : Forces 14 118 14 [1,6,9,0,4,13,8,11,10,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step131667 : Forces 14 118 14 [1,6,9,0,4,0,8,11,10,12,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84257 : Forces 14 118 13 [1,6,9,0,4,0,8,11,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step131664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131665⟩, True.intro⟩, step131666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84258 : Forces 14 118 13 [1,6,9,0,4,0,8,11,10,0,12,2,3] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48a520528e44831468a41852082902),(769,p 0x52943463142908),(1539,p 0x52943463142108)] ?_
  decide +kernel

theorem step45713 : Forces 14 118 12 [1,6,9,0,4,0,8,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84255⟩, True.intro⟩, step84256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84257⟩, step84258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84259 : Forces 14 118 13 [1,6,9,0,4,0,8,0,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84260 : Forces 14 118 13 [1,6,9,12,4,0,8,0,10,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step84261 : Forces 14 118 13 [1,6,9,0,4,12,8,0,10,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131668 : Forces 14 118 14 [1,6,9,0,4,0,8,12,10,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131669 : Forces 14 118 14 [1,6,9,13,4,0,8,12,10,11,0,2,3] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step131670 : Forces 14 118 14 [1,6,9,0,4,13,8,12,10,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step131671 : Forces 14 118 14 [1,6,9,0,4,0,8,12,10,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84262 : Forces 14 118 13 [1,6,9,0,4,0,8,12,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step131668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131669⟩, True.intro⟩, step131670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84263 : Forces 14 118 13 [1,6,9,0,4,0,8,0,10,11,12,2,3] [] Required := by
  refine priced 10000 [(714,p 0x2a520e44831468a41852082902),(715,p 0x990838f1cc5162106),(714,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step45714 : Forces 14 118 12 [1,6,9,0,4,0,8,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step84259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84260⟩, True.intro⟩, step84261⟩, True.intro⟩, step84262⟩, True.intro⟩, True.intro⟩, step84263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45715 : Forces 14 118 12 [1,6,9,0,4,0,8,0,10,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24674 : Forces 14 118 11 [1,6,9,0,4,0,8,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45711⟩, True.intro⟩, step45712⟩, True.intro⟩, step45713⟩, True.intro⟩, step45714⟩, step45715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45716 : Forces 14 118 12 [1,6,9,0,4,0,8,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step45717 : Forces 14 118 12 [1,6,9,11,4,0,8,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45718 : Forces 14 118 12 [1,6,9,0,4,11,8,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84264 : Forces 14 118 13 [1,6,9,0,4,0,8,11,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84265 : Forces 14 118 13 [1,6,9,12,4,0,8,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84266 : Forces 14 118 13 [1,6,9,0,4,12,8,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131672 : Forces 14 118 14 [1,6,9,0,4,0,8,11,12,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131673 : Forces 14 118 14 [1,6,9,13,4,0,8,11,12,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step160103 : Forces 14 118 15 [1,6,9,0,4,13,8,11,12,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160104 : Forces 14 118 15 [1,6,9,14,4,13,8,11,12,10,0,2,3] [] Required := by
  refine collision 1 5 7 10 33 ?_
  decide +kernel

theorem step160105 : Forces 14 118 15 [1,6,9,0,4,13,8,11,12,10,14,2,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step131674 : Forces 14 118 14 [1,6,9,0,4,13,8,11,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step160103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131675 : Forces 14 118 14 [1,6,9,0,4,0,8,11,12,10,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84267 : Forces 14 118 13 [1,6,9,0,4,0,8,11,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step131672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131673⟩, True.intro⟩, step131674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84268 : Forces 14 118 13 [1,6,9,0,4,0,8,11,0,10,12,2,3] [] Required := by
  refine priced 11 [(1,p 0x64a4a04a4e44831468a41852082902),(1,p 0x2a4a503c73142908)] ?_
  decide +kernel

theorem step45719 : Forces 14 118 12 [1,6,9,0,4,0,8,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84265⟩, True.intro⟩, step84266⟩, True.intro⟩, True.intro⟩, step84267⟩, True.intro⟩, step84268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84269 : Forces 14 118 13 [1,6,9,0,4,0,8,0,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84270 : Forces 14 118 13 [1,6,9,12,4,0,8,0,11,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step84271 : Forces 14 118 13 [1,6,9,0,4,12,8,0,11,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131676 : Forces 14 118 14 [1,6,9,0,4,0,8,12,11,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131677 : Forces 14 118 14 [1,6,9,13,4,0,8,12,11,10,0,2,3] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step131678 : Forces 14 118 14 [1,6,9,0,4,13,8,12,11,10,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step131679 : Forces 14 118 14 [1,6,9,0,4,0,8,12,11,10,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84272 : Forces 14 118 13 [1,6,9,0,4,0,8,12,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step131676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131677⟩, True.intro⟩, step131678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84273 : Forces 14 118 13 [1,6,9,0,4,0,8,0,11,10,12,2,3] [] Required := by
  refine priced 10000 [(714,p 0x2a520e44831468a41852082902),(715,p 0x990838f1cc5162106),(714,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step45720 : Forces 14 118 12 [1,6,9,0,4,0,8,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step84269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84270⟩, True.intro⟩, step84271⟩, True.intro⟩, step84272⟩, True.intro⟩, True.intro⟩, step84273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45721 : Forces 14 118 12 [1,6,9,0,4,0,8,0,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24675 : Forces 14 118 11 [1,6,9,0,4,0,8,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step45716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45717⟩, True.intro⟩, step45718⟩, True.intro⟩, step45719⟩, step45720⟩, True.intro⟩, step45721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24676 : Forces 14 118 11 [1,6,9,0,4,0,8,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13144 : Forces 14 118 10 [1,6,9,0,4,0,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24671⟩, True.intro⟩, step24672⟩, True.intro⟩, step24673⟩, step24674⟩, step24675⟩, step24676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13145 : Forces 14 118 10 [1,6,0,9,4,0,8,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(221,p 0xdb6dae520e4c8314418834518828c2),(294,p 0xdb6daa520e4c8314418834518828c2),(220,p 0xdb6daa520e4c8314398834518828c2),(294,p 0xdb6caa4a0e44731439882c518828c2),(74,p 0x6d54c8420318c),(294,p 0x316b264210)] ?_
  decide +kernel

theorem step24677 : Forces 14 118 11 [1,6,0,0,4,9,8,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step24678 : Forces 14 118 11 [1,6,10,0,4,9,8,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step24679 : Forces 14 118 11 [1,6,0,10,4,9,8,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(248,p 0x36db6c9483894184a0a34618828c2),(249,p 0x36db6b9483894184a0a2c518828c2),(404,p 0x36daea928388418420a2c518828c2),(31,p 0xdb6aaa420e1c318818c2),(31,p 0xdb2aa6420e1c318818c2),(341,p 0xdaeaa6420e1c318818c2),(62,p 0xdae9a6420e1c318818c2),(32,p 0x4210)] ?_
  decide +kernel

theorem step24680 : Forces 14 118 11 [1,6,0,0,4,9,8,10,0,0,0,2,3] [] Required := by
  refine priced 9998 [(497,p 0x6db6cc4a0524e29261292913c618830c2),(221,p 0xdb6a92940d24318818c2),(718,p 0xdaea92940b1c318818c2),(111,p 0xdaa992940b1c318818c2),(166,p 0xa52818c6)] ?_
  decide +kernel

theorem step24681 : Forces 14 118 11 [1,6,0,0,4,9,8,0,10,0,0,2,3] [] Required := by
  refine priced 10001 [(571,p 0x6db35492a520e250612828f34518828c2),(286,p 0x6db35492a4a0e250610828f2c518828c2),(286,p 0x36c94a493210710830b1c318818c2),(286,p 0x1b54a52499083891c318818c2)] ?_
  decide +kernel

theorem step45722 : Forces 14 118 12 [1,6,0,0,4,9,8,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step45723 : Forces 14 118 12 [1,6,11,0,4,9,8,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step45724 : Forces 14 118 12 [1,6,0,11,4,9,8,0,0,10,0,2,3] [] Required := by
  refine priced 9998 [(61,p 0x1b356a36d9483894184a0a34518828c2),(484,p 0x1b356a36b9483894184a0a34518828c2),(364,p 0x1b356a2ea928388418420a2c518828c2),(303,p 0x6cc5a8aa6420e1c318818c2),(121,p 0xd5ac9a6420e1c318818c2),(61,p 0x4210)] ?_
  decide +kernel

theorem step84274 : Forces 14 118 13 [1,6,0,0,4,9,8,11,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84275 : Forces 14 118 13 [1,6,12,0,4,9,8,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step84276 : Forces 14 118 13 [1,6,0,12,4,9,8,11,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step84277 : Forces 14 118 13 [1,6,0,0,4,9,8,11,12,10,0,2,3] [] Required := by
  refine priced 10006 [(278,p 0x366ad435691ab41134618830c2),(278,p 0x366ad4356918b41134618830c2),(1111,p 0x1ab58b1c318818c2)] ?_
  decide +kernel

theorem step84278 : Forces 14 118 13 [1,6,0,0,4,9,8,11,0,10,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step45725 : Forces 14 118 12 [1,6,0,0,4,9,8,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84275⟩, step84276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84277⟩, True.intro⟩, step84278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45726 : Forces 14 118 12 [1,6,0,0,4,9,8,0,11,10,0,2,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step45727 : Forces 14 118 12 [1,6,0,0,4,9,8,0,0,10,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24682 : Forces 14 118 11 [1,6,0,0,4,9,8,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step45722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45723⟩, step45724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45725⟩, step45726⟩, True.intro⟩, step45727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24683 : Forces 14 118 11 [1,6,0,0,4,9,8,0,0,0,10,2,3] [] Required := by
  refine priced 5000 [(96,p 0x36ca64a0e210610828f34518828c2),(481,p 0x1b553210710830d1c318818c2),(673,p 0xba6890838b1c318818c2),(577,p 0x154d121071618c6)] ?_
  decide +kernel

theorem step13146 : Forces 14 118 10 [1,6,0,0,4,9,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24678⟩, step24679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24680⟩, step24681⟩, step24682⟩, step24683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24684 : Forces 14 118 11 [1,6,0,0,4,0,8,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step24685 : Forces 14 118 11 [1,6,10,0,4,0,8,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step24686 : Forces 14 118 11 [1,6,0,10,4,0,8,9,0,0,0,2,3] [] Required := by
  refine priced 10001 [(142,p 0x6db6cb4a0524e4c9314418834518828c2),(425,p 0x6db6cb4a0524e4c8314398834518828c2),(142,p 0x6db6ca4a0524e4c8314398834518828c2),(284,p 0x6db5ca4a04a4e44831439882c518828c2),(355,p 0x36a92948631818c6)] ?_
  decide +kernel

theorem step45728 : Forces 14 118 12 [1,6,0,0,4,10,8,9,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step45729 : Forces 14 118 12 [1,6,11,0,4,10,8,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step45730 : Forces 14 118 12 [1,6,0,11,4,10,8,9,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step45731 : Forces 14 118 12 [1,6,0,0,4,10,8,9,11,0,0,2,3] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step84279 : Forces 14 118 13 [1,6,0,0,4,10,8,9,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84280 : Forces 14 118 13 [1,6,12,0,4,10,8,9,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step84281 : Forces 14 118 13 [1,6,0,12,4,10,8,9,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step84282 : Forces 14 118 13 [1,6,0,0,4,10,8,9,12,11,0,2,3] [] Required := by
  refine priced 10006 [(278,p 0x366ad435691ab41134618830c2),(278,p 0x366ad4356918b41134618830c2),(1111,p 0x1ab58b1c318818c2)] ?_
  decide +kernel

theorem step84283 : Forces 14 118 13 [1,6,0,0,4,10,8,9,0,11,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step45732 : Forces 14 118 12 [1,6,0,0,4,10,8,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84280⟩, step84281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84282⟩, True.intro⟩, step84283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45733 : Forces 14 118 12 [1,6,0,0,4,10,8,9,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step24687 : Forces 14 118 11 [1,6,0,0,4,10,8,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45729⟩, step45730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45731⟩, step45732⟩, step45733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45734 : Forces 14 118 12 [1,6,0,0,4,0,8,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step45735 : Forces 14 118 12 [1,6,11,0,4,0,8,9,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step45736 : Forces 14 118 12 [1,6,0,11,4,0,8,9,10,0,0,2,3] [] Required := by
  refine priced 10000 [(270,p 0x36d9aa48b520528e4c9314418834518828c2),(271,p 0x36d9aa48a520528e4c831439882c518828c2),(540,p 0x1b6cc524529044831439882c518828c2)] ?_
  decide +kernel

theorem step45737 : Forces 14 118 12 [1,6,0,0,4,11,8,9,10,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step45738 : Forces 14 118 12 [1,6,0,0,4,0,8,9,10,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step84284 : Forces 14 118 13 [1,6,0,0,4,0,8,9,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step84285 : Forces 14 118 13 [1,6,12,0,4,0,8,9,10,0,11,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step84286 : Forces 14 118 13 [1,6,0,12,4,0,8,9,10,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step84287 : Forces 14 118 13 [1,6,0,0,4,12,8,9,10,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step84288 : Forces 14 118 13 [1,6,0,0,4,0,8,9,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step45739 : Forces 14 118 12 [1,6,0,0,4,0,8,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step84284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84285⟩, step84286⟩, True.intro⟩, step84287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24688 : Forces 14 118 11 [1,6,0,0,4,0,8,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45735⟩, step45736⟩, True.intro⟩, step45737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45738⟩, step45739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45740 : Forces 14 118 12 [1,6,0,0,4,0,8,9,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step45741 : Forces 14 118 12 [1,6,11,0,4,0,8,9,0,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step45742 : Forces 14 118 12 [1,6,0,11,4,0,8,9,0,10,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0x366ad46cb4a0524e4c8314418834518828c2),(257,p 0x366ad46cb4a0524e4c8314398834518828c2),(256,p 0x366ad46ca4a0524e4c8314398834518828c2),(257,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step84289 : Forces 14 118 13 [1,6,0,0,4,11,8,9,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84290 : Forces 14 118 13 [1,6,12,0,4,11,8,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step84291 : Forces 14 118 13 [1,6,0,12,4,11,8,9,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step84292 : Forces 14 118 13 [1,6,0,0,4,11,8,9,12,10,0,2,3] [] Required := by
  refine priced 9997 [(645,p 0x6cd5a86ad2356818b3913c618830c2),(161,p 0xd9ab50b1c318818c2)] ?_
  decide +kernel

theorem step84293 : Forces 14 118 13 [1,6,0,0,4,11,8,9,0,10,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step45743 : Forces 14 118 12 [1,6,0,0,4,11,8,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84290⟩, step84291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84292⟩, True.intro⟩, step84293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45744 : Forces 14 118 12 [1,6,0,0,4,0,8,9,11,10,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step45745 : Forces 14 118 12 [1,6,0,0,4,0,8,9,0,10,11,2,3] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step24689 : Forces 14 118 11 [1,6,0,0,4,0,8,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step45740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45741⟩, step45742⟩, True.intro⟩, step45743⟩, True.intro⟩, True.intro⟩, step45744⟩, True.intro⟩, step45745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45746 : Forces 14 118 12 [1,6,0,0,4,0,8,9,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step45747 : Forces 14 118 12 [1,6,11,0,4,0,8,9,0,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step45748 : Forces 14 118 12 [1,6,0,11,4,0,8,9,0,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step45749 : Forces 14 118 12 [1,6,0,0,4,11,8,9,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step131680 : Forces 14 118 14 [1,6,0,0,4,0,8,9,11,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step131681 : Forces 14 118 14 [1,6,13,0,4,0,8,9,11,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step131682 : Forces 14 118 14 [1,6,0,13,4,0,8,9,11,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step131683 : Forces 14 118 14 [1,6,0,0,4,13,8,9,11,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step131684 : Forces 14 118 14 [1,6,0,0,4,0,8,9,11,13,10,2,3] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step84294 : Forces 14 118 13 [1,6,0,0,4,0,8,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step131680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131681⟩, step131682⟩, True.intro⟩, step131683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45750 : Forces 14 118 12 [1,6,0,0,4,0,8,9,11,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step84294
  decide +kernel

theorem step45751 : Forces 14 118 12 [1,6,0,0,4,0,8,9,0,11,10,2,3] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step24690 : Forces 14 118 11 [1,6,0,0,4,0,8,9,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step45746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45747⟩, step45748⟩, True.intro⟩, step45749⟩, True.intro⟩, True.intro⟩, step45750⟩, step45751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13147 : Forces 14 118 10 [1,6,0,0,4,0,8,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24685⟩, step24686⟩, True.intro⟩, step24687⟩, True.intro⟩, True.intro⟩, step24688⟩, step24689⟩, step24690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24691 : Forces 14 118 11 [1,6,0,0,4,0,8,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step45752 : Forces 14 118 12 [1,6,10,0,4,0,8,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step45753 : Forces 14 118 12 [1,6,10,11,4,0,8,0,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step45754 : Forces 14 118 12 [1,6,10,0,4,11,8,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0xdaa52924c841c2908)] ?_
  decide +kernel

theorem step84295 : Forces 14 118 13 [1,6,10,0,4,0,8,11,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84296 : Forces 14 118 13 [1,6,10,12,4,0,8,11,9,0,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step84297 : Forces 14 118 13 [1,6,10,0,4,12,8,11,9,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step131685 : Forces 14 118 14 [1,6,10,0,4,0,8,11,9,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131686 : Forces 14 118 14 [1,6,10,13,4,0,8,11,9,12,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step131687 : Forces 14 118 14 [1,6,10,0,4,13,8,11,9,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step131688 : Forces 14 118 14 [1,6,10,0,4,0,8,11,9,12,13,2,3] [] Required := by
  refine priced 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] ?_
  decide +kernel

theorem step84298 : Forces 14 118 13 [1,6,10,0,4,0,8,11,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step131685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131686⟩, True.intro⟩, step131687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84299 : Forces 14 118 13 [1,6,10,0,4,0,8,11,9,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45755 : Forces 14 118 12 [1,6,10,0,4,0,8,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step84295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84296⟩, True.intro⟩, step84297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84298⟩, step84299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84300 : Forces 14 118 13 [1,6,10,0,4,0,8,0,9,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84301 : Forces 14 118 13 [1,6,10,12,4,0,8,0,9,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step84302 : Forces 14 118 13 [1,6,10,0,4,12,8,0,9,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step84303 : Forces 14 118 13 [1,6,10,0,4,0,8,12,9,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step84304 : Forces 14 118 13 [1,6,10,0,4,0,8,0,9,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45756 : Forces 14 118 12 [1,6,10,0,4,0,8,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step84300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84301⟩, True.intro⟩, step84302⟩, True.intro⟩, step84303⟩, True.intro⟩, True.intro⟩, step84304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45757 : Forces 14 118 12 [1,6,10,0,4,0,8,0,9,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24692 : Forces 14 118 11 [1,6,10,0,4,0,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45753⟩, True.intro⟩, step45754⟩, True.intro⟩, step45755⟩, True.intro⟩, step45756⟩, step45757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24693 : Forces 14 118 11 [1,6,0,10,4,0,8,0,9,0,0,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6db35492e520e4c8314418834518828c2),(169,p 0x6db35492e520e4c8314398834518828c2),(339,p 0x6db35492a4a0e4c8314398834518828c2),(170,p 0x6db31492a4a0e44731439882c518828c2),(508,p 0xb5ac4210)] ?_
  decide +kernel

theorem step24694 : Forces 14 118 11 [1,6,0,0,4,10,8,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x6db35492a520e250612828f34518828c2),(257,p 0x1b6ca524990838b1c318818c2),(512,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step45758 : Forces 14 118 12 [1,6,0,0,4,0,8,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step45759 : Forces 14 118 12 [1,6,11,0,4,0,8,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step45760 : Forces 14 118 12 [1,6,0,11,4,0,8,10,9,0,0,2,3] [] Required := by
  refine priced 10000 [(270,p 0x36d9aa48b520528e4c9314418834518828c2),(271,p 0x36d9aa48a520528e4c831439882c518828c2),(540,p 0x1b6cc524529044831439882c518828c2)] ?_
  decide +kernel

theorem step45761 : Forces 14 118 12 [1,6,0,0,4,11,8,10,9,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step45762 : Forces 14 118 12 [1,6,0,0,4,0,8,10,9,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step84305 : Forces 14 118 13 [1,6,0,0,4,0,8,10,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step84306 : Forces 14 118 13 [1,6,12,0,4,0,8,10,9,0,11,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step84307 : Forces 14 118 13 [1,6,0,12,4,0,8,10,9,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step84308 : Forces 14 118 13 [1,6,0,0,4,12,8,10,9,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step84309 : Forces 14 118 13 [1,6,0,0,4,0,8,10,9,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step45763 : Forces 14 118 12 [1,6,0,0,4,0,8,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step84305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84306⟩, step84307⟩, True.intro⟩, step84308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24695 : Forces 14 118 11 [1,6,0,0,4,0,8,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45759⟩, step45760⟩, True.intro⟩, step45761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45762⟩, step45763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45764 : Forces 14 118 12 [1,6,0,0,4,0,8,0,9,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step84310 : Forces 14 118 13 [1,6,11,0,4,0,8,0,9,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84311 : Forces 14 118 13 [1,6,11,12,4,0,8,0,9,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step131689 : Forces 14 118 14 [1,6,11,0,4,12,8,0,9,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131690 : Forces 14 118 14 [1,6,11,13,4,12,8,0,9,10,0,2,3] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step131691 : Forces 14 118 14 [1,6,11,0,4,12,8,13,9,10,0,2,3] [] Required := by
  refine priced 9998 [(833,p 0x1b356a1ab48b5a078c41852082902),(417,p 0x6cb5a82908)] ?_
  decide +kernel

theorem step131692 : Forces 14 118 14 [1,6,11,0,4,12,8,0,9,10,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84312 : Forces 14 118 13 [1,6,11,0,4,12,8,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step131689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131691⟩, True.intro⟩, True.intro⟩, step131692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84313 : Forces 14 118 13 [1,6,11,0,4,0,8,12,9,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step84314 : Forces 14 118 13 [1,6,11,0,4,0,8,0,9,10,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step45765 : Forces 14 118 12 [1,6,11,0,4,0,8,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step84310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84311⟩, True.intro⟩, step84312⟩, True.intro⟩, step84313⟩, True.intro⟩, True.intro⟩, step84314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45766 : Forces 14 118 12 [1,6,0,11,4,0,8,0,9,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step45767 : Forces 14 118 12 [1,6,0,0,4,11,8,0,9,10,0,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step45768 : Forces 14 118 12 [1,6,0,0,4,0,8,11,9,10,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step45769 : Forces 14 118 12 [1,6,0,0,4,0,8,0,9,10,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24696 : Forces 14 118 11 [1,6,0,0,4,0,8,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step45764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45765⟩, step45766⟩, True.intro⟩, step45767⟩, True.intro⟩, step45768⟩, True.intro⟩, True.intro⟩, step45769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45770 : Forces 14 118 12 [1,6,0,0,4,0,8,0,9,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step131693 : Forces 14 118 14 [1,6,11,0,4,0,8,0,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step131694 : Forces 14 118 14 [1,6,11,13,4,0,8,0,9,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step131695 : Forces 14 118 14 [1,6,11,0,4,13,8,0,9,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step160106 : Forces 14 118 15 [1,6,11,0,4,0,8,13,9,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step160107 : Forces 14 118 15 [1,6,11,14,4,0,8,13,9,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step160108 : Forces 14 118 15 [1,6,11,0,4,14,8,13,9,0,10,2,3] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step160109 : Forces 14 118 15 [1,6,11,0,4,0,8,13,9,14,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] ?_
  decide +kernel

theorem step131696 : Forces 14 118 14 [1,6,11,0,4,0,8,13,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step160106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160107⟩, True.intro⟩, step160108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131697 : Forces 14 118 14 [1,6,11,0,4,0,8,0,9,13,10,2,3] [] Required := by
  refine priced 10003 [(1053,p 0x2a4a0e44731468a41852082902),(526,p 0x26420e3c63142108),(2105,p 0x8420318c)] ?_
  decide +kernel

theorem step84315 : Forces 14 118 13 [1,6,11,0,4,0,8,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step131693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131694⟩, True.intro⟩, step131695⟩, True.intro⟩, step131696⟩, True.intro⟩, step131697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45771 : Forces 14 118 12 [1,6,11,0,4,0,8,0,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step84315
  decide +kernel

theorem step45772 : Forces 14 118 12 [1,6,0,11,4,0,8,0,9,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step45773 : Forces 14 118 12 [1,6,0,0,4,11,8,0,9,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step131698 : Forces 14 118 14 [1,6,0,0,4,0,8,11,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step131699 : Forces 14 118 14 [1,6,13,0,4,0,8,11,9,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step160110 : Forces 14 118 15 [1,6,0,13,4,0,8,11,9,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160111 : Forces 14 118 15 [1,6,14,13,4,0,8,11,9,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step160112 : Forces 14 118 15 [1,6,0,13,4,14,8,11,9,0,10,2,3] [] Required := by
  refine priced 5002 [(435,p 0xd9aa48b520528e34518828c2),(217,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160113 : Forces 14 118 15 [1,6,0,13,4,0,8,11,9,14,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step131700 : Forces 14 118 14 [1,6,0,13,4,0,8,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step160110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160111⟩, True.intro⟩, True.intro⟩, step160112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131701 : Forces 14 118 14 [1,6,0,0,4,13,8,11,9,0,10,2,3] [] Required := by
  refine priced 9999 [(833,p 0x366a922d4814a38f2c518828c2),(834,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step131702 : Forces 14 118 14 [1,6,0,0,4,0,8,11,9,13,10,2,3] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step84316 : Forces 14 118 13 [1,6,0,0,4,0,8,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step131698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131699⟩, step131700⟩, True.intro⟩, step131701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45774 : Forces 14 118 12 [1,6,0,0,4,0,8,11,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step84316
  decide +kernel

theorem step45775 : Forces 14 118 12 [1,6,0,0,4,0,8,0,9,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24697 : Forces 14 118 11 [1,6,0,0,4,0,8,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step45770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45771⟩, step45772⟩, True.intro⟩, step45773⟩, True.intro⟩, step45774⟩, True.intro⟩, step45775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13148 : Forces 14 118 10 [1,6,0,0,4,0,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step24691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24692⟩, step24693⟩, True.intro⟩, step24694⟩, True.intro⟩, step24695⟩, True.intro⟩, step24696⟩, step24697⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
