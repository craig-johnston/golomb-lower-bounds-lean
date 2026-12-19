import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28676 : Forces 13 101 9 [1,4,0,0,7,0,0,0,2,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step113905 : Forces 13 101 11 [1,4,8,0,7,0,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step113906 : Forces 13 101 11 [1,4,8,10,7,0,0,0,2,0,6,3] [] Required := by
  refine priced 10002 [(247,p 0x19314932ca6498a1cc40c61863083182),(123,p 0x193149329a6498a1cc40c61863083182),(247,p 0x64c524ca699262873103186),(618,p 0x1931492699e398a)] ?_
  decide +kernel

theorem step181747 : Forces 13 101 12 [1,4,8,0,7,10,0,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181748 : Forces 13 101 12 [1,4,8,11,7,10,0,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step408768 : Forces 13 101 15 [1,4,8,0,7,10,11,0,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408769 : Forces 13 101 15 [1,4,8,14,7,10,11,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step434135 : Forces 13 101 16 [1,4,8,0,7,10,11,14,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434136 : Forces 13 101 16 [1,4,8,15,7,10,11,14,2,0,6,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step434137 : Forces 13 101 16 [1,4,8,0,7,10,11,14,2,15,6,3] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step408770 : Forces 13 101 15 [1,4,8,0,7,10,11,14,2,0,6,3] [] Required := by
  refine splitGap ?_ step434135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434138 : Forces 13 101 16 [1,4,8,0,7,10,11,0,2,14,6,3] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step434139 : Forces 13 101 16 [1,4,8,15,7,10,11,0,2,14,6,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step434140 : Forces 13 101 16 [1,4,8,0,7,10,11,15,2,14,6,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step408771 : Forces 13 101 15 [1,4,8,0,7,10,11,0,2,14,6,3] [] Required := by
  refine splitGap ?_ step434138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358618 : Forces 13 101 14 [1,4,8,0,7,10,11,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step408768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408770⟩, True.intro⟩, step408771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269561 : Forces 13 101 13 [1,4,8,0,7,10,11,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step358618
  decide +kernel

theorem step181749 : Forces 13 101 12 [1,4,8,0,7,10,11,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step269561
  decide +kernel

theorem step181750 : Forces 13 101 12 [1,4,8,0,7,10,0,11,2,0,6,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181751 : Forces 13 101 12 [1,4,8,0,7,10,0,0,2,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step113907 : Forces 13 101 11 [1,4,8,0,7,10,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181748⟩, True.intro⟩, True.intro⟩, step181749⟩, step181750⟩, True.intro⟩, step181751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181752 : Forces 13 101 12 [1,4,8,0,7,0,10,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181753 : Forces 13 101 12 [1,4,8,11,7,0,10,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step408772 : Forces 13 101 15 [1,4,8,0,7,11,10,0,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408773 : Forces 13 101 15 [1,4,8,14,7,11,10,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step434141 : Forces 13 101 16 [1,4,8,0,7,11,10,14,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434142 : Forces 13 101 16 [1,4,8,15,7,11,10,14,2,0,6,3] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step434143 : Forces 13 101 16 [1,4,8,0,7,11,10,14,2,15,6,3] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step408774 : Forces 13 101 15 [1,4,8,0,7,11,10,14,2,0,6,3] [] Required := by
  refine splitGap ?_ step434141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434144 : Forces 13 101 16 [1,4,8,0,7,11,10,0,2,14,6,3] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step434145 : Forces 13 101 16 [1,4,8,15,7,11,10,0,2,14,6,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step434146 : Forces 13 101 16 [1,4,8,0,7,11,10,15,2,14,6,3] [] Required := by
  refine collision 6 8 8 12 25 ?_
  decide +kernel

theorem step408775 : Forces 13 101 15 [1,4,8,0,7,11,10,0,2,14,6,3] [] Required := by
  refine splitGap ?_ step434144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358619 : Forces 13 101 14 [1,4,8,0,7,11,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step408772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408774⟩, True.intro⟩, step408775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269562 : Forces 13 101 13 [1,4,8,0,7,11,10,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step358619
  decide +kernel

theorem step181754 : Forces 13 101 12 [1,4,8,0,7,11,10,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step269562
  decide +kernel

theorem step181755 : Forces 13 101 12 [1,4,8,0,7,0,10,11,2,0,6,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181756 : Forces 13 101 12 [1,4,8,0,7,0,10,0,2,11,6,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step113908 : Forces 13 101 11 [1,4,8,0,7,0,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181753⟩, True.intro⟩, step181754⟩, True.intro⟩, step181755⟩, True.intro⟩, step181756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113909 : Forces 13 101 11 [1,4,8,0,7,0,0,10,2,0,6,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step113910 : Forces 13 101 11 [1,4,8,0,7,0,0,0,2,10,6,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step61221 : Forces 13 101 10 [1,4,8,0,7,0,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113906⟩, True.intro⟩, step113907⟩, step113908⟩, step113909⟩, True.intro⟩, step113910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28677 : Forces 13 101 9 [1,4,8,0,7,0,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61221
  decide +kernel

theorem step113911 : Forces 13 101 11 [1,4,0,8,7,0,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step113912 : Forces 13 101 11 [1,4,10,8,7,0,0,0,2,0,6,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step181757 : Forces 13 101 12 [1,4,0,8,7,10,0,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181758 : Forces 13 101 12 [1,4,11,8,7,10,0,0,2,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step269563 : Forces 13 101 13 [1,4,0,8,7,10,11,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269564 : Forces 13 101 13 [1,4,12,8,7,10,11,0,2,0,6,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step269565 : Forces 13 101 13 [1,4,0,8,7,10,11,12,2,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step269566 : Forces 13 101 13 [1,4,0,8,7,10,11,0,2,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step181759 : Forces 13 101 12 [1,4,0,8,7,10,11,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269565⟩, True.intro⟩, step269566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181760 : Forces 13 101 12 [1,4,0,8,7,10,0,11,2,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step181761 : Forces 13 101 12 [1,4,0,8,7,10,0,0,2,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step113913 : Forces 13 101 11 [1,4,0,8,7,10,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181759⟩, step181760⟩, True.intro⟩, step181761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181762 : Forces 13 101 12 [1,4,0,8,7,0,10,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181763 : Forces 13 101 12 [1,4,11,8,7,0,10,0,2,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step269567 : Forces 13 101 13 [1,4,0,8,7,11,10,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269568 : Forces 13 101 13 [1,4,12,8,7,11,10,0,2,0,6,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step269569 : Forces 13 101 13 [1,4,0,8,7,11,10,12,2,0,6,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269570 : Forces 13 101 13 [1,4,0,8,7,11,10,0,2,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step181764 : Forces 13 101 12 [1,4,0,8,7,11,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269569⟩, True.intro⟩, step269570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181765 : Forces 13 101 12 [1,4,0,8,7,0,10,11,2,0,6,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c9314398834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step181766 : Forces 13 101 12 [1,4,0,8,7,0,10,0,2,11,6,3] [] Required := by
  refine priced 25 [(2,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step113914 : Forces 13 101 11 [1,4,0,8,7,0,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181763⟩, True.intro⟩, True.intro⟩, step181764⟩, True.intro⟩, step181765⟩, True.intro⟩, step181766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113915 : Forces 13 101 11 [1,4,0,8,7,0,0,10,2,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step113916 : Forces 13 101 11 [1,4,0,8,7,0,0,0,2,10,6,3] [] Required := by
  refine priced 10000 [(833,p 0x6554c731439882c518828c2),(834,p 0x4cf3c631431881c318818c2)] ?_
  decide +kernel

theorem step61222 : Forces 13 101 10 [1,4,0,8,7,0,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113912⟩, True.intro⟩, True.intro⟩, step113913⟩, step113914⟩, step113915⟩, True.intro⟩, step113916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28678 : Forces 13 101 9 [1,4,0,8,7,0,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61222
  decide +kernel

theorem step113917 : Forces 13 101 11 [1,4,0,0,7,8,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step113918 : Forces 13 101 11 [1,4,10,0,7,8,0,0,2,0,6,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step181767 : Forces 13 101 12 [1,4,0,10,7,8,0,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181768 : Forces 13 101 12 [1,4,11,10,7,8,0,0,2,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step269571 : Forces 13 101 13 [1,4,0,10,7,8,11,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269572 : Forces 13 101 13 [1,4,12,10,7,8,11,0,2,0,6,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step269573 : Forces 13 101 13 [1,4,0,10,7,8,11,12,2,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step358620 : Forces 13 101 14 [1,4,0,10,7,8,11,0,2,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step358621 : Forces 13 101 14 [1,4,13,10,7,8,11,0,2,12,6,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step358622 : Forces 13 101 14 [1,4,0,10,7,8,11,13,2,12,6,3] [] Required := by
  refine collision 3 7 7 12 36 ?_
  decide +kernel

theorem step269574 : Forces 13 101 13 [1,4,0,10,7,8,11,0,2,12,6,3] [] Required := by
  refine splitGap ?_ step358620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181769 : Forces 13 101 12 [1,4,0,10,7,8,11,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269573⟩, True.intro⟩, step269574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181770 : Forces 13 101 12 [1,4,0,10,7,8,0,11,2,0,6,3] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c834518828c2),(172,p 0x64c52462904c939839ca2c518828c2)] ?_
  decide +kernel

theorem step181771 : Forces 13 101 12 [1,4,0,10,7,8,0,0,2,11,6,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step113919 : Forces 13 101 11 [1,4,0,10,7,8,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181769⟩, step181770⟩, True.intro⟩, step181771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181772 : Forces 13 101 12 [1,4,0,0,7,8,10,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181773 : Forces 13 101 12 [1,4,11,0,7,8,10,0,2,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step181774 : Forces 13 101 12 [1,4,0,11,7,8,10,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step269575 : Forces 13 101 13 [1,4,0,0,7,8,10,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step408776 : Forces 13 101 15 [1,4,12,0,7,8,10,11,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408777 : Forces 13 101 15 [1,4,12,14,7,8,10,11,2,0,6,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step408778 : Forces 13 101 15 [1,4,12,0,7,8,10,11,2,14,6,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step358623 : Forces 13 101 14 [1,4,12,0,7,8,10,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step408776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269576 : Forces 13 101 13 [1,4,12,0,7,8,10,11,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step358623
  decide +kernel

theorem step269577 : Forces 13 101 13 [1,4,0,12,7,8,10,11,2,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step269578 : Forces 13 101 13 [1,4,0,0,7,8,10,11,2,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step181775 : Forces 13 101 12 [1,4,0,0,7,8,10,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269576⟩, step269577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181776 : Forces 13 101 12 [1,4,0,0,7,8,10,0,2,11,6,3] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step113920 : Forces 13 101 11 [1,4,0,0,7,8,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181773⟩, step181774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181775⟩, True.intro⟩, step181776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181777 : Forces 13 101 12 [1,4,0,0,7,8,0,10,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step181778 : Forces 13 101 12 [1,4,11,0,7,8,0,10,2,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step181779 : Forces 13 101 12 [1,4,0,11,7,8,0,10,2,0,6,3] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c834518828c2),(172,p 0x64c52462904c939839ca2c518828c2)] ?_
  decide +kernel

theorem step181780 : Forces 13 101 12 [1,4,0,0,7,8,11,10,2,0,6,3] [] Required := by
  refine priced 40 [(3,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d2c418820c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step181781 : Forces 13 101 12 [1,4,0,0,7,8,0,10,2,11,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step113921 : Forces 13 101 11 [1,4,0,0,7,8,0,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step181777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181778⟩, step181779⟩, True.intro⟩, True.intro⟩, step181780⟩, True.intro⟩, True.intro⟩, step181781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113922 : Forces 13 101 11 [1,4,0,0,7,8,0,0,2,10,6,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step61223 : Forces 13 101 10 [1,4,0,0,7,8,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113918⟩, step113919⟩, True.intro⟩, True.intro⟩, step113920⟩, step113921⟩, True.intro⟩, step113922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28679 : Forces 13 101 9 [1,4,0,0,7,8,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61223
  decide +kernel

theorem step113923 : Forces 13 101 11 [1,4,0,0,7,0,8,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step181782 : Forces 13 101 12 [1,4,10,0,7,0,8,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181783 : Forces 13 101 12 [1,4,10,11,7,0,8,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269579 : Forces 13 101 13 [1,4,10,0,7,11,8,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269580 : Forces 13 101 13 [1,4,10,12,7,11,8,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step269581 : Forces 13 101 13 [1,4,10,0,7,11,8,12,2,0,6,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269582 : Forces 13 101 13 [1,4,10,0,7,11,8,0,2,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step181784 : Forces 13 101 12 [1,4,10,0,7,11,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269581⟩, True.intro⟩, step269582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269583 : Forces 13 101 13 [1,4,10,0,7,0,8,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step269584 : Forces 13 101 13 [1,4,10,12,7,0,8,11,2,0,6,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step269585 : Forces 13 101 13 [1,4,10,0,7,12,8,11,2,0,6,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step269586 : Forces 13 101 13 [1,4,10,0,7,0,8,11,2,12,6,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step181785 : Forces 13 101 12 [1,4,10,0,7,0,8,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269584⟩, True.intro⟩, step269585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181786 : Forces 13 101 12 [1,4,10,0,7,0,8,0,2,11,6,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step113924 : Forces 13 101 11 [1,4,10,0,7,0,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181783⟩, True.intro⟩, step181784⟩, True.intro⟩, step181785⟩, True.intro⟩, step181786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181787 : Forces 13 101 12 [1,4,0,10,7,0,8,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181788 : Forces 13 101 12 [1,4,11,10,7,0,8,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269587 : Forces 13 101 13 [1,4,0,10,7,11,8,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269588 : Forces 13 101 13 [1,4,12,10,7,11,8,0,2,0,6,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step269589 : Forces 13 101 13 [1,4,0,10,7,11,8,12,2,0,6,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269590 : Forces 13 101 13 [1,4,0,10,7,11,8,0,2,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step181789 : Forces 13 101 12 [1,4,0,10,7,11,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269589⟩, True.intro⟩, step269590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181790 : Forces 13 101 12 [1,4,0,10,7,0,8,11,2,0,6,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c9314398834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step181791 : Forces 13 101 12 [1,4,0,10,7,0,8,0,2,11,6,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step113925 : Forces 13 101 11 [1,4,0,10,7,0,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181788⟩, True.intro⟩, True.intro⟩, step181789⟩, True.intro⟩, step181790⟩, True.intro⟩, step181791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181792 : Forces 13 101 12 [1,4,0,0,7,10,8,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269591 : Forces 13 101 13 [1,4,11,0,7,10,8,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269592 : Forces 13 101 13 [1,4,11,12,7,10,8,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step358624 : Forces 13 101 14 [1,4,11,0,7,10,8,12,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358625 : Forces 13 101 14 [1,4,11,13,7,10,8,12,2,0,6,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step358626 : Forces 13 101 14 [1,4,11,0,7,10,8,12,2,13,6,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step269593 : Forces 13 101 13 [1,4,11,0,7,10,8,12,2,0,6,3] [] Required := by
  refine splitGap ?_ step358624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269594 : Forces 13 101 13 [1,4,11,0,7,10,8,0,2,12,6,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step181793 : Forces 13 101 12 [1,4,11,0,7,10,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269593⟩, True.intro⟩, step269594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181794 : Forces 13 101 12 [1,4,0,11,7,10,8,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step181795 : Forces 13 101 12 [1,4,0,0,7,10,8,11,2,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38f2c518828c2)] ?_
  decide +kernel

theorem step181796 : Forces 13 101 12 [1,4,0,0,7,10,8,0,2,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step113926 : Forces 13 101 11 [1,4,0,0,7,10,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181793⟩, step181794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181795⟩, True.intro⟩, step181796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113927 : Forces 13 101 11 [1,4,0,0,7,0,8,10,2,0,6,3] [] Required := by
  refine priced 21 [(1,p 0x19314918a40b51c992628f34518828c2),(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step113928 : Forces 13 101 11 [1,4,0,0,7,0,8,0,2,10,6,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step61224 : Forces 13 101 10 [1,4,0,0,7,0,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113924⟩, step113925⟩, True.intro⟩, step113926⟩, True.intro⟩, step113927⟩, True.intro⟩, step113928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28680 : Forces 13 101 9 [1,4,0,0,7,0,8,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61224
  decide +kernel

theorem step28681 : Forces 13 101 9 [1,4,0,0,7,0,0,8,2,0,6,3] [] Required := by
  refine priced 10003 [(256,p 0x32629231482a992628f34518828c2),(257,p 0x32629231482a992628d34518828c2),(256,p 0x32629231482a992628d2c518828c2),(257,p 0x326292314826990628d2c518828c2),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step28682 : Forces 13 101 9 [1,4,0,0,7,0,0,0,2,8,6,3] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step13108 : Forces 13 101 8 [1,4,0,0,7,0,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step28676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28677⟩, step28678⟩, True.intro⟩, step28679⟩, step28680⟩, step28681⟩, True.intro⟩, step28682⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
