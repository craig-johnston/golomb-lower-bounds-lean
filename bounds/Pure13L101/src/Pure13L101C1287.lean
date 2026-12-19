import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step140255 : Forces 13 101 11 [1,4,9,0,7,0,3,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step140256 : Forces 13 101 11 [1,4,9,10,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step140257 : Forces 13 101 11 [1,4,9,0,7,10,3,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step140258 : Forces 13 101 11 [1,4,9,0,7,0,3,10,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step217742 : Forces 13 101 12 [1,4,9,0,7,0,3,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step217743 : Forces 13 101 12 [1,4,9,11,7,0,3,0,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step217744 : Forces 13 101 12 [1,4,9,0,7,11,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step217745 : Forces 13 101 12 [1,4,9,0,7,0,3,11,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step310748 : Forces 13 101 13 [1,4,9,0,7,0,3,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step310749 : Forces 13 101 13 [1,4,9,12,7,0,3,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step310750 : Forces 13 101 13 [1,4,9,0,7,12,3,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step447354 : Forces 13 101 17 [1,4,9,0,7,0,3,12,10,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447355 : Forces 13 101 17 [1,4,9,16,7,0,3,12,10,11,6,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step447356 : Forces 13 101 17 [1,4,9,0,7,16,3,12,10,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439724 : Forces 13 101 16 [1,4,9,0,7,0,3,12,10,11,6,2] [] Required := by
  refine splitGap ?_ step447354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447355⟩, True.intro⟩, step447356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421108 : Forces 13 101 15 [1,4,9,0,7,0,3,12,10,11,6,2] [] Required := by
  refine advance 6 8 ?_ step439724
  decide +kernel

theorem step382158 : Forces 13 101 14 [1,4,9,0,7,0,3,12,10,11,6,2] [] Required := by
  refine advance 0 3 ?_ step421108
  decide +kernel

theorem step310751 : Forces 13 101 13 [1,4,9,0,7,0,3,12,10,11,6,2] [] Required := by
  refine advance 1 3 ?_ step382158
  decide +kernel

theorem step217746 : Forces 13 101 12 [1,4,9,0,7,0,3,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step310748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310749⟩, True.intro⟩, step310750⟩, True.intro⟩, step310751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140259 : Forces 13 101 11 [1,4,9,0,7,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step217742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217743⟩, True.intro⟩, step217744⟩, True.intro⟩, step217745⟩, True.intro⟩, step217746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217747 : Forces 13 101 12 [1,4,9,0,7,0,3,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step217748 : Forces 13 101 12 [1,4,9,11,7,0,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step217749 : Forces 13 101 12 [1,4,9,0,7,11,3,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step217750 : Forces 13 101 12 [1,4,9,0,7,0,3,11,0,10,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step310752 : Forces 13 101 13 [1,4,9,0,7,0,3,0,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step310753 : Forces 13 101 13 [1,4,9,12,7,0,3,0,11,10,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step310754 : Forces 13 101 13 [1,4,9,0,7,12,3,0,11,10,6,2] [] Required := by
  refine priced 5 [(1,p 0x132107162106),(1,p 0x44841c2908)] ?_
  decide +kernel

theorem step310755 : Forces 13 101 13 [1,4,9,0,7,0,3,12,11,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step217751 : Forces 13 101 12 [1,4,9,0,7,0,3,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step310752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310753⟩, True.intro⟩, step310754⟩, True.intro⟩, step310755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140260 : Forces 13 101 11 [1,4,9,0,7,0,3,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step217747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217748⟩, True.intro⟩, step217749⟩, True.intro⟩, step217750⟩, step217751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79748 : Forces 13 101 10 [1,4,9,0,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step140255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140256⟩, True.intro⟩, step140257⟩, True.intro⟩, step140258⟩, step140259⟩, step140260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140261 : Forces 13 101 11 [1,4,0,9,7,0,3,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step140262 : Forces 13 101 11 [1,4,10,9,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step217752 : Forces 13 101 12 [1,4,0,9,7,10,3,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step217753 : Forces 13 101 12 [1,4,11,9,7,10,3,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step310756 : Forces 13 101 13 [1,4,0,9,7,10,3,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step310757 : Forces 13 101 13 [1,4,12,9,7,10,3,11,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step310758 : Forces 13 101 13 [1,4,0,9,7,10,3,11,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step310759 : Forces 13 101 13 [1,4,0,9,7,10,3,11,0,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step217754 : Forces 13 101 12 [1,4,0,9,7,10,3,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step310756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310758⟩, step310759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310760 : Forces 13 101 13 [1,4,0,9,7,10,3,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310761 : Forces 13 101 13 [1,4,12,9,7,10,3,0,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step310762 : Forces 13 101 13 [1,4,0,9,7,10,3,12,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step310763 : Forces 13 101 13 [1,4,0,9,7,10,3,0,11,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step217755 : Forces 13 101 12 [1,4,0,9,7,10,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step310760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310762⟩, True.intro⟩, step310763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217756 : Forces 13 101 12 [1,4,0,9,7,10,3,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step140263 : Forces 13 101 11 [1,4,0,9,7,10,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step217752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217754⟩, step217755⟩, step217756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217757 : Forces 13 101 12 [1,4,0,9,7,0,3,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step217758 : Forces 13 101 12 [1,4,11,9,7,0,3,10,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step310764 : Forces 13 101 13 [1,4,0,9,7,11,3,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step310765 : Forces 13 101 13 [1,4,12,9,7,11,3,10,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step439725 : Forces 13 101 16 [1,4,0,9,7,11,3,10,12,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439726 : Forces 13 101 16 [1,4,15,9,7,11,3,10,12,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step439727 : Forces 13 101 16 [1,4,0,9,7,11,3,10,12,15,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step421109 : Forces 13 101 15 [1,4,0,9,7,11,3,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step439725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382159 : Forces 13 101 14 [1,4,0,9,7,11,3,10,12,0,6,2] [] Required := by
  refine advance 5 7 ?_ step421109
  decide +kernel

theorem step310766 : Forces 13 101 13 [1,4,0,9,7,11,3,10,12,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382159
  decide +kernel

theorem step310767 : Forces 13 101 13 [1,4,0,9,7,11,3,10,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step217759 : Forces 13 101 12 [1,4,0,9,7,11,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step310764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310766⟩, step310767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310768 : Forces 13 101 13 [1,4,0,9,7,0,3,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310769 : Forces 13 101 13 [1,4,12,9,7,0,3,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step421110 : Forces 13 101 15 [1,4,0,9,7,12,3,10,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421111 : Forces 13 101 15 [1,4,14,9,7,12,3,10,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step421112 : Forces 13 101 15 [1,4,0,9,7,12,3,10,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step382160 : Forces 13 101 14 [1,4,0,9,7,12,3,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step421110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310770 : Forces 13 101 13 [1,4,0,9,7,12,3,10,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382160
  decide +kernel

theorem step421113 : Forces 13 101 15 [1,4,0,9,7,0,3,10,11,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421114 : Forces 13 101 15 [1,4,14,9,7,0,3,10,11,12,6,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step421115 : Forces 13 101 15 [1,4,0,9,7,14,3,10,11,12,6,2] [] Required := by
  refine collision 3 7 7 10 33 ?_
  decide +kernel

theorem step382161 : Forces 13 101 14 [1,4,0,9,7,0,3,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step421113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421114⟩, True.intro⟩, True.intro⟩, step421115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310771 : Forces 13 101 13 [1,4,0,9,7,0,3,10,11,12,6,2] [] Required := by
  refine advance 6 8 ?_ step382161
  decide +kernel

theorem step217760 : Forces 13 101 12 [1,4,0,9,7,0,3,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step310768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310769⟩, True.intro⟩, True.intro⟩, step310770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310772 : Forces 13 101 13 [1,4,0,9,7,0,3,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310773 : Forces 13 101 13 [1,4,12,9,7,0,3,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step310774 : Forces 13 101 13 [1,4,0,9,7,12,3,10,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step421116 : Forces 13 101 15 [1,4,0,9,7,0,3,10,12,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421117 : Forces 13 101 15 [1,4,14,9,7,0,3,10,12,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421118 : Forces 13 101 15 [1,4,0,9,7,14,3,10,12,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step382162 : Forces 13 101 14 [1,4,0,9,7,0,3,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step421116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421117⟩, True.intro⟩, True.intro⟩, step421118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310775 : Forces 13 101 13 [1,4,0,9,7,0,3,10,12,11,6,2] [] Required := by
  refine advance 6 8 ?_ step382162
  decide +kernel

theorem step217761 : Forces 13 101 12 [1,4,0,9,7,0,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step310772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310773⟩, True.intro⟩, True.intro⟩, step310774⟩, True.intro⟩, True.intro⟩, step310775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140264 : Forces 13 101 11 [1,4,0,9,7,0,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step217757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217758⟩, True.intro⟩, True.intro⟩, step217759⟩, True.intro⟩, True.intro⟩, step217760⟩, step217761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217762 : Forces 13 101 12 [1,4,0,9,7,0,3,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217763 : Forces 13 101 12 [1,4,11,9,7,0,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step310776 : Forces 13 101 13 [1,4,0,9,7,11,3,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310777 : Forces 13 101 13 [1,4,12,9,7,11,3,0,10,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step382163 : Forces 13 101 14 [1,4,0,9,7,11,3,12,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step382164 : Forces 13 101 14 [1,4,13,9,7,11,3,12,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step382165 : Forces 13 101 14 [1,4,0,9,7,11,3,12,10,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310778 : Forces 13 101 13 [1,4,0,9,7,11,3,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step382163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310779 : Forces 13 101 13 [1,4,0,9,7,11,3,0,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step217764 : Forces 13 101 12 [1,4,0,9,7,11,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step310776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310778⟩, True.intro⟩, step310779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310780 : Forces 13 101 13 [1,4,0,9,7,0,3,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310781 : Forces 13 101 13 [1,4,12,9,7,0,3,11,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step382166 : Forces 13 101 14 [1,4,0,9,7,12,3,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step382167 : Forces 13 101 14 [1,4,13,9,7,12,3,11,10,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step382168 : Forces 13 101 14 [1,4,0,9,7,12,3,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step310782 : Forces 13 101 13 [1,4,0,9,7,12,3,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step382166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382169 : Forces 13 101 14 [1,4,0,9,7,0,3,11,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step382170 : Forces 13 101 14 [1,4,13,9,7,0,3,11,10,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step382171 : Forces 13 101 14 [1,4,0,9,7,13,3,11,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step310783 : Forces 13 101 13 [1,4,0,9,7,0,3,11,10,12,6,2] [] Required := by
  refine splitGap ?_ step382169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382170⟩, True.intro⟩, True.intro⟩, step382171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217765 : Forces 13 101 12 [1,4,0,9,7,0,3,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step310780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310781⟩, True.intro⟩, True.intro⟩, step310782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310784 : Forces 13 101 13 [1,4,0,9,7,0,3,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310785 : Forces 13 101 13 [1,4,12,9,7,0,3,0,10,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step310786 : Forces 13 101 13 [1,4,0,9,7,12,3,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step382172 : Forces 13 101 14 [1,4,0,9,7,0,3,12,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step382173 : Forces 13 101 14 [1,4,13,9,7,0,3,12,10,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382174 : Forces 13 101 14 [1,4,0,9,7,13,3,12,10,11,6,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step310787 : Forces 13 101 13 [1,4,0,9,7,0,3,12,10,11,6,2] [] Required := by
  refine splitGap ?_ step382172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382173⟩, True.intro⟩, True.intro⟩, step382174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217766 : Forces 13 101 12 [1,4,0,9,7,0,3,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step310784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310785⟩, True.intro⟩, True.intro⟩, step310786⟩, True.intro⟩, step310787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140265 : Forces 13 101 11 [1,4,0,9,7,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step217762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217763⟩, True.intro⟩, True.intro⟩, step217764⟩, True.intro⟩, step217765⟩, True.intro⟩, step217766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140266 : Forces 13 101 11 [1,4,0,9,7,0,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step79749 : Forces 13 101 10 [1,4,0,9,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step140261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140262⟩, True.intro⟩, True.intro⟩, step140263⟩, True.intro⟩, step140264⟩, step140265⟩, step140266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140267 : Forces 13 101 11 [1,4,0,0,7,9,3,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step140268 : Forces 13 101 11 [1,4,10,0,7,9,3,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step217767 : Forces 13 101 12 [1,4,0,10,7,9,3,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step217768 : Forces 13 101 12 [1,4,11,10,7,9,3,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step382175 : Forces 13 101 14 [1,4,0,10,7,9,3,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step382176 : Forces 13 101 14 [1,4,13,10,7,9,3,11,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step439728 : Forces 13 101 16 [1,4,0,10,7,9,3,11,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439729 : Forces 13 101 16 [1,4,15,10,7,9,3,11,13,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step439730 : Forces 13 101 16 [1,4,0,10,7,9,3,11,13,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step421119 : Forces 13 101 15 [1,4,0,10,7,9,3,11,13,0,6,2] [] Required := by
  refine splitGap ?_ step439728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382177 : Forces 13 101 14 [1,4,0,10,7,9,3,11,13,0,6,2] [] Required := by
  refine advance 6 8 ?_ step421119
  decide +kernel

theorem step382178 : Forces 13 101 14 [1,4,0,10,7,9,3,11,0,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step310788 : Forces 13 101 13 [1,4,0,10,7,9,3,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step382175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382177⟩, step382178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217769 : Forces 13 101 12 [1,4,0,10,7,9,3,11,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310788
  decide +kernel

theorem step382179 : Forces 13 101 14 [1,4,0,10,7,9,3,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step382180 : Forces 13 101 14 [1,4,13,10,7,9,3,0,11,0,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step382181 : Forces 13 101 14 [1,4,0,10,7,9,3,13,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step382182 : Forces 13 101 14 [1,4,0,10,7,9,3,0,11,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step310789 : Forces 13 101 13 [1,4,0,10,7,9,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step382179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382181⟩, True.intro⟩, step382182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217770 : Forces 13 101 12 [1,4,0,10,7,9,3,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310789
  decide +kernel

theorem step217771 : Forces 13 101 12 [1,4,0,10,7,9,3,0,0,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step140269 : Forces 13 101 11 [1,4,0,10,7,9,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step217767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217769⟩, step217770⟩, step217771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217772 : Forces 13 101 12 [1,4,0,0,7,9,3,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step217773 : Forces 13 101 12 [1,4,11,0,7,9,3,10,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step421120 : Forces 13 101 15 [1,4,0,11,7,9,3,10,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step421121 : Forces 13 101 15 [1,4,14,11,7,9,3,10,0,0,6,2] [] Required := by
  refine collision 1 4 4 8 29 ?_
  decide +kernel

theorem step421122 : Forces 13 101 15 [1,4,0,11,7,9,3,10,14,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step421123 : Forces 13 101 15 [1,4,0,11,7,9,3,10,0,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382183 : Forces 13 101 14 [1,4,0,11,7,9,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step421120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421122⟩, step421123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310790 : Forces 13 101 13 [1,4,0,11,7,9,3,10,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382183
  decide +kernel

theorem step217774 : Forces 13 101 12 [1,4,0,11,7,9,3,10,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310790
  decide +kernel

theorem step217775 : Forces 13 101 12 [1,4,0,0,7,9,3,10,11,0,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x18a50b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step217776 : Forces 13 101 12 [1,4,0,0,7,9,3,10,0,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step140270 : Forces 13 101 11 [1,4,0,0,7,9,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step217772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217773⟩, step217774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217775⟩, step217776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217777 : Forces 13 101 12 [1,4,0,0,7,9,3,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step217778 : Forces 13 101 12 [1,4,11,0,7,9,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step382184 : Forces 13 101 14 [1,4,0,11,7,9,3,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step382185 : Forces 13 101 14 [1,4,13,11,7,9,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step382186 : Forces 13 101 14 [1,4,0,11,7,9,3,13,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step382187 : Forces 13 101 14 [1,4,0,11,7,9,3,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step310791 : Forces 13 101 13 [1,4,0,11,7,9,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step382184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382186⟩, True.intro⟩, step382187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217779 : Forces 13 101 12 [1,4,0,11,7,9,3,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310791
  decide +kernel

theorem step382188 : Forces 13 101 14 [1,4,0,0,7,9,3,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step382189 : Forces 13 101 14 [1,4,13,0,7,9,3,11,10,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xc5282908),(1,p 0xa5282908)] ?_
  decide +kernel

theorem step439731 : Forces 13 101 16 [1,4,0,13,7,9,3,11,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439732 : Forces 13 101 16 [1,4,15,13,7,9,3,11,10,0,6,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step439733 : Forces 13 101 16 [1,4,0,13,7,9,3,11,10,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step421124 : Forces 13 101 15 [1,4,0,13,7,9,3,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step439731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382190 : Forces 13 101 14 [1,4,0,13,7,9,3,11,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step421124
  decide +kernel

theorem step382191 : Forces 13 101 14 [1,4,0,0,7,9,3,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step310792 : Forces 13 101 13 [1,4,0,0,7,9,3,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step382188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382189⟩, step382190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217780 : Forces 13 101 12 [1,4,0,0,7,9,3,11,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310792
  decide +kernel

theorem step217781 : Forces 13 101 12 [1,4,0,0,7,9,3,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step140271 : Forces 13 101 11 [1,4,0,0,7,9,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step217777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217778⟩, step217779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217780⟩, True.intro⟩, step217781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140272 : Forces 13 101 11 [1,4,0,0,7,9,3,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step79750 : Forces 13 101 10 [1,4,0,0,7,9,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step140267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140268⟩, step140269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140270⟩, step140271⟩, step140272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140273 : Forces 13 101 11 [1,4,0,0,7,0,3,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step217782 : Forces 13 101 12 [1,4,10,0,7,0,3,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step382192 : Forces 13 101 14 [1,4,10,11,7,0,3,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step382193 : Forces 13 101 14 [1,4,10,11,7,13,3,9,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step382194 : Forces 13 101 14 [1,4,10,11,7,0,3,9,13,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step382195 : Forces 13 101 14 [1,4,10,11,7,0,3,9,0,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step310793 : Forces 13 101 13 [1,4,10,11,7,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step382192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382193⟩, True.intro⟩, True.intro⟩, step382194⟩, step382195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217783 : Forces 13 101 12 [1,4,10,11,7,0,3,9,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310793
  decide +kernel

theorem step217784 : Forces 13 101 12 [1,4,10,0,7,11,3,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step382196 : Forces 13 101 14 [1,4,10,0,7,0,3,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step382197 : Forces 13 101 14 [1,4,10,13,7,0,3,9,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step382198 : Forces 13 101 14 [1,4,10,0,7,13,3,9,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step447357 : Forces 13 101 17 [1,4,10,0,7,0,3,9,11,13,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447358 : Forces 13 101 17 [1,4,10,16,7,0,3,9,11,13,6,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step447359 : Forces 13 101 17 [1,4,10,0,7,16,3,9,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step439734 : Forces 13 101 16 [1,4,10,0,7,0,3,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step447357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447358⟩, True.intro⟩, step447359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421125 : Forces 13 101 15 [1,4,10,0,7,0,3,9,11,13,6,2] [] Required := by
  refine advance 0 3 ?_ step439734
  decide +kernel

theorem step382199 : Forces 13 101 14 [1,4,10,0,7,0,3,9,11,13,6,2] [] Required := by
  refine advance 1 3 ?_ step421125
  decide +kernel

theorem step310794 : Forces 13 101 13 [1,4,10,0,7,0,3,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step382196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382197⟩, True.intro⟩, step382198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217785 : Forces 13 101 12 [1,4,10,0,7,0,3,9,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310794
  decide +kernel

theorem step382200 : Forces 13 101 14 [1,4,10,0,7,0,3,9,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step447360 : Forces 13 101 17 [1,4,10,13,7,0,3,9,0,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447361 : Forces 13 101 17 [1,4,10,13,7,16,3,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step447362 : Forces 13 101 17 [1,4,10,13,7,0,3,9,16,11,6,2] [] Required := by
  refine collision 0 5 8 12 35 ?_
  decide +kernel

theorem step439735 : Forces 13 101 16 [1,4,10,13,7,0,3,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step447360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447361⟩, True.intro⟩, True.intro⟩, step447362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421126 : Forces 13 101 15 [1,4,10,13,7,0,3,9,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step439735
  decide +kernel

theorem step382201 : Forces 13 101 14 [1,4,10,13,7,0,3,9,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step421126
  decide +kernel

theorem step382202 : Forces 13 101 14 [1,4,10,0,7,13,3,9,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x2529122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step447363 : Forces 13 101 17 [1,4,10,0,7,0,3,9,13,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447364 : Forces 13 101 17 [1,4,10,16,7,0,3,9,13,11,6,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step447365 : Forces 13 101 17 [1,4,10,0,7,16,3,9,13,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439736 : Forces 13 101 16 [1,4,10,0,7,0,3,9,13,11,6,2] [] Required := by
  refine splitGap ?_ step447363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447364⟩, True.intro⟩, step447365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421127 : Forces 13 101 15 [1,4,10,0,7,0,3,9,13,11,6,2] [] Required := by
  refine advance 0 3 ?_ step439736
  decide +kernel

theorem step382203 : Forces 13 101 14 [1,4,10,0,7,0,3,9,13,11,6,2] [] Required := by
  refine advance 1 3 ?_ step421127
  decide +kernel

theorem step310795 : Forces 13 101 13 [1,4,10,0,7,0,3,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step382200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382201⟩, True.intro⟩, step382202⟩, True.intro⟩, True.intro⟩, step382203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217786 : Forces 13 101 12 [1,4,10,0,7,0,3,9,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step310795
  decide +kernel

theorem step140274 : Forces 13 101 11 [1,4,10,0,7,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step217782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217783⟩, True.intro⟩, step217784⟩, True.intro⟩, True.intro⟩, step217785⟩, step217786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217787 : Forces 13 101 12 [1,4,0,10,7,0,3,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382204 : Forces 13 101 14 [1,4,11,10,7,0,3,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step382205 : Forces 13 101 14 [1,4,11,10,7,13,3,9,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step382206 : Forces 13 101 14 [1,4,11,10,7,0,3,9,13,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step382207 : Forces 13 101 14 [1,4,11,10,7,0,3,9,0,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step310796 : Forces 13 101 13 [1,4,11,10,7,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step382204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382205⟩, True.intro⟩, True.intro⟩, step382206⟩, step382207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217788 : Forces 13 101 12 [1,4,11,10,7,0,3,9,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310796
  decide +kernel

theorem step382208 : Forces 13 101 14 [1,4,0,10,7,11,3,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step382209 : Forces 13 101 14 [1,4,13,10,7,11,3,9,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step439737 : Forces 13 101 16 [1,4,0,10,7,11,3,9,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439738 : Forces 13 101 16 [1,4,15,10,7,11,3,9,13,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step439739 : Forces 13 101 16 [1,4,0,10,7,11,3,9,13,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step421128 : Forces 13 101 15 [1,4,0,10,7,11,3,9,13,0,6,2] [] Required := by
  refine splitGap ?_ step439737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382210 : Forces 13 101 14 [1,4,0,10,7,11,3,9,13,0,6,2] [] Required := by
  refine advance 5 7 ?_ step421128
  decide +kernel

theorem step382211 : Forces 13 101 14 [1,4,0,10,7,11,3,9,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310797 : Forces 13 101 13 [1,4,0,10,7,11,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step382208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382210⟩, step382211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217789 : Forces 13 101 12 [1,4,0,10,7,11,3,9,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310797
  decide +kernel

theorem step382212 : Forces 13 101 14 [1,4,0,10,7,0,3,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step382213 : Forces 13 101 14 [1,4,13,10,7,0,3,9,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step382214 : Forces 13 101 14 [1,4,0,10,7,13,3,9,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step421129 : Forces 13 101 15 [1,4,0,10,7,0,3,9,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421130 : Forces 13 101 15 [1,4,14,10,7,0,3,9,11,13,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step421131 : Forces 13 101 15 [1,4,0,10,7,14,3,9,11,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step382215 : Forces 13 101 14 [1,4,0,10,7,0,3,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step421129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421130⟩, True.intro⟩, True.intro⟩, step421131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310798 : Forces 13 101 13 [1,4,0,10,7,0,3,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step382212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382213⟩, True.intro⟩, True.intro⟩, step382214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217790 : Forces 13 101 12 [1,4,0,10,7,0,3,9,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310798
  decide +kernel

theorem step217791 : Forces 13 101 12 [1,4,0,10,7,0,3,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step140275 : Forces 13 101 11 [1,4,0,10,7,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step217787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217788⟩, True.intro⟩, True.intro⟩, step217789⟩, True.intro⟩, True.intro⟩, step217790⟩, step217791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217792 : Forces 13 101 12 [1,4,0,0,7,10,3,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step217793 : Forces 13 101 12 [1,4,11,0,7,10,3,9,0,0,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step421132 : Forces 13 101 15 [1,4,0,11,7,10,3,9,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step421133 : Forces 13 101 15 [1,4,14,11,7,10,3,9,0,0,6,2] [] Required := by
  refine collision 1 4 4 8 29 ?_
  decide +kernel

theorem step439740 : Forces 13 101 16 [1,4,0,11,7,10,3,9,14,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439741 : Forces 13 101 16 [1,4,15,11,7,10,3,9,14,0,6,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step439742 : Forces 13 101 16 [1,4,0,11,7,10,3,9,14,15,6,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step421134 : Forces 13 101 15 [1,4,0,11,7,10,3,9,14,0,6,2] [] Required := by
  refine splitGap ?_ step439740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421135 : Forces 13 101 15 [1,4,0,11,7,10,3,9,0,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382216 : Forces 13 101 14 [1,4,0,11,7,10,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step421132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421134⟩, step421135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310799 : Forces 13 101 13 [1,4,0,11,7,10,3,9,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step382216
  decide +kernel

theorem step217794 : Forces 13 101 12 [1,4,0,11,7,10,3,9,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310799
  decide +kernel

theorem step217795 : Forces 13 101 12 [1,4,0,0,7,10,3,9,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step217796 : Forces 13 101 12 [1,4,0,0,7,10,3,9,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step140276 : Forces 13 101 11 [1,4,0,0,7,10,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step217792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217793⟩, step217794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217795⟩, step217796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217797 : Forces 13 101 12 [1,4,0,0,7,0,3,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step382217 : Forces 13 101 14 [1,4,11,0,7,0,3,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step421136 : Forces 13 101 15 [1,4,11,13,7,0,3,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421137 : Forces 13 101 15 [1,4,11,13,7,14,3,9,10,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step421138 : Forces 13 101 15 [1,4,11,13,7,0,3,9,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step382218 : Forces 13 101 14 [1,4,11,13,7,0,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step421136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382219 : Forces 13 101 14 [1,4,11,0,7,13,3,9,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step382220 : Forces 13 101 14 [1,4,11,0,7,0,3,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step310800 : Forces 13 101 13 [1,4,11,0,7,0,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step382217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382218⟩, True.intro⟩, step382219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217798 : Forces 13 101 12 [1,4,11,0,7,0,3,9,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310800
  decide +kernel

theorem step382221 : Forces 13 101 14 [1,4,0,11,7,0,3,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step382222 : Forces 13 101 14 [1,4,13,11,7,0,3,9,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step421139 : Forces 13 101 15 [1,4,0,11,7,13,3,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421140 : Forces 13 101 15 [1,4,14,11,7,13,3,9,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step421141 : Forces 13 101 15 [1,4,0,11,7,13,3,9,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step382223 : Forces 13 101 14 [1,4,0,11,7,13,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step421139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382224 : Forces 13 101 14 [1,4,0,11,7,0,3,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step310801 : Forces 13 101 13 [1,4,0,11,7,0,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step382221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382222⟩, True.intro⟩, True.intro⟩, step382223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217799 : Forces 13 101 12 [1,4,0,11,7,0,3,9,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310801
  decide +kernel

theorem step382225 : Forces 13 101 14 [1,4,0,0,7,11,3,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step382226 : Forces 13 101 14 [1,4,13,0,7,11,3,9,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step439743 : Forces 13 101 16 [1,4,0,13,7,11,3,9,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439744 : Forces 13 101 16 [1,4,15,13,7,11,3,9,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step439745 : Forces 13 101 16 [1,4,0,13,7,11,3,9,10,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step421142 : Forces 13 101 15 [1,4,0,13,7,11,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step439743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382227 : Forces 13 101 14 [1,4,0,13,7,11,3,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step421142
  decide +kernel

theorem step382228 : Forces 13 101 14 [1,4,0,0,7,11,3,9,10,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310802 : Forces 13 101 13 [1,4,0,0,7,11,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step382225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382226⟩, step382227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217800 : Forces 13 101 12 [1,4,0,0,7,11,3,9,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310802
  decide +kernel

theorem step217801 : Forces 13 101 12 [1,4,0,0,7,0,3,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step140277 : Forces 13 101 11 [1,4,0,0,7,0,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step217797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217798⟩, step217799⟩, True.intro⟩, step217800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217802 : Forces 13 101 12 [1,4,0,0,7,0,3,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step217803 : Forces 13 101 12 [1,4,11,0,7,0,3,9,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step217804 : Forces 13 101 12 [1,4,0,11,7,0,3,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step217805 : Forces 13 101 12 [1,4,0,0,7,11,3,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step382229 : Forces 13 101 14 [1,4,0,0,7,0,3,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step382230 : Forces 13 101 14 [1,4,13,0,7,0,3,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step382231 : Forces 13 101 14 [1,4,0,13,7,0,3,9,11,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step382232 : Forces 13 101 14 [1,4,0,0,7,13,3,9,11,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step310803 : Forces 13 101 13 [1,4,0,0,7,0,3,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step382229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382230⟩, step382231⟩, True.intro⟩, step382232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217806 : Forces 13 101 12 [1,4,0,0,7,0,3,9,11,10,6,2] [] Required := by
  refine advance 6 8 ?_ step310803
  decide +kernel

theorem step140278 : Forces 13 101 11 [1,4,0,0,7,0,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step217802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217803⟩, step217804⟩, True.intro⟩, step217805⟩, True.intro⟩, True.intro⟩, step217806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79751 : Forces 13 101 10 [1,4,0,0,7,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step140273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140274⟩, step140275⟩, True.intro⟩, step140276⟩, True.intro⟩, True.intro⟩, step140277⟩, step140278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140279 : Forces 13 101 11 [1,4,0,0,7,0,3,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217807 : Forces 13 101 12 [1,4,10,0,7,0,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step310804 : Forces 13 101 13 [1,4,10,11,7,0,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step310805 : Forces 13 101 13 [1,4,10,11,7,12,3,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step310806 : Forces 13 101 13 [1,4,10,11,7,0,3,12,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step310807 : Forces 13 101 13 [1,4,10,11,7,0,3,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step217808 : Forces 13 101 12 [1,4,10,11,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step310804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310805⟩, True.intro⟩, step310806⟩, True.intro⟩, step310807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217809 : Forces 13 101 12 [1,4,10,0,7,11,3,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step217810 : Forces 13 101 12 [1,4,10,0,7,0,3,11,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step310808 : Forces 13 101 13 [1,4,10,0,7,0,3,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step310809 : Forces 13 101 13 [1,4,10,12,7,0,3,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step310810 : Forces 13 101 13 [1,4,10,0,7,12,3,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step310811 : Forces 13 101 13 [1,4,10,0,7,0,3,12,9,11,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step217811 : Forces 13 101 12 [1,4,10,0,7,0,3,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step310808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310809⟩, True.intro⟩, step310810⟩, True.intro⟩, step310811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140280 : Forces 13 101 11 [1,4,10,0,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step217807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217808⟩, True.intro⟩, step217809⟩, True.intro⟩, step217810⟩, True.intro⟩, step217811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217812 : Forces 13 101 12 [1,4,0,10,7,0,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310812 : Forces 13 101 13 [1,4,11,10,7,0,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step310813 : Forces 13 101 13 [1,4,11,10,7,12,3,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step310814 : Forces 13 101 13 [1,4,11,10,7,0,3,12,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step310815 : Forces 13 101 13 [1,4,11,10,7,0,3,0,9,12,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step217813 : Forces 13 101 12 [1,4,11,10,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step310812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310813⟩, True.intro⟩, step310814⟩, True.intro⟩, step310815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310816 : Forces 13 101 13 [1,4,0,10,7,11,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310817 : Forces 13 101 13 [1,4,12,10,7,11,3,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step310818 : Forces 13 101 13 [1,4,0,10,7,11,3,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step310819 : Forces 13 101 13 [1,4,0,10,7,11,3,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step217814 : Forces 13 101 12 [1,4,0,10,7,11,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step310816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310818⟩, True.intro⟩, step310819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310820 : Forces 13 101 13 [1,4,0,10,7,0,3,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310821 : Forces 13 101 13 [1,4,12,10,7,0,3,11,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step382233 : Forces 13 101 14 [1,4,0,10,7,12,3,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step382234 : Forces 13 101 14 [1,4,13,10,7,12,3,11,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step382235 : Forces 13 101 14 [1,4,0,10,7,12,3,11,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step310822 : Forces 13 101 13 [1,4,0,10,7,12,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step382233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310823 : Forces 13 101 13 [1,4,0,10,7,0,3,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step217815 : Forces 13 101 12 [1,4,0,10,7,0,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step310820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310821⟩, True.intro⟩, True.intro⟩, step310822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217816 : Forces 13 101 12 [1,4,0,10,7,0,3,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step140281 : Forces 13 101 11 [1,4,0,10,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step217812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217813⟩, True.intro⟩, True.intro⟩, step217814⟩, True.intro⟩, step217815⟩, True.intro⟩, step217816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217817 : Forces 13 101 12 [1,4,0,0,7,10,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step310824 : Forces 13 101 13 [1,4,11,0,7,10,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step310825 : Forces 13 101 13 [1,4,11,12,7,10,3,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step310826 : Forces 13 101 13 [1,4,11,0,7,10,3,12,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step310827 : Forces 13 101 13 [1,4,11,0,7,10,3,0,9,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step217818 : Forces 13 101 12 [1,4,11,0,7,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step310824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310826⟩, True.intro⟩, step310827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310828 : Forces 13 101 13 [1,4,0,11,7,10,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310829 : Forces 13 101 13 [1,4,12,11,7,10,3,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step421143 : Forces 13 101 15 [1,4,0,11,7,10,3,12,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421144 : Forces 13 101 15 [1,4,14,11,7,10,3,12,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step421145 : Forces 13 101 15 [1,4,0,11,7,10,3,12,9,14,6,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step382236 : Forces 13 101 14 [1,4,0,11,7,10,3,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step421143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310830 : Forces 13 101 13 [1,4,0,11,7,10,3,12,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step382236
  decide +kernel

theorem step310831 : Forces 13 101 13 [1,4,0,11,7,10,3,0,9,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step217819 : Forces 13 101 12 [1,4,0,11,7,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step310828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310830⟩, True.intro⟩, step310831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217820 : Forces 13 101 12 [1,4,0,0,7,10,3,11,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step217821 : Forces 13 101 12 [1,4,0,0,7,10,3,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step140282 : Forces 13 101 11 [1,4,0,0,7,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step217817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217818⟩, step217819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217820⟩, True.intro⟩, step217821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217822 : Forces 13 101 12 [1,4,0,0,7,0,3,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step310832 : Forces 13 101 13 [1,4,11,0,7,0,3,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step310833 : Forces 13 101 13 [1,4,11,12,7,0,3,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step310834 : Forces 13 101 13 [1,4,11,0,7,12,3,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step421146 : Forces 13 101 15 [1,4,11,0,7,0,3,10,9,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step421147 : Forces 13 101 15 [1,4,11,14,7,0,3,10,9,12,6,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step421148 : Forces 13 101 15 [1,4,11,0,7,14,3,10,9,12,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step382237 : Forces 13 101 14 [1,4,11,0,7,0,3,10,9,12,6,2] [] Required := by
  refine splitGap ?_ step421146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421147⟩, True.intro⟩, step421148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310835 : Forces 13 101 13 [1,4,11,0,7,0,3,10,9,12,6,2] [] Required := by
  refine advance 6 8 ?_ step382237
  decide +kernel

theorem step217823 : Forces 13 101 12 [1,4,11,0,7,0,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step310832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310833⟩, True.intro⟩, step310834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310836 : Forces 13 101 13 [1,4,0,11,7,0,3,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step421149 : Forces 13 101 15 [1,4,12,11,7,0,3,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421150 : Forces 13 101 15 [1,4,12,11,7,14,3,10,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step421151 : Forces 13 101 15 [1,4,12,11,7,0,3,10,9,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step382238 : Forces 13 101 14 [1,4,12,11,7,0,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step421149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310837 : Forces 13 101 13 [1,4,12,11,7,0,3,10,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382238
  decide +kernel

theorem step310838 : Forces 13 101 13 [1,4,0,11,7,12,3,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step310839 : Forces 13 101 13 [1,4,0,11,7,0,3,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step217824 : Forces 13 101 12 [1,4,0,11,7,0,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step310836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310837⟩, True.intro⟩, True.intro⟩, step310838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310840 : Forces 13 101 13 [1,4,0,0,7,11,3,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step439746 : Forces 13 101 16 [1,4,12,0,7,11,3,10,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439747 : Forces 13 101 16 [1,4,12,15,7,11,3,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step439748 : Forces 13 101 16 [1,4,12,0,7,11,3,10,9,15,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step421152 : Forces 13 101 15 [1,4,12,0,7,11,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step439746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382239 : Forces 13 101 14 [1,4,12,0,7,11,3,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step421152
  decide +kernel

theorem step310841 : Forces 13 101 13 [1,4,12,0,7,11,3,10,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382239
  decide +kernel

theorem step310842 : Forces 13 101 13 [1,4,0,12,7,11,3,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step310843 : Forces 13 101 13 [1,4,0,0,7,11,3,10,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step217825 : Forces 13 101 12 [1,4,0,0,7,11,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step310840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310841⟩, step310842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217826 : Forces 13 101 12 [1,4,0,0,7,0,3,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step140283 : Forces 13 101 11 [1,4,0,0,7,0,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step217822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217823⟩, step217824⟩, True.intro⟩, step217825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217827 : Forces 13 101 12 [1,4,0,0,7,0,3,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217828 : Forces 13 101 12 [1,4,11,0,7,0,3,0,9,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step217829 : Forces 13 101 12 [1,4,0,11,7,0,3,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step217830 : Forces 13 101 12 [1,4,0,0,7,11,3,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step310844 : Forces 13 101 13 [1,4,0,0,7,0,3,11,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step310845 : Forces 13 101 13 [1,4,12,0,7,0,3,11,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step310846 : Forces 13 101 13 [1,4,0,12,7,0,3,11,9,10,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step310847 : Forces 13 101 13 [1,4,0,0,7,12,3,11,9,10,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step217831 : Forces 13 101 12 [1,4,0,0,7,0,3,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step310844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310845⟩, step310846⟩, True.intro⟩, step310847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140284 : Forces 13 101 11 [1,4,0,0,7,0,3,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step217827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217828⟩, step217829⟩, True.intro⟩, step217830⟩, True.intro⟩, step217831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79752 : Forces 13 101 10 [1,4,0,0,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step140279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140280⟩, step140281⟩, True.intro⟩, step140282⟩, True.intro⟩, step140283⟩, True.intro⟩, step140284⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
