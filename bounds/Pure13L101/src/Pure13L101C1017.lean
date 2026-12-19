import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72683 : Forces 13 101 10 [1,3,0,0,8,0,0,0,6,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step72684 : Forces 13 101 10 [1,3,0,0,0,8,0,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step132238 : Forces 13 101 11 [1,3,9,0,0,8,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step132239 : Forces 13 101 11 [1,3,9,10,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step208593 : Forces 13 101 12 [1,3,9,0,10,8,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step208594 : Forces 13 101 12 [1,3,9,11,10,8,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249a239cc),(5000,p 0x2239ce)] ?_
  decide +kernel

theorem step417232 : Forces 13 101 15 [1,3,9,0,10,8,11,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437862 : Forces 13 101 16 [1,3,9,14,10,8,11,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437863 : Forces 13 101 16 [1,3,9,14,10,8,11,15,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step437864 : Forces 13 101 16 [1,3,9,14,10,8,11,0,6,15,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step417233 : Forces 13 101 15 [1,3,9,14,10,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437863⟩, True.intro⟩, step437864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437865 : Forces 13 101 16 [1,3,9,0,10,8,11,14,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437866 : Forces 13 101 16 [1,3,9,15,10,8,11,14,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step437867 : Forces 13 101 16 [1,3,9,0,10,8,11,14,6,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step417234 : Forces 13 101 15 [1,3,9,0,10,8,11,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step437865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417235 : Forces 13 101 15 [1,3,9,0,10,8,11,0,6,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step375784 : Forces 13 101 14 [1,3,9,0,10,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step417232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417234⟩, True.intro⟩, step417235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300966 : Forces 13 101 13 [1,3,9,0,10,8,11,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375784
  decide +kernel

theorem step208595 : Forces 13 101 12 [1,3,9,0,10,8,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300966
  decide +kernel

theorem step417236 : Forces 13 101 15 [1,3,9,0,10,8,0,11,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step437868 : Forces 13 101 16 [1,3,9,14,10,8,0,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437869 : Forces 13 101 16 [1,3,9,14,10,8,15,11,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step437870 : Forces 13 101 16 [1,3,9,14,10,8,0,11,6,15,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step417237 : Forces 13 101 15 [1,3,9,14,10,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437869⟩, True.intro⟩, True.intro⟩, step437870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437871 : Forces 13 101 16 [1,3,9,0,10,8,14,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437872 : Forces 13 101 16 [1,3,9,15,10,8,14,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step437873 : Forces 13 101 16 [1,3,9,0,10,8,14,11,6,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step417238 : Forces 13 101 15 [1,3,9,0,10,8,14,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437874 : Forces 13 101 16 [1,3,9,0,10,8,0,11,6,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step437875 : Forces 13 101 16 [1,3,9,15,10,8,0,11,6,14,5,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step446308 : Forces 13 101 17 [1,3,9,0,10,8,15,11,6,14,5,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step446309 : Forces 13 101 17 [1,3,9,16,10,8,15,11,6,14,5,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step437876 : Forces 13 101 16 [1,3,9,0,10,8,15,11,6,14,5,2] [] Required := by
  refine splitGap ?_ step446308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417239 : Forces 13 101 15 [1,3,9,0,10,8,0,11,6,14,5,2] [] Required := by
  refine splitGap ?_ step437874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437875⟩, True.intro⟩, True.intro⟩, step437876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375785 : Forces 13 101 14 [1,3,9,0,10,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step417236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417237⟩, True.intro⟩, True.intro⟩, step417238⟩, True.intro⟩, True.intro⟩, step417239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300967 : Forces 13 101 13 [1,3,9,0,10,8,0,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375785
  decide +kernel

theorem step208596 : Forces 13 101 12 [1,3,9,0,10,8,0,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300967
  decide +kernel

theorem step208597 : Forces 13 101 12 [1,3,9,0,10,8,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132240 : Forces 13 101 11 [1,3,9,0,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208594⟩, True.intro⟩, True.intro⟩, step208595⟩, step208596⟩, True.intro⟩, step208597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208598 : Forces 13 101 12 [1,3,9,0,0,8,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step417240 : Forces 13 101 15 [1,3,9,11,0,8,10,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step437877 : Forces 13 101 16 [1,3,9,11,14,8,10,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437878 : Forces 13 101 16 [1,3,9,11,14,8,10,15,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step437879 : Forces 13 101 16 [1,3,9,11,14,8,10,0,6,15,5,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step417241 : Forces 13 101 15 [1,3,9,11,14,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437878⟩, True.intro⟩, step437879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417242 : Forces 13 101 15 [1,3,9,11,0,8,10,14,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step417243 : Forces 13 101 15 [1,3,9,11,0,8,10,0,6,14,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step375786 : Forces 13 101 14 [1,3,9,11,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step417240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417241⟩, True.intro⟩, True.intro⟩, step417242⟩, True.intro⟩, step417243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300968 : Forces 13 101 13 [1,3,9,11,0,8,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375786
  decide +kernel

theorem step208599 : Forces 13 101 12 [1,3,9,11,0,8,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300968
  decide +kernel

theorem step417244 : Forces 13 101 15 [1,3,9,0,11,8,10,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437880 : Forces 13 101 16 [1,3,9,14,11,8,10,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437881 : Forces 13 101 16 [1,3,9,14,11,8,10,15,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step437882 : Forces 13 101 16 [1,3,9,14,11,8,10,0,6,15,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step417245 : Forces 13 101 15 [1,3,9,14,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437881⟩, True.intro⟩, step437882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437883 : Forces 13 101 16 [1,3,9,0,11,8,10,14,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437884 : Forces 13 101 16 [1,3,9,15,11,8,10,14,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step437885 : Forces 13 101 16 [1,3,9,0,11,8,10,14,6,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step417246 : Forces 13 101 15 [1,3,9,0,11,8,10,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step437883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417247 : Forces 13 101 15 [1,3,9,0,11,8,10,0,6,14,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step375787 : Forces 13 101 14 [1,3,9,0,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step417244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417246⟩, True.intro⟩, step417247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300969 : Forces 13 101 13 [1,3,9,0,11,8,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375787
  decide +kernel

theorem step208600 : Forces 13 101 12 [1,3,9,0,11,8,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300969
  decide +kernel

theorem step417248 : Forces 13 101 15 [1,3,9,0,0,8,10,11,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step417249 : Forces 13 101 15 [1,3,9,14,0,8,10,11,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step437886 : Forces 13 101 16 [1,3,9,0,14,8,10,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437887 : Forces 13 101 16 [1,3,9,15,14,8,10,11,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step437888 : Forces 13 101 16 [1,3,9,0,14,8,10,11,6,15,5,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step417250 : Forces 13 101 15 [1,3,9,0,14,8,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417251 : Forces 13 101 15 [1,3,9,0,0,8,10,11,6,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step375788 : Forces 13 101 14 [1,3,9,0,0,8,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step417248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417249⟩, step417250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300970 : Forces 13 101 13 [1,3,9,0,0,8,10,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375788
  decide +kernel

theorem step208601 : Forces 13 101 12 [1,3,9,0,0,8,10,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300970
  decide +kernel

theorem step208602 : Forces 13 101 12 [1,3,9,0,0,8,10,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132241 : Forces 13 101 11 [1,3,9,0,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208599⟩, step208600⟩, True.intro⟩, True.intro⟩, step208601⟩, True.intro⟩, step208602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132242 : Forces 13 101 11 [1,3,9,0,0,8,0,10,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step132243 : Forces 13 101 11 [1,3,9,0,0,8,0,0,6,10,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x5511ce61a58841842082102),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step72685 : Forces 13 101 10 [1,3,9,0,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132239⟩, step132240⟩, True.intro⟩, step132241⟩, step132242⟩, True.intro⟩, step132243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132244 : Forces 13 101 11 [1,3,0,9,0,8,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208603 : Forces 13 101 12 [1,3,10,9,0,8,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step208604 : Forces 13 101 12 [1,3,10,9,11,8,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step208605 : Forces 13 101 12 [1,3,10,9,0,8,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step300971 : Forces 13 101 13 [1,3,10,9,0,8,0,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step437889 : Forces 13 101 16 [1,3,10,9,12,8,0,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437890 : Forces 13 101 16 [1,3,10,9,12,8,15,11,6,0,5,2] [] Required := by
  refine collision 1 5 5 8 34 ?_
  decide +kernel

theorem step437891 : Forces 13 101 16 [1,3,10,9,12,8,0,11,6,15,5,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step417252 : Forces 13 101 15 [1,3,10,9,12,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437890⟩, True.intro⟩, True.intro⟩, step437891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375789 : Forces 13 101 14 [1,3,10,9,12,8,0,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417252
  decide +kernel

theorem step300972 : Forces 13 101 13 [1,3,10,9,12,8,0,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375789
  decide +kernel

theorem step300973 : Forces 13 101 13 [1,3,10,9,0,8,12,11,6,0,5,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step300974 : Forces 13 101 13 [1,3,10,9,0,8,0,11,6,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step208606 : Forces 13 101 12 [1,3,10,9,0,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step300971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300972⟩, True.intro⟩, step300973⟩, True.intro⟩, True.intro⟩, step300974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208607 : Forces 13 101 12 [1,3,10,9,0,8,0,0,6,11,5,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step132245 : Forces 13 101 11 [1,3,10,9,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208604⟩, True.intro⟩, step208605⟩, step208606⟩, True.intro⟩, step208607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208608 : Forces 13 101 12 [1,3,0,9,10,8,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step300975 : Forces 13 101 13 [1,3,11,9,10,8,0,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step300976 : Forces 13 101 13 [1,3,11,9,10,8,12,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step300977 : Forces 13 101 13 [1,3,11,9,10,8,0,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step300978 : Forces 13 101 13 [1,3,11,9,10,8,0,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208609 : Forces 13 101 12 [1,3,11,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300976⟩, step300977⟩, True.intro⟩, step300978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208610 : Forces 13 101 12 [1,3,0,9,10,8,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step300979 : Forces 13 101 13 [1,3,0,9,10,8,0,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375790 : Forces 13 101 14 [1,3,12,9,10,8,0,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375791 : Forces 13 101 14 [1,3,12,9,10,8,13,11,6,0,5,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step375792 : Forces 13 101 14 [1,3,12,9,10,8,0,11,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step300980 : Forces 13 101 13 [1,3,12,9,10,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step375790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375791⟩, True.intro⟩, True.intro⟩, step375792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375793 : Forces 13 101 14 [1,3,0,9,10,8,12,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375794 : Forces 13 101 14 [1,3,13,9,10,8,12,11,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375795 : Forces 13 101 14 [1,3,0,9,10,8,12,11,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300981 : Forces 13 101 13 [1,3,0,9,10,8,12,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step375793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300982 : Forces 13 101 13 [1,3,0,9,10,8,0,11,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208611 : Forces 13 101 12 [1,3,0,9,10,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step300979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300981⟩, True.intro⟩, True.intro⟩, step300982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208612 : Forces 13 101 12 [1,3,0,9,10,8,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132246 : Forces 13 101 11 [1,3,0,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208610⟩, step208611⟩, True.intro⟩, step208612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208613 : Forces 13 101 12 [1,3,0,9,0,8,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step300983 : Forces 13 101 13 [1,3,11,9,0,8,10,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step300984 : Forces 13 101 13 [1,3,11,9,12,8,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step300985 : Forces 13 101 13 [1,3,11,9,0,8,10,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step300986 : Forces 13 101 13 [1,3,11,9,0,8,10,0,6,12,5,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step208614 : Forces 13 101 12 [1,3,11,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300984⟩, True.intro⟩, True.intro⟩, step300985⟩, True.intro⟩, step300986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300987 : Forces 13 101 13 [1,3,0,9,11,8,10,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step375796 : Forces 13 101 14 [1,3,12,9,11,8,10,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375797 : Forces 13 101 14 [1,3,12,9,11,8,10,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step375798 : Forces 13 101 14 [1,3,12,9,11,8,10,0,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300988 : Forces 13 101 13 [1,3,12,9,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step375796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375797⟩, True.intro⟩, step375798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300989 : Forces 13 101 13 [1,3,0,9,11,8,10,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step300990 : Forces 13 101 13 [1,3,0,9,11,8,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208615 : Forces 13 101 12 [1,3,0,9,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300989⟩, True.intro⟩, step300990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300991 : Forces 13 101 13 [1,3,0,9,0,8,10,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300992 : Forces 13 101 13 [1,3,12,9,0,8,10,11,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step300993 : Forces 13 101 13 [1,3,0,9,12,8,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step300994 : Forces 13 101 13 [1,3,0,9,0,8,10,11,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step208616 : Forces 13 101 12 [1,3,0,9,0,8,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step300991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300992⟩, True.intro⟩, step300993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208617 : Forces 13 101 12 [1,3,0,9,0,8,10,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132247 : Forces 13 101 11 [1,3,0,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208614⟩, True.intro⟩, step208615⟩, True.intro⟩, True.intro⟩, step208616⟩, True.intro⟩, step208617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208618 : Forces 13 101 12 [1,3,0,9,0,8,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step300995 : Forces 13 101 13 [1,3,11,9,0,8,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step300996 : Forces 13 101 13 [1,3,11,9,12,8,0,10,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step300997 : Forces 13 101 13 [1,3,11,9,0,8,12,10,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step300998 : Forces 13 101 13 [1,3,11,9,0,8,0,10,6,12,5,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step208619 : Forces 13 101 12 [1,3,11,9,0,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300996⟩, True.intro⟩, step300997⟩, True.intro⟩, True.intro⟩, step300998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300999 : Forces 13 101 13 [1,3,0,9,11,8,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step301000 : Forces 13 101 13 [1,3,12,9,11,8,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step301001 : Forces 13 101 13 [1,3,0,9,11,8,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step301002 : Forces 13 101 13 [1,3,0,9,11,8,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208620 : Forces 13 101 12 [1,3,0,9,11,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301001⟩, True.intro⟩, True.intro⟩, step301002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301003 : Forces 13 101 13 [1,3,0,9,0,8,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301004 : Forces 13 101 13 [1,3,12,9,0,8,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step301005 : Forces 13 101 13 [1,3,0,9,12,8,11,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step301006 : Forces 13 101 13 [1,3,0,9,0,8,11,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208621 : Forces 13 101 12 [1,3,0,9,0,8,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301004⟩, True.intro⟩, step301005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208622 : Forces 13 101 12 [1,3,0,9,0,8,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132248 : Forces 13 101 11 [1,3,0,9,0,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208619⟩, True.intro⟩, step208620⟩, True.intro⟩, step208621⟩, True.intro⟩, True.intro⟩, step208622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208623 : Forces 13 101 12 [1,3,0,9,0,8,0,0,6,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208624 : Forces 13 101 12 [1,3,11,9,0,8,0,0,6,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step301007 : Forces 13 101 13 [1,3,0,9,11,8,0,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step301008 : Forces 13 101 13 [1,3,12,9,11,8,0,0,6,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step301009 : Forces 13 101 13 [1,3,0,9,11,8,12,0,6,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step301010 : Forces 13 101 13 [1,3,0,9,11,8,0,12,6,10,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step208625 : Forces 13 101 12 [1,3,0,9,11,8,0,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step301007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301009⟩, step301010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301011 : Forces 13 101 13 [1,3,0,9,0,8,11,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step301012 : Forces 13 101 13 [1,3,12,9,0,8,11,0,6,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step301013 : Forces 13 101 13 [1,3,0,9,12,8,11,0,6,10,5,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step301014 : Forces 13 101 13 [1,3,0,9,0,8,11,12,6,10,5,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step208626 : Forces 13 101 12 [1,3,0,9,0,8,11,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step301011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301012⟩, True.intro⟩, step301013⟩, True.intro⟩, True.intro⟩, step301014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208627 : Forces 13 101 12 [1,3,0,9,0,8,0,11,6,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132249 : Forces 13 101 11 [1,3,0,9,0,8,0,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step208623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208624⟩, True.intro⟩, step208625⟩, True.intro⟩, step208626⟩, step208627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72686 : Forces 13 101 10 [1,3,0,9,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132245⟩, True.intro⟩, step132246⟩, True.intro⟩, step132247⟩, step132248⟩, True.intro⟩, step132249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132250 : Forces 13 101 11 [1,3,0,0,9,8,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step208628 : Forces 13 101 12 [1,3,10,0,9,8,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step301015 : Forces 13 101 13 [1,3,10,11,9,8,0,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step301016 : Forces 13 101 13 [1,3,10,11,9,8,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step437892 : Forces 13 101 16 [1,3,10,11,9,8,0,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437893 : Forces 13 101 16 [1,3,10,11,9,8,15,12,6,0,5,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step437894 : Forces 13 101 16 [1,3,10,11,9,8,0,12,6,15,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step417253 : Forces 13 101 15 [1,3,10,11,9,8,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step437892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437893⟩, True.intro⟩, True.intro⟩, step437894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375799 : Forces 13 101 14 [1,3,10,11,9,8,0,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417253
  decide +kernel

theorem step301017 : Forces 13 101 13 [1,3,10,11,9,8,0,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375799
  decide +kernel

theorem step301018 : Forces 13 101 13 [1,3,10,11,9,8,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208629 : Forces 13 101 12 [1,3,10,11,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301016⟩, step301017⟩, True.intro⟩, step301018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301019 : Forces 13 101 13 [1,3,10,0,9,8,11,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437895 : Forces 13 101 16 [1,3,10,12,9,8,11,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437896 : Forces 13 101 16 [1,3,10,12,9,8,11,15,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step437897 : Forces 13 101 16 [1,3,10,12,9,8,11,0,6,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step417254 : Forces 13 101 15 [1,3,10,12,9,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437896⟩, True.intro⟩, step437897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375800 : Forces 13 101 14 [1,3,10,12,9,8,11,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417254
  decide +kernel

theorem step301020 : Forces 13 101 13 [1,3,10,12,9,8,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375800
  decide +kernel

theorem step437898 : Forces 13 101 16 [1,3,10,0,9,8,11,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437899 : Forces 13 101 16 [1,3,10,15,9,8,11,12,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step437900 : Forces 13 101 16 [1,3,10,0,9,8,11,12,6,15,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step417255 : Forces 13 101 15 [1,3,10,0,9,8,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step437898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375801 : Forces 13 101 14 [1,3,10,0,9,8,11,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417255
  decide +kernel

theorem step301021 : Forces 13 101 13 [1,3,10,0,9,8,11,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375801
  decide +kernel

theorem step301022 : Forces 13 101 13 [1,3,10,0,9,8,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208630 : Forces 13 101 12 [1,3,10,0,9,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301021⟩, True.intro⟩, step301022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208631 : Forces 13 101 12 [1,3,10,0,9,8,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step208632 : Forces 13 101 12 [1,3,10,0,9,8,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step132251 : Forces 13 101 11 [1,3,10,0,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208629⟩, True.intro⟩, True.intro⟩, step208630⟩, step208631⟩, True.intro⟩, step208632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208633 : Forces 13 101 12 [1,3,0,10,9,8,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step301023 : Forces 13 101 13 [1,3,11,10,9,8,0,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step375802 : Forces 13 101 14 [1,3,11,10,9,8,12,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375803 : Forces 13 101 14 [1,3,11,10,9,8,12,13,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step375804 : Forces 13 101 14 [1,3,11,10,9,8,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step301024 : Forces 13 101 13 [1,3,11,10,9,8,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step375802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375803⟩, True.intro⟩, step375804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375805 : Forces 13 101 14 [1,3,11,10,9,8,0,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375806 : Forces 13 101 14 [1,3,11,10,9,8,13,12,6,0,5,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step375807 : Forces 13 101 14 [1,3,11,10,9,8,0,12,6,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step301025 : Forces 13 101 13 [1,3,11,10,9,8,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step375805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375806⟩, True.intro⟩, True.intro⟩, step375807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301026 : Forces 13 101 13 [1,3,11,10,9,8,0,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208634 : Forces 13 101 12 [1,3,11,10,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301024⟩, step301025⟩, True.intro⟩, step301026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208635 : Forces 13 101 12 [1,3,0,10,9,8,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step208636 : Forces 13 101 12 [1,3,0,10,9,8,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step208637 : Forces 13 101 12 [1,3,0,10,9,8,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step132252 : Forces 13 101 11 [1,3,0,10,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208635⟩, step208636⟩, True.intro⟩, step208637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208638 : Forces 13 101 12 [1,3,0,0,9,8,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step301027 : Forces 13 101 13 [1,3,11,0,9,8,10,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301028 : Forces 13 101 13 [1,3,11,12,9,8,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step301029 : Forces 13 101 13 [1,3,11,0,9,8,10,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step301030 : Forces 13 101 13 [1,3,11,0,9,8,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208639 : Forces 13 101 12 [1,3,11,0,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301029⟩, True.intro⟩, step301030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301031 : Forces 13 101 13 [1,3,0,11,9,8,10,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step301032 : Forces 13 101 13 [1,3,12,11,9,8,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step301033 : Forces 13 101 13 [1,3,0,11,9,8,10,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step301034 : Forces 13 101 13 [1,3,0,11,9,8,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208640 : Forces 13 101 12 [1,3,0,11,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301033⟩, True.intro⟩, step301034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208641 : Forces 13 101 12 [1,3,0,0,9,8,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step208642 : Forces 13 101 12 [1,3,0,0,9,8,10,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132253 : Forces 13 101 11 [1,3,0,0,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208639⟩, step208640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208641⟩, True.intro⟩, step208642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208643 : Forces 13 101 12 [1,3,0,0,9,8,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step301035 : Forces 13 101 13 [1,3,11,0,9,8,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step375808 : Forces 13 101 14 [1,3,11,12,9,8,0,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375809 : Forces 13 101 14 [1,3,11,12,9,8,13,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step375810 : Forces 13 101 14 [1,3,11,12,9,8,0,10,6,13,5,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step301036 : Forces 13 101 13 [1,3,11,12,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375809⟩, True.intro⟩, True.intro⟩, step375810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375811 : Forces 13 101 14 [1,3,11,0,9,8,12,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375812 : Forces 13 101 14 [1,3,11,13,9,8,12,10,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step375813 : Forces 13 101 14 [1,3,11,0,9,8,12,10,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step301037 : Forces 13 101 13 [1,3,11,0,9,8,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301038 : Forces 13 101 13 [1,3,11,0,9,8,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208644 : Forces 13 101 12 [1,3,11,0,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301036⟩, True.intro⟩, True.intro⟩, step301037⟩, True.intro⟩, True.intro⟩, step301038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301039 : Forces 13 101 13 [1,3,0,11,9,8,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step301040 : Forces 13 101 13 [1,3,12,11,9,8,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step301041 : Forces 13 101 13 [1,3,0,11,9,8,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step301042 : Forces 13 101 13 [1,3,0,11,9,8,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208645 : Forces 13 101 12 [1,3,0,11,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301041⟩, True.intro⟩, True.intro⟩, step301042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301043 : Forces 13 101 13 [1,3,0,0,9,8,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step301044 : Forces 13 101 13 [1,3,12,0,9,8,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step301045 : Forces 13 101 13 [1,3,0,12,9,8,11,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step301046 : Forces 13 101 13 [1,3,0,0,9,8,11,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208646 : Forces 13 101 12 [1,3,0,0,9,8,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301044⟩, step301045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208647 : Forces 13 101 12 [1,3,0,0,9,8,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132254 : Forces 13 101 11 [1,3,0,0,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208644⟩, step208645⟩, True.intro⟩, True.intro⟩, step208646⟩, True.intro⟩, True.intro⟩, step208647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132255 : Forces 13 101 11 [1,3,0,0,9,8,0,0,6,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72687 : Forces 13 101 10 [1,3,0,0,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132251⟩, step132252⟩, True.intro⟩, True.intro⟩, step132253⟩, step132254⟩, True.intro⟩, step132255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132256 : Forces 13 101 11 [1,3,0,0,0,8,9,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step208648 : Forces 13 101 12 [1,3,10,0,0,8,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step301047 : Forces 13 101 13 [1,3,10,11,0,8,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step437901 : Forces 13 101 16 [1,3,10,11,12,8,9,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437902 : Forces 13 101 16 [1,3,10,11,12,8,9,15,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step437903 : Forces 13 101 16 [1,3,10,11,12,8,9,0,6,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step417256 : Forces 13 101 15 [1,3,10,11,12,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437902⟩, True.intro⟩, step437903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375814 : Forces 13 101 14 [1,3,10,11,12,8,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417256
  decide +kernel

theorem step301048 : Forces 13 101 13 [1,3,10,11,12,8,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375814
  decide +kernel

theorem step301049 : Forces 13 101 13 [1,3,10,11,0,8,9,12,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step301050 : Forces 13 101 13 [1,3,10,11,0,8,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208649 : Forces 13 101 12 [1,3,10,11,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301048⟩, True.intro⟩, True.intro⟩, step301049⟩, True.intro⟩, step301050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301051 : Forces 13 101 13 [1,3,10,0,11,8,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437904 : Forces 13 101 16 [1,3,10,12,11,8,9,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step446310 : Forces 13 101 17 [1,3,10,12,11,8,9,15,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step446311 : Forces 13 101 17 [1,3,10,12,11,8,9,15,6,16,5,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step437905 : Forces 13 101 16 [1,3,10,12,11,8,9,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step446310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437906 : Forces 13 101 16 [1,3,10,12,11,8,9,0,6,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step417257 : Forces 13 101 15 [1,3,10,12,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437905⟩, True.intro⟩, step437906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375815 : Forces 13 101 14 [1,3,10,12,11,8,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417257
  decide +kernel

theorem step301052 : Forces 13 101 13 [1,3,10,12,11,8,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375815
  decide +kernel

theorem step437907 : Forces 13 101 16 [1,3,10,0,11,8,9,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437908 : Forces 13 101 16 [1,3,10,15,11,8,9,12,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step437909 : Forces 13 101 16 [1,3,10,0,11,8,9,12,6,15,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step417258 : Forces 13 101 15 [1,3,10,0,11,8,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step437907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375816 : Forces 13 101 14 [1,3,10,0,11,8,9,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417258
  decide +kernel

theorem step301053 : Forces 13 101 13 [1,3,10,0,11,8,9,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375816
  decide +kernel

theorem step301054 : Forces 13 101 13 [1,3,10,0,11,8,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208650 : Forces 13 101 12 [1,3,10,0,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301053⟩, True.intro⟩, step301054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208651 : Forces 13 101 12 [1,3,10,0,0,8,9,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step208652 : Forces 13 101 12 [1,3,10,0,0,8,9,0,6,11,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step132257 : Forces 13 101 11 [1,3,10,0,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208649⟩, step208650⟩, True.intro⟩, True.intro⟩, step208651⟩, True.intro⟩, step208652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208653 : Forces 13 101 12 [1,3,0,10,0,8,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step301055 : Forces 13 101 13 [1,3,11,10,0,8,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step375817 : Forces 13 101 14 [1,3,11,10,12,8,9,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375818 : Forces 13 101 14 [1,3,11,10,12,8,9,13,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step375819 : Forces 13 101 14 [1,3,11,10,12,8,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301056 : Forces 13 101 13 [1,3,11,10,12,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step375817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375818⟩, True.intro⟩, step375819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301057 : Forces 13 101 13 [1,3,11,10,0,8,9,12,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step301058 : Forces 13 101 13 [1,3,11,10,0,8,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208654 : Forces 13 101 12 [1,3,11,10,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301056⟩, True.intro⟩, True.intro⟩, step301057⟩, True.intro⟩, step301058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301059 : Forces 13 101 13 [1,3,0,10,11,8,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step375820 : Forces 13 101 14 [1,3,12,10,11,8,9,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375821 : Forces 13 101 14 [1,3,12,10,11,8,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step375822 : Forces 13 101 14 [1,3,12,10,11,8,9,0,6,13,5,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step301060 : Forces 13 101 13 [1,3,12,10,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step375820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375821⟩, True.intro⟩, step375822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301061 : Forces 13 101 13 [1,3,0,10,11,8,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step301062 : Forces 13 101 13 [1,3,0,10,11,8,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208655 : Forces 13 101 12 [1,3,0,10,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301061⟩, True.intro⟩, step301062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208656 : Forces 13 101 12 [1,3,0,10,0,8,9,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step208657 : Forces 13 101 12 [1,3,0,10,0,8,9,0,6,11,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step132258 : Forces 13 101 11 [1,3,0,10,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208654⟩, True.intro⟩, step208655⟩, True.intro⟩, True.intro⟩, step208656⟩, True.intro⟩, step208657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208658 : Forces 13 101 12 [1,3,0,0,10,8,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step301063 : Forces 13 101 13 [1,3,11,0,10,8,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301064 : Forces 13 101 13 [1,3,11,12,10,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step301065 : Forces 13 101 13 [1,3,11,0,10,8,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step301066 : Forces 13 101 13 [1,3,11,0,10,8,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208659 : Forces 13 101 12 [1,3,11,0,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301065⟩, True.intro⟩, step301066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301067 : Forces 13 101 13 [1,3,0,11,10,8,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step301068 : Forces 13 101 13 [1,3,12,11,10,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step301069 : Forces 13 101 13 [1,3,0,11,10,8,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step301070 : Forces 13 101 13 [1,3,0,11,10,8,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208660 : Forces 13 101 12 [1,3,0,11,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301069⟩, True.intro⟩, step301070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208661 : Forces 13 101 12 [1,3,0,0,10,8,9,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step208662 : Forces 13 101 12 [1,3,0,0,10,8,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132259 : Forces 13 101 11 [1,3,0,0,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208659⟩, step208660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208661⟩, True.intro⟩, step208662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208663 : Forces 13 101 12 [1,3,0,0,0,8,9,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step301071 : Forces 13 101 13 [1,3,11,0,0,8,9,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step301072 : Forces 13 101 13 [1,3,11,12,0,8,9,10,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step375823 : Forces 13 101 14 [1,3,11,0,12,8,9,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375824 : Forces 13 101 14 [1,3,11,13,12,8,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step375825 : Forces 13 101 14 [1,3,11,0,12,8,9,10,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301073 : Forces 13 101 13 [1,3,11,0,12,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301074 : Forces 13 101 13 [1,3,11,0,0,8,9,10,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step208664 : Forces 13 101 12 [1,3,11,0,0,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301072⟩, step301073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301075 : Forces 13 101 13 [1,3,0,11,0,8,9,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301076 : Forces 13 101 13 [1,3,12,11,0,8,9,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step375826 : Forces 13 101 14 [1,3,0,11,12,8,9,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375827 : Forces 13 101 14 [1,3,13,11,12,8,9,10,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step375828 : Forces 13 101 14 [1,3,0,11,12,8,9,10,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301077 : Forces 13 101 13 [1,3,0,11,12,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301078 : Forces 13 101 13 [1,3,0,11,0,8,9,10,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step208665 : Forces 13 101 12 [1,3,0,11,0,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301076⟩, True.intro⟩, step301077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208666 : Forces 13 101 12 [1,3,0,0,11,8,9,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step208667 : Forces 13 101 12 [1,3,0,0,0,8,9,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132260 : Forces 13 101 11 [1,3,0,0,0,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208664⟩, step208665⟩, step208666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132261 : Forces 13 101 11 [1,3,0,0,0,8,9,0,6,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72688 : Forces 13 101 10 [1,3,0,0,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132257⟩, step132258⟩, step132259⟩, True.intro⟩, True.intro⟩, step132260⟩, True.intro⟩, step132261⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
